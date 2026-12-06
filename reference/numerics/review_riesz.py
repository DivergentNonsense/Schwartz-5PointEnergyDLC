"""Point and small-interval tests of R16–R17 and rational checks of F06 and R27."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from math import comb
from time import perf_counter

from mpmath import iv

iv.dps = 45


def add(*polynomials):
    width = max(map(len, polynomials))
    return [sum(poly[i] for poly in polynomials if i < len(poly)) for i in range(width)]


def scale(poly, factor):
    return [factor * x for x in poly]


def multiply(left, right):
    output = [0] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            output[i + j] += x * y
    return output


def powers(poly, degree):
    output = [[1]]
    for _ in range(degree):
        output.append(multiply(output[-1], poly))
    return output


def hermite(nodes, jets, multiplicities):
    order = [i for i, count in enumerate(multiplicities) for _ in range(count)]
    differences = [jets[i][0] for i in order]
    leading = [differences[0]]
    for step in range(1, len(order)):
        new_column = []
        for i in range(len(order) - step):
            left, right = order[i], order[i + step]
            if left == right:
                new_column.append(jets[left][step])
            else:
                new_column.append((differences[i + 1] - differences[i]) / (nodes[right] - nodes[left]))
        differences = new_column
        leading.append(differences[0])
    result = [leading[-1]]
    for node, coefficient in zip(reversed(order[:-1]), reversed(leading[:-1])):
        result = add([coefficient], multiply(result, [-nodes[node], 1]))
    return result


def power_jet(p, base, value):
    jet = [value]
    for n in range(1, 5):
        jet.append(-sum(
            (1 + (p - 1) * j / n) * base[j] / base[0] * jet[n - j]
            for j in range(1, min(n + 1, len(base)))
        ))
    return jet


def root_bracket(p):
    """Find two dyadic test depths whose residuals have certified interval signs."""
    def compare_at(exponent, depth):
        return (1 - depth) ** (exponent + 1) - (2 + iv.mpf(2) ** (-exponent)) * depth

    endpoints = []
    for direction in (1, -1):
        lo, hi = iv.mpf(0), iv.mpf(1) / 4
        for _ in range(min(80, iv.prec + 4)):
            mid = (lo + hi) / 2
            delta = compare_at(p, mid)
            if direction == 1:
                if delta > 0:
                    lo = mid
                else:
                    hi = mid
            elif delta < 0:
                hi = mid
            else:
                lo = mid
        endpoints.append(lo if direction == 1 else hi)
    lo, hi = endpoints
    assert compare_at(p, lo) > 0 and compare_at(p, hi) < 0
    return iv.mpf([lo, hi])


def symmetric_evaluation(poly, center, quarter_t):
    center_powers = powers(center, len(poly) - 1)
    odd_part_powers = powers(quarter_t, (len(poly) - 1) // 2)
    return add(*[
        scale(multiply(center_powers[n - 2*j], odd_part_powers[j]), 2 * comb(n, 2*j) * coefficient)
        for n, coefficient in enumerate(poly) for j in range(n // 2 + 1)
    ])


def bernstein(poly):
    return [sum(poly[j] * comb(i, j) / comb(4, j) for j in range(i + 1)) for i in range(5)]


def coefficients(p, a=None):
    if a is None:
        a = root_bracket(p)
    const = Jet if isinstance(p, Jet) else iv.mpf
    half = const(1) / 2
    b = half ** p
    u_value = (const(2) / 3) ** p
    k = a ** 2
    m_value = (1 - k) ** (-p)
    nodes = [const(0), 1 - 2*a, const(1)]
    node_values = [(u_value, u_value), (m_value * (2+b)*a/(1-a), b*m_value), (const(1), b)]
    energy_jets = []
    force_jets = []
    for z, (one, two) in zip(nodes, node_values):
        j1 = power_jet(p, [(3-z)*half, -half], one)
        j2 = power_jet(p, [(3+2*z-z*z)*half, 1-z, -half], two)
        energy = add(scale(j1, 2), j2)
        energy_jets.append(energy)
        force_jets.append([-2*i*energy[i]/p for i in range(1, 5)])

    energy_interp = hermite(nodes, energy_jets, [4, 2, 2])
    low_force = hermite(nodes, force_jets, [4, 2, 1])
    high_force = hermite(nodes, force_jets, [3, 2, 2])

    difference = const(1)/4 - a
    t2 = difference / (a + const(1)/4)
    t = [0, 1-t2, t2]
    v = add([1], scale(t, -1))
    m = [a, difference]
    center = add([1], scale(m, -2))
    quarter_t = scale(t, half**2)
    cross = hermite([const(0), const(1)], [[4, 4*p*k], [4*m_value, 4*p*k*m_value/(1-k)]], [2, 2])
    v_powers = powers(v, 3)
    energy = add(symmetric_evaluation(energy_interp, center, quarter_t),
                 *(scale(poly, c) for poly, c in zip(v_powers, cross)))

    secant = add([4], scale(v, 4*(m_value/(1-k)-1)))
    error = scale(multiply(t, v), 2*(p+1)*(p+2)*m_value/(1-k)*(k/(1-k))**2)
    b_energy = 6 + 3*u_value + b
    c_energy = 2*(1+a)**(1-p)/a
    numerator = add(energy, [-b_energy], scale(v_powers[2], b_energy-c_energy))
    h = [sum((j-i-2)*numerator[j] for j in range(i+3, 8))/p**2 for i in range(5)]
    h = add(h, scale(multiply(t[1:], powers([1, t2], 2)[2]), -1/const(4000)))
    quotients = []
    for force, derivative in ((low_force, add(secant, scale(error, -1))), (high_force, secant)):
        grad = add(symmetric_evaluation(force, center, quarter_t), scale(multiply(m, derivative), 2))
        quotients.append([-sum(grad[i+2:]) for i in range(5)])
    lower, upper = map(bernstein, quotients)
    return [value - (l**2 + u**2)/(16*p) for value, l, u in zip(bernstein(h), lower, upper)]



class Jet:
    """Value and first derivative over one parameter interval."""
    def __init__(self, value, derivative=0):
        self.value = iv.mpf(value)
        self.derivative = iv.mpf(derivative)

    @staticmethod
    def convert(other):
        return other if isinstance(other, Jet) else Jet(other)

    def __neg__(self):
        return Jet(-self.value, -self.derivative)

    def __add__(self, other):
        other = self.convert(other)
        return Jet(self.value + other.value, self.derivative + other.derivative)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-self.convert(other))

    def __rsub__(self, other):
        return self.convert(other) - self

    def __mul__(self, other):
        other = self.convert(other)
        return Jet(self.value * other.value,
                   self.derivative * other.value + self.value * other.derivative)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.convert(other)
        return Jet(self.value / other.value,
                   (self.derivative * other.value - self.value * other.derivative) / other.value**2)

    def __rtruediv__(self, other):
        return self.convert(other) / self

    def __pow__(self, exponent):
        if isinstance(exponent, int):
            if exponent == 0:
                return Jet(1)
            return Jet(self.value**exponent, exponent*self.value**(exponent-1)*self.derivative)
        exponent = self.convert(exponent)
        value = self.value**exponent.value
        return Jet(value, value*(exponent.derivative*iv.log(self.value) +
                                 exponent.value*self.derivative/self.value))


def first_derivative(p):
    a = root_bracket(p)
    b = iv.mpf(2)**(-p)
    a_prime = (iv.log(1-a) + b/(2+b)*iv.log(2)) / ((p+1)/(1-a) + 1/a)
    return [j.derivative for j in coefficients(Jet(p,1),Jet(a,a_prime))]


def centered_bounds(lower, upper):
    midpoint, radius = (lower+upper)/2, (upper-lower)/2
    midpoint_values = coefficients(midpoint)
    box_derivatives = first_derivative(iv.mpf([lower,upper]))
    deviations = iv.mpf([-radius,radius])
    return [value+deviations*derivative for value,derivative in zip(midpoint_values,box_derivatives)]




def rational_power_bounds(base, p, bits=52):
    if p < 0:
        lo, hi = rational_power_bounds(base, -p, bits)
        return 1/hi, 1/lo
    scale = 2**bits
    sign_power = base.denominator ** p.numerator
    threshold = scale ** p.denominator * base.numerator ** p.numerator
    lo, hi = 0, scale
    while hi**p.denominator * sign_power <= threshold:
        hi *= 2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**p.denominator * sign_power <= threshold:
            lo = mid
        else:
            hi = mid
    return Q(lo, scale), Q(hi, scale)


def energy_gap(p, lo, hi):
    b0, b1 = rational_power_bounds(Q(1, 2), p)
    assert rational_power_bounds(1-lo, p+1)[0] > (2+b1)*lo
    assert rational_power_bounds(1-hi, p+1)[1] < (2+b0)*hi
    u0, u1 = rational_power_bounds(Q(2, 3), p)
    return (2*rational_power_bounds(1+hi, 1-p)[0]/hi - (6+3*u1+b1),
            2*rational_power_bounds(1+lo, 1-p)[1]/lo - (6+3*u0+b0))


def rational_checks():
    def ref(n):
        return 6 + Q(3, 2**n)

    def difference(k, u, r, n):
        return u**n + Q(n,k)*r**(n-k)*(ref(k)-u**k) - 9*Q(n-k,k)*r**n - ref(n)

    weak = [difference(4, Q(13,10), Q(4,5), n) for n in (5,6)]
    strong = [difference(6, Q(6,5), Q(5,6), n) for n in (7,8,9)]
    assert weak == [Q(126141,20000)-ref(5), Q(1369061,200000)-ref(6)]
    assert strong == [Q(852835807,7290000000), Q(46424807701,109350000000),
                      Q(2053186801699,2187000000000)]
    assert min(weak+strong)>0 and Q(13,10)**7>ref(7) and Q(6,5)**10>ref(10)
    print("F06 exact gaps:", ", ".join(map(str, weak+strong)))
    endpoints = [energy_gap(Q(158,21), Q(13910185,10**8), Q(13910187,10**8)),
                 energy_gap(Q(617,82), Q(13909683,10**8), Q(13909684,10**8))]
    assert endpoints[0][0] > Q(1,100000) and endpoints[1][1] < -Q(1,60000)
    print("R27 exact bound estimates:", [[float(v) for v in pair] for pair in endpoints])


def cover():
    started = perf_counter()
    pending = [(8, cell) for cell in range(512)]
    accepted = Counter()
    minimum = None
    while pending:
        bits, cell = pending.pop()
        lo = 6 + iv.mpf(cell) / 2**bits
        hi = 6 + iv.mpf(cell+1) / 2**bits
        bound = min(x.a for x in centered_bounds(lo, hi))
        if bound > 0:
            accepted[bits] += 1
            minimum = bound if minimum is None else min(minimum,bound)
        else:
            assert bits < 11, (bits, cell, bound)
            pending.extend([(bits+1,2*cell),(bits+1,2*cell+1)])
    assert sum(Q(count,2**bits) for bits,count in accepted.items()) == 2
    print("R17 full Python interval cover:", dict(sorted(accepted.items())),
          "boxes:", sum(accepted.values()), "minimum bound:", float(minimum),
          f"elapsed: {perf_counter()-started:.3f} s")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--cover", action="store_true")
    parser.add_argument("--precision", type=int, default=iv.prec)
    args = parser.parse_args()
    iv.prec = args.precision
    if args.cover:
        cover()
        return
    started = perf_counter()
    rational_checks()
    for p in (6, 7, Q(158,21), Q(617,82), 8):
        interval = iv.mpf(p.numerator)/p.denominator
        point = coefficients(interval)
        assert min(point) > 0
        print(f"R17 p={p}:", ", ".join(f"{float(x.a):.9g}" for x in point))
    for bits in (10, 14, 18, 22, 26):
        width = iv.mpf(2)**(-bits)
        trials = [(6, 6+width), (7-width/2, 7+width/2), (8-width, 8)]
        gaps = [min(float(x.a) for x in coefficients(iv.mpf(box))) for box in trials]
        print(f"R17 direct intervals, width 2^-{bits}:", ", ".join(f"{gap:.9g}" for gap in gaps))
    for bits in (7, 9, 11, 13, 15):
        width = iv.mpf(2)**(-bits)
        trials = [(6, 6+width), (7-width/2, 7+width/2), (8-width, 8)]
        gaps = [min(float(x.a) for x in centered_bounds(*box)) for box in trials]
        print(f"R17 centered derivative, width 2^-{bits}:", ", ".join(f"{gap:.9g}" for gap in gaps))
    print(f"Elapsed {perf_counter()-started:.3f} s")


if __name__ == "__main__":
    main()


