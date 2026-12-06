"""Enumerate N02–N03 from the new plan and pilot the N05/N08 relaxation."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm
from time import perf_counter

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack, vstack

VERTICES = range(5)
EDGES = list(combinations(VERTICES, 2))
EDGE_IDS = {edge: i for i, edge in enumerate(EDGES)}
FULL = (1 << 10) - 1


def edge(a, b):
    return EDGE_IDS[min(a, b), max(a, b)]


def sign(a, b):
    return (a < b) - (b < a)


def members(mask):
    return (i for i in range(10) if mask & (1 << i))


def submasks(mask):
    subset = mask
    while subset:
        yield subset
        subset = (subset - 1) & mask


def contains(mask, e):
    return bool(mask & 1 << e)


def comparisons():
    result = []
    for j, i in EDGES:
        rest = [k for k in VERTICES if k not in (i, j)]
        low, high = rest[0], rest[-1]
        result.extend(((edge(j, low), edge(i, low)), (edge(i, high), edge(j, high))))
    return result


RELATIONS = comparisons()
PREDECESSORS = [sum(1 << a for a, b in RELATIONS if b == e) for e in range(10)]
REVERSED = [edge(4-i, 4-j) for i, j in EDGES]


def generate_layers(remaining):
    if not remaining:
        yield ()
        return
    minima = sum(1 << e for e in members(remaining) if not PREDECESSORS[e] & remaining)
    for layer in submasks(minima):
        for tail in generate_layers(remaining ^ layer):
            yield (layer,) + tail


def ranks(layers):
    by_edge = [0] * 10
    for level, mask in enumerate(layers):
        for e in members(mask):
            by_edge[e] = level
    return tuple(by_edge)


def reverse_layers(layers):
    return tuple(sum(1 << REVERSED[e] for e in members(layer)) for layer in layers)


def canonical(layers):
    return min((layers, reverse_layers(layers)), key=ranks)


def screen(layers):
    rank = ranks(layers)

    def q(a, b):
        return rank[edge(a,b)]

    for c in VERTICES:
        others = [i for i in VERTICES if i != c]
        if all(k % 2 == 0 for k in Counter(q(c,i) for i in others).values()):
            return 1

    for c in VERTICES:
        neighbors = [i for i in VERTICES if i != c]
        for a, b in combinations(neighbors, 2):
            if q(c,a) != q(c,b):
                continue
            i, j = (k for k in neighbors if k not in (a,b))
            if sign(q(b,i), q(a,i)) * sign(q(b,j), q(a,j)) >= 0:
                return 2
            low_i, high_i = sorted((q(a,i), q(b,i)))
            low_j, high_j = sorted((q(a,j), q(b,j)))
            i_in_j = low_j <= low_i and high_i <= high_j
            j_in_i = low_i <= low_j and high_j <= high_i
            if ((q(c,i) < q(c,j) and i_in_j) or (q(c,i) > q(c,j) and j_in_i)
                    or (q(c,i) == q(c,j) and i_in_j != j_in_i)):
                return 2
    return 0


def product_screen(layers):
    rank = ranks(layers)

    def pair(a,b,c,d):
        return sorted((rank[edge(a,b)], rank[edge(c,d)]))

    for i,j,k,l in combinations(VERTICES,4):
        terms = [pair(i,j,k,l), pair(i,k,j,l), pair(i,l,j,k)]
        if any(all(x >= y for x,y in zip(small,large)) for small,large in combinations(terms,2)):
            return True
    return False


def coarsen(layers):
    index = 0
    layers = list(layers)
    while index+1 < len(layers):
        left, right = layers[index:index+2]
        if any(contains(left, a) and contains(right, b) for a,b in RELATIONS):
            index += 1
        else:
            layers[index:index+2] = [left | right]
            index = max(0, index-1)
    return tuple(layers)


def prefixes(layers):
    prefix = 0
    required, allowed = {0}, {0}
    for layer in layers:
        allowed.update(prefix | subset for subset in submasks(layer))
        prefix |= layer
        required.add(prefix)
    return sorted(allowed), required


def sum_row(terms):
    row = defaultdict(int)
    for index, coefficient in terms:
        row[index] += coefficient
    return {index: coefficient for index, coefficient in row.items() if coefficient}


def matrix(rows, width):
    indices = [(i,j,value) for i,row in enumerate(rows) for j,value in row.items()]
    if not indices:
        return coo_matrix((len(rows),width)).tocsr()
    i,j,data = zip(*indices)
    return coo_matrix((data, (i,j)), shape=(len(rows),width)).tocsr()


def two_factor_rows(allowed, required):
    v_prefixes = [c for c in allowed if c != FULL]
    axes = {key: i for i,key in enumerate(
        [(kind,c,e) for kind,allowed_set in (("x",allowed),("z",v_prefixes))
         for c in allowed_set for e in range(10)]
    )}

    def x(c,a,b):
        return axes["x",c,edge(a,b)]

    def z(c,a,b):
        return axes["z",c,edge(a,b)]

    equations = []
    for i,j in product(VERTICES, repeat=2):
        terms = []
        for k in VERTICES:
            if k == j:
                continue
            s = sign(k,j)
            terms.append((x(0,k,j), s))
            if i != k:
                terms.extend((x(c,k,j), -s) for c in allowed if contains(c,edge(i,k)))
        equations.append(sum_row(terms))
    for a,b,c in combinations(VERTICES,3):
        for s in VERTICES:
            if s in (a,b,c):
                continue
            variants = ((a,b,c,1), (b,a,c,-1), (c,a,b,1))
            equations.append(sum_row((z(d,j,k),coefficient) for i,j,k,coefficient in variants
                                     for d in v_prefixes if not contains(d,edge(i,s))))
    for a,b in EDGES:
        equations.append(sum_row([(x(0,a,b),-1)]+[(z(c,a,b),1) for c in v_prefixes]))

    inequalities = []
    for a,b in EDGES:
        inequalities.append(sum_row([(x(0,a,b),2)]+[(x(c,a,b),-1) for c in allowed if c]))
        inequalities.append({x(FULL,a,b):5, x(0,a,b):-4})
        inequalities.append({x(0,a,b):1, x(FULL,a,b):-1})
    for i in range(4):
        inequalities.append(sum_row(
            [(x(0,i,j),sign(i,j)) for j in VERTICES if j != i] +
            [(x(0,i+1,j),-sign(i+1,j)) for j in VERTICES if j != i+1]
        ))

    def delta(a,b,c):
        i,j = (i for i in VERTICES if i not in (a,b,c))
        inversions = (a>b)+(a>c)+(b>c)
        return x(0,i,j), (-1)**(a+b+c+inversions)

    for a,b,c in combinations(VERTICES,3):
        terms = []
        for s in VERTICES:
            if s in (a,b,c):
                continue
            for triple, coeff in (((b,c,s),1), ((a,c,s),-1), ((a,b,s),1)):
                index, sgn = delta(*triple)
                terms.append((index,-(-1)**(a+b+c)*coeff*sgn))
        inequalities.append(sum_row(terms))
    positive = [i for (_,c,_),i in axes.items() if c in required]
    return equations, inequalities, positive, len(axes)


def certify(equations, inequalities, positive, width, time_limit=2.0, witness=None):
    a = matrix(equations, width)
    c = matrix(inequalities, width)
    dual = hstack([a.T, -a.T, -c.T], format="csr")
    positive_row = coo_matrix(dual[positive].sum(axis=0)).tocsr()
    result = linprog(np.ones(dual.shape[1]),
                     A_ub=vstack([-dual,-positive_row], format="csr"),
                     b_ub=np.array([0]*width+[-1]), bounds=(0,None),
                     options={"time_limit": time_limit}, method="highs")
    if not result.success:
        return ("open", result.status)
    n = len(equations)
    values = np.concatenate((result.x[:n]-result.x[n:2*n],result.x[2*n:]))
    for limit in (1000, 10000, 100000, 1000000):
        ratios = [Fraction(float(v)).limit_denominator(limit) for v in values]
        denominator = lcm(*(v.denominator for v in ratios))
        weights = [int(v*denominator) for v in ratios]
        divisor = gcd(*weights)
        if not divisor:
            continue
        weights = [v//divisor for v in weights]
        if any(v<0 for v in weights[n:]):
            continue
        residual = [0]*width
        for row, weight in zip(equations+inequalities,weights[:n]+[-v for v in weights[n:]]):
            for index, coefficient in row.items():
                residual[index] += coefficient*weight
        if min(residual)>=0 and any(residual[i]>0 for i in positive):
            if witness is not None:
                witness.extend((i,w) for i,w in enumerate(weights) if w)
            return ("exact", sum(bool(w) for w in weights), max(abs(w).bit_length() for w in weights))
    return ("reconstruction-open",)


def main():
    start = perf_counter()
    ideals = [mask for mask in range(FULL+1)
              if all(not contains(mask,b) or contains(mask,a) for a,b in RELATIONS)]
    weak_counts, screen_counts, survivors, group_counts = Counter(), Counter(), Counter(), Counter()
    maximal = set()
    reverse_fixed = 0
    extra = Counter()
    for layers in generate_layers(FULL):
        weak_counts[len(layers)] += 1
        coarse = coarsen(layers)
        maximal.add(coarse)
        screened = screen(layers)
        if screened:
            screen_counts[screened] += 1
            continue
        if ranks(layers) > ranks(reverse_layers(layers)):
            continue
        if layers == reverse_layers(layers):
            reverse_fixed += 1
            continue
        survivors[len(layers)] += 1
        group_counts[canonical(coarse)] += 1
        if product_screen(layers):
            extra[len(layers)] += 1
    assert len(ideals)==65 and sum(weak_counts.values())==38829 and weak_counts[10]==3168
    assert [screen_counts[i] for i in (1,2)] == [549,6580]
    assert sum(survivors.values())==15850 and reverse_fixed==0
    assert len(maximal)==172 and len({canonical(g) for g in maximal})==89
    ranked = sorted(group_counts, key=lambda g:(-group_counts[g],ranks(g)))
    print("N02/N03 ideals, weak orders, strict orders, screen counts, survivors, roots:",
          len(ideals), sum(weak_counts.values()), weak_counts[10], dict(screen_counts),
          sum(survivors.values()),len(ranked))
    print("N03 assigned roots min..max:",min(group_counts.values()),max(group_counts.values()))
    print("Optional G06 K2 screen, newly excluded by level:",dict(sorted(extra.items())),sum(extra.values()))
    trials = [("global",ideals,{0,FULL},15850)]
    for index in (0,1,2,21,44,66,88):
        group = ranked[index]
        allowed, required = prefixes(group)
        trials.append(("".join(map(str,ranks(group))),allowed,required,group_counts[group]))
    for label,allowed,required,assigned in trials:
        a,c,positive,width = two_factor_rows(allowed,required)
        result = certify(a,[],positive,width)
        if result[0] != "exact":
            result = certify(a,c,positive,width)
            kind = "eq+geom"
        else:
            kind = "eq"
        print(f"N05 {label}: {assigned} assigned, {width} columns, {kind}, {result}")
    print(f"Elapsed {perf_counter()-start:.3f} s")


if __name__ == "__main__":
    main()



