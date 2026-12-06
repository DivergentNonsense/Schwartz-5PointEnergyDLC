"""Generate dyadic root hints and replay all Riesz cells with integer arithmetic."""
import argparse
import json
from pathlib import Path
from functools import cache

import review_riesz as graph

BITS = 64
S = 1 << BITS
CELLS = 1024
LOG_TERMS = 32
EXP_TERMS = 22


def ceil(a,b):
    return -((-a)//b)


class Interval:
    def __init__(self, lo, hi):
        if lo>hi:
            raise ValueError("reversed interval")
        self.lo,self.hi=lo,hi

    def __add__(self,x):
        x=number(x)
        return Interval(self.lo+x.lo,self.hi+x.hi)

    __radd__=__add__

    def __neg__(self):
        return Interval(-self.hi,-self.lo)

    def __sub__(self,x):
        return self+-number(x)

    def __rsub__(self,x):
        return number(x)+-self

    def __mul__(self,x):
        x=number(x)
        values=(self.lo*x.lo,self.lo*x.hi,self.hi*x.lo,self.hi*x.hi)
        return Interval(min(values)//S,ceil(max(values),S))

    __rmul__=__mul__

    def __truediv__(self,x):
        x=number(x)
        if x.lo<=0<=x.hi:
            raise ValueError("division interval contains zero")
        return self*Interval(S*S//x.hi,ceil(S*S,x.lo))

    def __rtruediv__(self,x):
        return number(x)/self

    def __pow__(self,n):
        if isinstance(n,int):
            if n<0:
                return 1/(self**(-n))
            output=number(1)
            base=self
            while n:
                if n&1:
                    output*=base
                n//=2
                if n:
                    base*=base
            return output
        return exp(number(n)*log(self))


def number(x):
    if isinstance(x,Interval):
        return x
    if type(x) is int:
        return Interval(S*x,S*x)
    if isinstance(x,(tuple,list)):
        return Interval(number(x[0]).lo, number(x[1]).hi)
    raise TypeError(type(x))


def point(x):
    return Interval(x,x)


def log_series(x):
    z=(x-1)/(x+1)
    z2=z*z
    value=z
    power=z
    for j in range(1,LOG_TERMS):
        power*=z2
        value+=power/(2*j+1)
    tail=2*power*z2/((2*LOG_TERMS+1)*(1-z2))
    return 2*value+Interval(0,tail.hi)


@cache
def log_point(x):
    if x<=0:
        raise ValueError("nonpositive logarithm")
    k=x.bit_length()-1-BITS
    reduced=point(x)/(1<<k) if k>=0 else point(x)*(1<<(-k))
    return log_series(reduced)+k*log_series(number(2))


def log(x):
    return Interval(log_point(x.lo).lo,log_point(x.hi).hi)


@cache
def exp_point(x):
    if x<0:
        return 1/exp_point(-x)
    if not x:
        return number(1)
    k=max(0,(x-1).bit_length()-BITS)
    a=point(x)/(1<<k)
    v=number(1)
    term=number(1)
    for j in range(1,EXP_TERMS+1):
        term=term*a/j
        v+=term
    from math import factorial
    v+=Interval(0,ceil(3*S,factorial(EXP_TERMS+1)))
    for _ in range(k):
        v*=v
    return v


def exp(x):
    return Interval(exp_point(x.lo).lo,exp_point(x.hi).hi)


class Arithmetic:
    mpf=staticmethod(number)
    log=staticmethod(log)


graph.iv=Arithmetic()


def hint(pl,ph):
    unit=1<<42
    guard=128
    endpoints=[]
    for p1,p2,upper in ((ph,pl,False),(pl,ph,True)):
        a,b=0,unit//4
        while b-a>1:
            m=(a+b)//2
            x=m/unit
            value=(1-x)**(p1+1)-(2+2**(-p2))*x
            if value>0:
                a=m
            else:
                b=m
        endpoints.append(b+guard if upper else a-guard)
    return endpoints


def root(p, hints):
    lo,hi=[point(v<<(BITS-42)) for v in hints]
    b=number(2)**(-p)
    def residual(a):
        return (1-a)**(p+1)-(2+b)*a
    if not (0<lo.lo<hi.hi<S//4 and residual(lo).lo>0 and residual(hi).hi<0):
        raise ValueError("invalid root hints")
    return Interval(lo.lo,hi.hi)


def bounds(j,hints):
    left,right=[number(6)+point(k<<(BITS-9)) for k in (j,j+1)]
    p=number((left,right))
    mid=(left+right)/2
    a=root(p,hints[1])
    ap=(log(1-a)+(number(2)**(-p)/(2+number(2)**(-p)))*log(number(2)))/((p+1)/(1-a)+1/a)
    center=graph.coefficients(mid,root(mid,hints[0]))
    jet=graph.coefficients(graph.Jet(p,1),graph.Jet(a,ap))
    radius=(right-left)/2
    return [f+Interval(-radius.hi,radius.hi)*g.derivative for f,g in zip(center,jet)]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--generate",type=Path)
    mode.add_argument("--verify",type=Path)
    args=parser.parse_args()
    if args.generate:
        cells=[]
        for j in range(CELLS):
            l,r=6+j/512,6+(j+1)/512
            m=(l+r)/2
            cells.append([hint(m,m),hint(l,r)])
    else:
        data=json.loads(args.verify.read_text(encoding="utf-8"))
        if (data["bits"],data["log_terms"],data["exp_terms"])!=(BITS,LOG_TERMS,EXP_TERMS):
            raise ValueError("wrong arithmetic configuration")
        cells=data["root_hints"]
    if len(cells)!=CELLS:
        raise ValueError("coverage gap")
    smallest=(S,None)
    for j,hints in enumerate(cells):
        value=min(v.lo for v in bounds(j,hints))
        if value<=0:
            raise ValueError(("nonpositive Bernstein bound",j,value))
        if value<smallest[0]:
            smallest=(value,j)
    print(f"PASS {CELLS} cells, minimum {smallest[0]}/{S}, cell {smallest[1]}")
    if args.generate:
        args.generate.write_text(json.dumps(dict(bits=BITS,log_terms=LOG_TERMS,exp_terms=EXP_TERMS,
                                                   root_hints=cells),separators=(",",":"))+"\n",encoding="utf-8")


if __name__=="__main__":
    main()

