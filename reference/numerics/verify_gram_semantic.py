"""Replay semantic square and minor data, independently of the SDP search."""
import json
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations,combinations_with_replacement,permutations
from math import comb
from pathlib import Path


EDGES=list(combinations(range(5),2))
EDGE_ID={edge:i for i,edge in enumerate(EDGES)}
SCALAR=[m for k in range(3) for m in combinations_with_replacement(range(10),k)]
VECTOR=[(e,m) for e in range(10) for m in SCALAR[:11]]
WEIGHTS=[{():1},{():1,(0,):1},{():1,(0,):-1},{():1,(0,0):-1},
         {():1,(0,):2,(0,0):1},{():1,(0,):-2,(0,0):1}]


def exponents(m):
    arr=[0]*10
    for e in m:
        arr[e]+=1
    return tuple(arr)


def orbit_map(d):
    maps=[[EDGE_ID[tuple(sorted((p[i],p[j])))] for i,j in EDGES] for p in permutations(range(5))]
    index={}
    for n in range(d+1):
        for m in combinations_with_replacement(range(10),n):
            if m in index:
                continue
            orbit={tuple(sorted(p[e] for e in m)) for p in maps}
            representative=min(map(exponents,orbit))
            index.update((u,representative) for u in orbit)
    return index


def gram(i,j):
    return () if i==j else (EDGE_ID[tuple(sorted((i,j)))],)


def dot(e,f):
    a,b=EDGES[e]
    c,d=EDGES[f]
    return [(gram(a,c)+gram(b,d),1),(gram(a,d)+gram(b,c),-1)]


def replay(path):
    cert=json.loads(path.read_text(encoding="utf-8"))
    name=path.stem.removesuffix("_exact").removeprefix("gram_")
    degree={"q2":2,"q4":4,"q5":5,"q5_minus_25q":5,"q6":6}[name]
    limit=max(4,degree)
    orbit=orbit_map(limit)
    residual=Counter()

    def add(m,c):
        if c:
            residual[orbit[tuple(sorted(m))]]+=c

    def square(v,is_cross,weight,factors):
        # Collapse symmetry first and scale once per orbit, preventing large
        # rational denominators from entering the polynomial multiplication.
        unscaled=Counter()
        for i,a in v:
            for j,b in v:
                if is_cross:
                    e,m=VECTOR[i]
                    f,n=VECTOR[j]
                    terms=[(m+n+suffix,c) for suffix,c in dot(e,f)]
                else:
                    terms=[(SCALAR[i]+SCALAR[j],1)]
                for mon,c in terms:
                    for w,u in factors.items():
                        unscaled[orbit[tuple(sorted(mon+w))]]+=a*b*c*u
        for k,v in unscaled.items():
            residual[k]+=v*weight

    assert list(map(tuple,cert["edge_order"]))==EDGES
    assert list(map(tuple,cert["scalar_basis"]))==SCALAR
    assert [(e,tuple(m)) for e,m in cert["cross_basis"]]==VECTOR
    epsilon=Q(cert["epsilon"])
    assert epsilon>0
    u0=[(SCALAR.index(m),1) for m in [()]+[gram(0,j) for j in range(1,5)]]
    u1=[(SCALAR.index(tuple(sorted(gram(0,1)+gram(x,2)))),s) for x,s in ((0,1),(1,-1))]
    square(u0,False,epsilon,{():1})
    square(u1,False,epsilon,{():1})
    for t in cert["terms"]:
        w=Q(t["weight"])
        kind=t["type"]
        if kind=="minor":
            i,j=t["row"],t["col"]
            assert len(i)==len(j)==len(set(i))==len(set(j))==4 and set(i+j)<=set(range(5))
            m=tuple(t["monomial"])
            assert len(m)<=limit-4
            for p in permutations(range(4)):
                parity=(-1)**sum(p[a]>p[b] for a,b in combinations(range(4),2))
                add(m+tuple(e for a,b in enumerate(p) for e in gram(i[a],j[b])),w*parity)
        else:
            assert kind in ("scalar","cross") and w>0
            factors={tuple(m):c for m,c in t["weight_polynomial"]}
            assert factors in WEIGHTS
            square(t["vector"],kind=="cross",w,factors)
    def moment_diff(n,weight):
        for e in range(10):
            for k in range(n+1):
                add((e,)*k,-weight*2**n*comb(n,k))
        add((),weight*(3+6*2**n))
    moment_diff(degree,1)
    if name=="q5_minus_25q":
        moment_diff(1,-25)
    assert all(x==0 for x in residual.values())
    print("PASS independent semantic Gram replay",name)
    return name


if __name__=="__main__":
    for p in sorted(Path(".").glob("gram_*_exact.json")):
        replay(p)

