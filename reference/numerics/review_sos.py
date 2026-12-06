"""Pilot F04's rational vanishing spaces and sparse square-candidate search."""

from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations
from math import gcd, lcm
from time import perf_counter

import numpy as np
from scipy.optimize import linprog
from sympy import Matrix

EDGES = list(combinations(range(5), 2))
INDEX = {e:i for i,e in enumerate(EDGES)}
PERMS = list(permutations(range(5)))
EDGE_PERMS = [tuple(INDEX[tuple(sorted((p[i],p[j])))] for i,j in EDGES) for p in PERMS]
BASE = [()] + [(i,) for i in range(10)] + list(combinations_with_replacement(range(10),2))
VECTOR_BASE = [(a,m) for a in range(10) for m in BASE[:11]]


def gram(i,j):
    return () if i==j else (INDEX[tuple(sorted((i,j)))],)


@cache
def canonical(monomial):
    orbit = {tuple(sorted(p[e] for e in monomial)) for p in EDGE_PERMS}
    key = min(orbit)
    return key


def add_term(poly, mono, coefficient):
    poly[canonical(tuple(sorted(mono)))] += coefficient


def value_at(monomial, antipodes):
    value = Q(1)
    for e in monomial:
        endpoints = set(EDGES[e])
        common = len(endpoints.intersection(antipodes))
        value *= (Q(-1,2),Q(0),Q(-1))[common]
    return value


@cache
def cross_terms(e,f):
    i,j = EDGES[e]
    k,l = EDGES[f]
    return ((gram(i,k)+gram(j,l),1),(gram(i,l)+gram(j,k),-1))


def null_basis(rows):
    source = Matrix(rows)
    vectors = []
    for v in source.nullspace():
        denom = lcm(*(int(c.q) for c in v))
        vector = tuple((i,int(x*denom)) for i,x in enumerate(v) if x)
        vectors.append(vector)
    return source.rank(), vectors


def candidate_vectors(basis):
    yield from basis
    for left,right in combinations(basis,2):
        for sign in (1,-1):
            v = Counter(dict(left))
            for i,c in right:
                v[i] += sign*c
            yield tuple((i,c) for i,c in v.items() if c)


def scalar(vector):
    poly = Counter()
    for i,a in vector:
        for j,b in vector:
            add_term(poly, BASE[i]+BASE[j], a*b)
    return poly


def squared_cross(vector):
    poly = Counter()
    for i,a in vector:
        for j,b in vector:
            e,m = VECTOR_BASE[i]
            f,n = VECTOR_BASE[j]
            for term,sign in cross_terms(e,f):
                add_term(poly,m+n+term,sign*a*b)
    return poly


def determinants():
    for row in combinations(range(5),4):
        for col in combinations(range(5),4):
            poly = Counter()
            for p in permutations(range(4)):
                sign = (-1)**sum(p[i]>p[j] for i,j in combinations(range(4),2))
                add_term(poly,tuple(e for i,j in zip(row,p) for e in gram(i,col[j])),sign)
            yield poly, (row, col)


def moment_delta(power):
    poly = Counter()
    for _ in range(10):
        monomial = [1,1]
        for _ in range(1,power):
            monomial = np.convolve(monomial,[1,1])
        for degree,c in enumerate(monomial):
            add_term(poly,(0,)*degree,int(c)*2**power)
    poly[()] -= 3 + 6*2**power
    return poly


def linear_combination(weighted):
    output = Counter()
    for poly,weight in weighted:
        for monomial,value in poly.items():
            output[monomial] += weight*value
    return output


def target_polynomials():
    return {"q^2":moment_delta(2),"q^3":moment_delta(3),"q^4":moment_delta(4),
            "K":linear_combination([(moment_delta(4),1),(moment_delta(3),-2),
                                    (moment_delta(2),5),(moment_delta(1),8)]),
            "J*":linear_combination([(moment_delta(4),107),(moment_delta(3),-306),
                                     (moment_delta(2),399),(moment_delta(1),-52)])}


def epsilon_direction():
    indices = {m:i for i,m in enumerate(BASE)}
    u0 = tuple((indices[m],1) for m in [()]+[gram(0,j) for j in range(1,5)])
    u1 = tuple((indices[tuple(sorted(gram(0,1)+term))],sign)
               for term,sign in ((gram(0,2),1),(gram(1,2),-1)))
    return linear_combination([(scalar(u0),1),(scalar(u1),1)])


def check_export(record):
    assert list(map(tuple, record["edge_order"])) == EDGES
    assert list(map(tuple, record["scalar_monomials"])) == BASE
    assert [(edge,tuple(m)) for edge,m in record["cross_terms"]] == VECTOR_BASE
    epsilon = Q(record["epsilon"])
    assert epsilon>0
    targets = target_polynomials()
    minors = {indices:poly for poly,indices in determinants()}
    assert set(record["witnesses"]) == {"q^3","K"}
    for label, rows in record["witnesses"].items():
        pieces = [(epsilon_direction(),epsilon)]
        for row in rows:
            w = Q(row["weight"])
            assert w>0
            kind, terms, *sign = row["term"]
            if kind == "minor":
                assert len(sign)==1 and sign[0] in (-1,1)
                indices = tuple(map(tuple, terms))
                pieces.append((minors[indices],w*sign[0]))
            else:
                polynomial = {"scalar":scalar,"cross":squared_cross}[kind](terms)
                pieces.append((polynomial,w))
        assert linear_combination(pieces) == targets[label]
        print(f"{label}: exact exported witness verified")


def canonical_coefficients(poly, keys):
    return tuple(poly[key] for key in keys)


def find_certificate(columns, keys, delta, sos_boundary, witness, labels):
    target = canonical_coefficients(delta, keys)
    direction = canonical_coefficients(witness, keys)
    array = np.array(columns, dtype=np.int64).T
    # Search in the four-degree template with epsilon fixed in advance.
    epsilon = Q(1,256)
    rhs = [value-epsilon*sigma for value,sigma in zip(target,direction)]
    cost = np.ones(len(columns))
    solution = linprog(cost, A_eq=array, b_eq=np.array(rhs,dtype=float), bounds=(0,None),
                       options={"time_limit":4.0}, method="highs")
    if not solution.success:
        return ("open",solution.status), None
    chosen = [i for i,value in enumerate(solution.x) if value>1e-9]
    reduced = Matrix(array[:,chosen].tolist())
    try:
        weights = list(reduced.gauss_jordan_solve(Matrix(rhs))[0])
    except ValueError:
        return ("reconstruction-open",), None
    if any(not w.is_Rational or w<0 for w in weights):
        return ("reconstruction-open",), None
    exact = [Q(int(w.p),int(w.q)) for w in weights]
    assert all(sum(columns[i][j]*weight for i,weight in zip(chosen,exact)) == rhs[j]
               for j in range(len(keys)))
    strongest = max([epsilon.denominator.bit_length()]+[abs(w.numerator).bit_length() for w in exact]
                    +[w.denominator.bit_length() for w in exact])
    rows = [{"weight": str(w), "term": labels[i]} for i,w in zip(chosen,exact) if w>0]
    return ("exact",sum(i<sos_boundary and w>0 for i,w in zip(chosen,exact)),len(rows),strongest), rows


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--verify", type=Path)
    args = parser.parse_args()
    if args.verify:
        check_export(json.loads(args.verify.read_text(encoding="utf-8")))
        return
    start = perf_counter()
    t_matrices = [set(e) for e in EDGES]
    scalar_rank,scalar_base = null_basis([[value_at(m, t) for m in BASE] for t in t_matrices])
    vector_rank,vector_basis = null_basis([
        [sum(sign*value_at(m+term,t) for term,sign in cross_terms(e,f)) for e,m in VECTOR_BASE]
        for t in t_matrices for f in range(10)
    ])
    keys = sorted({canonical(m) for degree in range(5) for m in combinations_with_replacement(range(10),degree)})
    assert len(keys)==29
    terms = {}
    for basis,expand,kind in ((scalar_base,scalar,"scalar"),(vector_basis,squared_cross,"cross")):
        for vector in candidate_vectors(basis):
            column = canonical_coefficients(expand(vector),keys)
            if any(column):
                terms.setdefault(column,(kind,vector))
    columns = sorted(terms)
    sos_boundary = len(columns)
    minor_terms = {}
    for poly,indices in determinants():
        for sign in (1,-1):
            column = tuple(sign*c for c in canonical_coefficients(poly,keys))
            if any(column):
                minor_terms.setdefault(column,("minor",indices,sign))
    columns.extend(sorted(minor_terms))
    labels = [terms[col] for col in columns[:sos_boundary]] + [minor_terms[col] for col in columns[sos_boundary:]]
    witness = epsilon_direction()
    targets = target_polynomials()
    witnesses = {}
    for label,delta in targets.items():
        stats, rows = find_certificate(columns,keys,delta,sos_boundary,witness,labels)
        print(label,stats)
        if rows is not None:
            witnesses[label] = rows
    if args.output:
        result = {"epsilon": "1/256", "edge_order": EDGES, "scalar_monomials": BASE,
                  "cross_terms": VECTOR_BASE, "witnesses": witnesses}
        args.output.write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print(f"Elapsed {perf_counter()-start:.3f} s")


if __name__ == "__main__":
    main()

