"""Export and replay rational exponent bounds for the two Riesz phase endpoints."""
import argparse
import json
from fractions import Fraction as Q
from pathlib import Path
import review_riesz as phase

S=2**52
ENDPOINTS=[(Q(158,21),Q(13910185,10**8),Q(13910187,10**8)),
           (Q(617,82),Q(13909683,10**8),Q(13909684,10**8))]


def run(data,generate=False):
    original=phase.rational_power_bounds
    used=set()
    def bound(base, exponent):
        if exponent<0:
            a,b=bound(base,-exponent)
            return 1/b,1/a
        key=f"{base}:{exponent}"
        if generate and key not in data:
            a,b=original(base,exponent)
            data[key]=[int(a*S),int(b*S)]
        lo,hi=data[key]
        assert 0<lo<=hi
        p,q=exponent.numerator,exponent.denominator
        numerator=base.numerator**p*S**q
        factor=base.denominator**p
        assert lo**q*factor<=numerator<=hi**q*factor
        used.add(key)
        return Q(lo,S),Q(hi,S)
    phase.rational_power_bounds=bound
    try:
        differences=[phase.energy_gap(*e) for e in ENDPOINTS]
    finally:
        phase.rational_power_bounds=original
    assert set(data)==used and differences[0][0]>Q(1,100000) and differences[1][1]<-Q(1,60000)
    print("PASS endpoint power tables, signs:",[list(map(float,x)) for x in differences])


def main():
    parser=argparse.ArgumentParser()
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--generate",type=Path)
    mode.add_argument("--verify",type=Path)
    args=parser.parse_args()
    if args.generate:
        data={}
        run(data,True)
        args.generate.write_text(json.dumps(data,sort_keys=True,indent=2)+"\n",encoding="utf-8")
    else:
        run(json.loads(args.verify.read_text(encoding="utf-8")))

if __name__=="__main__":
    main()

