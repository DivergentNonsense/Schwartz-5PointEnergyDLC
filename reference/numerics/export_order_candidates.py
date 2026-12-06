"""Independent weak-order enumeration via strict extensions and adjacent merges."""
import json
from collections import Counter
from pathlib import Path

from review_orders import FULL, RELATIONS, canonical, coarsen, generate_layers, ranks, reverse_layers, screen


def merge_extensions():
    weak=set()
    strict=0
    rules={b:sum(1<<a for a,c in RELATIONS if b==c) for b in range(10)}

    def extend(order, remaining):
        if not remaining:
            yield order
            return
        for b in range(10):
            if (remaining>>b)&1 and not (remaining&rules[b]):
                yield from extend(order+(b,), remaining^(1<<b))

    for order in extend((),FULL):
        strict+=1
        prefix=[(1<<order[0],)]
        for x in order[1:]:
            b=1<<x
            prefix=[q+(b,) for q in prefix]+[q[:-1]+(q[-1]|b,) for q in prefix if not q[-1]&rules[x]]
        weak.update(prefix)
    return weak,strict


def main():
    a=set(generate_layers(FULL))
    b,strict=merge_extensions()
    if a!=b or strict!=3168:
        raise ValueError((len(a-b),len(b-a),strict))
    records={}
    screens=Counter()
    fixed=0
    for q in a:
        status=screen(q)
        if status:
            screens[status]+=1
            continue
        r=reverse_layers(q)
        if q==r:
            fixed+=1
            continue
        if ranks(q)>ranks(r):
            continue
        direct=coarsen(q)
        group=canonical(direct)
        key="".join(map(str,ranks(q)))
        records[key]=["".join(map(str,ranks(group))),group!=direct]
    assert (len(a),len(records),len(set(v[0] for v in records.values())))==(38829,15850,89)
    assert screens=={1:549,2:6580} and fixed==0
    Path("order_candidates.json").write_text(json.dumps(records,sort_keys=True,separators=(",",":"))+"\n",encoding="utf-8")
    print("PASS exact weak-order set match:",len(a),strict,len(records),dict(screens),fixed)


if __name__=="__main__":
    main()

