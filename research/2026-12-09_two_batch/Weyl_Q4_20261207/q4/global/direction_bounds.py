"""Exact local necessary cost for untouched quotient hyperplanes at q=4."""
from itertools import combinations
from functools import lru_cache
import json

def rank(points):
    pivots = {}
    for x in points:
        while x and x.bit_length() in pivots:
            x ^= pivots[x.bit_length()]
        if x:
            pivots[x.bit_length()] = x
    return len(pivots)

def plane_mask(a,b):
    return sum(1<<x for x in range(8) if (x&a).bit_count()%2==b)

PLANES=[plane_mask(a,b) for a in range(1,8) for b in range(2)]

@lru_cache(None)
def spans_lift(mask):
    return rank(16|i for i in range(16) if mask>>i&1)>=4

def cost(first):
    touched=[x for x in range(8) if first>>x&1]
    missing=[i for i in range(16) if not first>>(i%8)&1]
    planes=[p|(p<<8) for p in PLANES if not p&first]
    if not planes:
        return 0
    for s in range(4,len(missing)+1):
        for subset in combinations(missing,s):
            mask=sum(1<<i for i in subset)
            if all(spans_lift(mask&p) for p in planes):
                if rank([8|x for x in touched]+[8|(i%8) for i in subset])==4:
                    return s
    raise AssertionError(first)

def main():
    table={}
    for first in range(256):
        m=first.bit_count()
        table.setdefault(m,set()).add(cost(first))
    smallest={m:min(costs) for m,costs in table.items()}
    print(json.dumps(dict(additional_by_touched={k:sorted(v) for k,v in table.items()},
                          min_terminal_by_first_edges={
                              e:e+min(smallest[m] for m in range((e+1)//2,min(e,8)+1))
                              for e in range(17)}),indent=2))

if __name__=='__main__':
    main()
