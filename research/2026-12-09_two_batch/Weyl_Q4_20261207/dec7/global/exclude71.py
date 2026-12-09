"""Exact five-row shadow certificate excluding any 71+10 signed-graph protocol."""
from itertools import combinations
from collections import Counter
import json

def flats():
    return [
        [1<<x for x in range(16)],
        [(1<<x)|(1<<y) for x,y in combinations(range(16),2)],
        [sum(1<<x for x in a) for a in combinations(range(16),4) if a[0]^a[1]^a[2]^a[3]==0],
        [sum(1<<x for x in range(16) if (a&x).bit_count()%2==b) for a in range(1,16) for b in range(2)]
    ]

def main():
    f=flats()
    planes=set(f[2]); rule=((0,1,20160,1),(1,2,1344,1),(2,3,96,7),(2,4,96,3),(3,4,8,34))
    mins={}; minima=Counter()
    for z in range(1,65536):
        j=z.bit_count()
        score=454*j
        for t,k,e,w in rule:
            n=sum((z&x).bit_count()==k and (t!=3 or (z&x) not in planes) for x in f[t])
            score+=w*(e*int(j==k)-1)*n
        if j not in mins or score<mins[j]:
            mins[j]=score; minima[j]=0
        minima[j]+=score==mins[j]
    assert min(mins.values())==2015 and 16*2015>71*454
    return dict(nonempty_masks=65535,min_score=min(mins.values()),
                min_score_by_hits=mins,multiplicity_for_minimum_at_each_size=minima,
                numerator_gap=16*2015-71*454,weights=[x[3] for x in rule])

if __name__=='__main__':
    print(json.dumps(main(),indent=2))
