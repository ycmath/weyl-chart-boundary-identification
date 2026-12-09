"""Check all gap-certificate inequalities on a genuine 82-query protocol."""
import itertools
import json
import math
import verify_lower74 as checker

def matrices():
    for a,b,c,d in itertools.permutations(range(1,16),4):
        if c==a^b or d in {a^b,a^c,b^c,a^b^c}:
            continue
        yield (a,b,c,d)

def main():
    checker.BUDGET=82
    p,h=75,4
    hist=[0]*17
    for basis in matrices():
        for translation in range(16):
            # Five first columns at an affine input frame; only row zero omitted.
            hist[sum((translation^v)!=0 for v in (0,*basis))]+=1
    assert sum(hist)==322560 and sum(i*n for i,n in enumerate(hist))==p*20160
    second=sum(math.comb(i,2)*n for i,n in enumerate(hist))
    pair_count,remainder=divmod(second,1344)
    assert remainder==0
    board=[(x,y) for x in (0,1,2,4,8) for y in range(1,16)]
    assert pair_count==sum(x!=z and y!=w for (x,y),(z,w) in itertools.combinations(board,2))
    largest_hit,lo,hi=checker.parameters(p,h)
    assert lo<=pair_count<=hi
    rows,values,caps=checker.constraints(p,h,pair_count,largest_hit)
    lhs=[sum(x*n for x,n in zip(row,hist)) for row in rows]
    assert lhs[:3]==values[:3]
    assert all(value<=bound for value,bound in zip(lhs[3:],values[3:]))
    assert all(n<=cap for n,cap in zip(hist,caps))
    print(json.dumps(dict(budget=82, first=75, signed_completion_max=7,
        map_count=sum(hist), nonzero_bins={i:n for i,n in enumerate(hist) if n},
        pair_count=pair_count, satisfied_rows=len(rows), satisfied_box=True),indent=2))
if __name__=='__main__':
    main()
