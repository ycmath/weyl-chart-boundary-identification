"""Exact lower bound after a fixed minimum-hit first transcript.

The terminal negative-priority support must be isolated by all its negative
queries. For each output displacement, quotient affine evaluation rank must
be q. Further negatives can raise one rank by at most one.
"""
from collections import Counter
from itertools import product
import json

def rank(rows):
    basis={}
    for value in rows:
        while value:
            bit=value.bit_length()-1
            if bit in basis:value^=basis[bit]
            else:basis[bit]=value;break
    return len(basis)

def support_bound(first,g):
    """Bound for terminal support g, provided first transcript is hit-minimal."""
    n=len(g);q=n.bit_length()-1
    assert n==1<<q and sorted(g)==list(range(n))
    inv=[0]*n
    for x,y in enumerate(g):inv[y]=x
    negatives=[(x,y) for x,y in first if y!=g[x]]
    grouped=[[] for _ in range(n)]
    for x,y in negatives:grouped[y^g[x]].append(n|x)
    rows=[]
    for v in range(1,n):
        direction=inv[g[0]^v]
        r=rank(grouped[v]+[direction])-1
        assert 0<=r<=q
        rows.append(dict(displacement=v,negative_count=len(grouped[v]),rank=r,deficit=q-r))
    D=1+q+q*(q-1)//2
    deficit=sum(r['deficit'] for r in rows)
    return dict(first=len(first),first_hits=len(first)-len(negatives),first_negatives=len(negatives),
                phase_dimension=D,additional_negatives=deficit,
                unavoidable_total=len(negatives)+deficit+D,
                excess_over_fully_adaptive=len(negatives)-sum(r['rank'] for r in rows),directions=rows)

def maps(q):
    n=1<<q
    table=[[b] for b in range(n)]
    for _ in range(q):
        table=[g+[v^g[0]^y for v in g] for g in table for y in range(n) if y not in g]
    return table

def transcript(first,g):
    return tuple((x,y) for x,y in first if g[x]==y)

def run():
    G=maps(4);assert len(G)==322560
    result={}
    for holes in ((0,1),(0,1,2),(0,1,2,3)):
        first=tuple((x,y) for x in (0,1,2,4) for y in range(16) if y not in holes)
        minimum=min(sum(g[x]==y for x,y in first) for g in G)
        identity=list(range(16));sig=transcript(first,identity)
        assert len(sig)==minimum
        fiber=[g for g in G if transcript(first,g)==sig]
        checks=[support_bound(first,g) for g in fiber]
        hist=Counter(c['unavoidable_total'] for c in checks)
        assert len(hist)==1
        result[str(len(first))]=dict(holes=holes,min_first_hits=minimum,normalized_fiber_size=len(fiber),
              lower_after_first=next(iter(hist)),supports_checked=len(fiber),identity=checks[0])
    assert result['56']['lower_after_first']==73
    assert result['52']['lower_after_first']==72
    assert result['48']['lower_after_first']==71
    return result
if __name__=='__main__':print(json.dumps(run(),indent=2))
