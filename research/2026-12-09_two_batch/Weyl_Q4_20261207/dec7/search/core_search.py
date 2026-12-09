"""Exact necessary cell-count inequalities around a five-column bootstrap.

The reference board is only used to select a hard family. Actual first boards
may be completely arbitrary. Coordinates are xy, x high nibble.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations
from functools import cache
from fractions import Fraction
from math import comb
import json

FRAME=(0,1,2,4,8)
U=(0,1,2)
inside=frozenset(FRAME)
# Barycentric Hamming weight on the five-element affine frame.
def frame_weight(x):
    return x.bit_count() + (x.bit_count()%2==0)
def cell_type(x,y):
    return (frame_weight(x), 0 if y in U else 1 if y==3 else 2)
types=[(s,t) for s in (1,3,5) for t in range(3)]
labels=[f'f{s}_{("holes","fourth","external")[t]}' for s,t in types]
cell_class=[types.index(cell_type(*divmod(c,16))) for c in range(256)]
orbit_size=[cell_class.count(i) for i in range(len(types))]

def make_map(images):
    return tuple(images[0]^((images[0]^images[1]) if x&1 else 0)
                 ^((images[0]^images[2]) if x&2 else 0)
                 ^((images[0]^images[3]) if x&4 else 0)
                 ^((images[0]^images[4]) if x&8 else 0) for x in range(16))

def families():
    for hidden in combinations(FRAME,3):
        for known in permutations(range(4,16),2):
            if known[0]//4==known[1]//4:
                continue
            fixed=dict(zip((x for x in FRAME if x not in hidden),known))
            maps=[]
            for targets in permutations(U):
                values=dict(zip(hidden,targets))|fixed
                g=make_map([values[x] for x in FRAME])
                assert len(set(g))==16
                maps.append(g)
            yield fixed,maps

def rank(vectors):
    pivots={}
    for v in vectors:
        while v and v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        if v: pivots[v.bit_length()]=v
    return len(pivots)

def eval_word(x):
    return 1+(x<<1)+sum((x>>i&x>>j&1)<<k for k,(i,j) in enumerate(combinations(range(4),2),5))

def calculate():
    # For a fixed collection of cells present in common regressions:
    # original occupied frame subset free => costs refer to extra cells.
    total=Counter()
    counts=defaultdict(Counter)
    map_load=Counter()
    pair_types=Counter()
    for fixed,gs in families():
        total['fibers']+=1
        total['maps']+=len(gs)
        for g in gs:
            for x,y in enumerate(g):
                if x not in fixed:
                    map_load[16*x+y]+=1
        for g,h in combinations(gs,2):
            P=[x for x in range(16) if g[x]==h[x]]
            read0=frozenset(fixed)
            c=rank(eval_word(x) for x in P)
            pair_types[c]+=1
            for x in range(16):
                if x in P:
                    if x not in read0:
                        counts[c,'share'][16*x+g[x]]+=1
                else:
                    counts[c,'diff'][16*x+g[x]]+=1
                    counts[c,'diff'][16*x+h[x]]+=1
    def compress(counter):
        res=[]
        for i in range(9):
            v={counter[c] for c in range(256) if cell_class[c]==i}
            assert len(v)==1,(i,v)
            res.append(next(iter(v)))
        return res
    return dict(fibers=total['fibers'],maps=total['maps'],labels=labels,orbit_sizes=orbit_size,
                individual_incidence=compress(map_load),
                pair_counts=dict(sorted(pair_types.items())),
                pair_incidence={f"{c}_{key}":compress(val) for (c,key),val in sorted(counts.items())})

def cutoff(b):
    # For a zero-extra-hit first transcript with the two core signs provided.
    # Two maps can differ by a transposition (c=7) or a 3-cycle (c=4).
    # Every 3-element subset of S3 includes a same-parity pair.
    if b<9: return 0
    if b<13: return 1
    if b<17: return 2
    if b<18: return 3
    if b<23: return 4
    return 6

def summarize(data):
    mask=data['individual_incidence']; assert mask==[1152,0,0,0,576,432,0,0,480],mask
    # Only coordinates with positive hard-family incidence beyond the core
    # can contribute. The off-frame maximum is 576.
    result=[]
    for p in range(56,75):
        b=81-p
        need=960*(6-cutoff(b))
        result.append(dict(first=p,second_budget=b,necessary_total_extra_hits=need,
                           max_in_frame=1152,max_outside_frame=576,
                           normalized_min_score=(need+575)//576))
    return result

# Three even and three odd permutations form the two shores of K_{3,3}.
# A non-common informative address hits exactly the two ends of one edge.
def unseen_lower(e,o,r):
    a,b=sorted((e,o),reverse=True)
    if a==0:return 0
    if a==1:return (15 if b==1 else 11)-r
    if a==2:return 18+b-r
    return 25-r

@cache
def local_edges(b,r):
    best=100
    for mask in range(512):
        mult=[1]*9
        inc=[[k for k in range(9) if mask>>k&1 and (k//3==i if i<3 else k%3==i-3)] for i in range(6)]
        if unseen_lower(sum(not v for v in inc[:3]),sum(not v for v in inc[3:]),r)>b:continue
        valid=True
        for e in range(9):
            if mask>>e&1 and len(inc[e//3])==len(inc[3+e%3])==1:
                if b<8:
                    valid=False;break
                mult[e]=max(1,15-b-r)
        if valid:best=min(best,sum(mult[e] for e in range(9) if mask>>e&1))
    return best

@cache
def local_total(b,common):
    tau=[local_edges(b,r) for r in range(2,5)]
    candidates=[]
    for a,c in combinations(range(3),2):
        if 960*a<=common<=960*c:
            candidates.append(Fraction(960*c-common,c-a)*tau[a]+Fraction(common-960*a,c-a)*tau[c])
    return min(candidates)

def cone_distance(p):
    b=81-p
    min_out=8 if p>=71 else 2 if p>=67 else 1
    for missing in range(max(0,65-p),66):
        extra=p-65+missing
        for a in range(min(15,extra-min_out)+1):
            out=extra-a
            for common_candidates in range(out+1):
                # Generously count *all* such queries at the most favorable
                # weight 96, even after the ten eligible fourth-label slots run out.
                J=min(1920,96*common_candidates)
                T=576*a+216*(out-common_candidates)
                required=max(960*(6-cutoff(b)),5760*(9-b))
                if T>=local_total(b,J) and 2*T+6*J>=required:
                    return dict(first=p, second_budget=b, minimum_core_omissions=missing,
                                minimum_outside_frame=min_out,
                                min_variable_edges_by_additional_common=[local_edges(b,r) for r in (2,3,4)])
    raise RuntimeError(p)


if __name__=='__main__':
    data=calculate()
    data['simple_occupancy']=summarize(data)
    data['core_omissions']=[cone_distance(p) for p in range(56,75)]
    print(json.dumps(data,indent=2))
