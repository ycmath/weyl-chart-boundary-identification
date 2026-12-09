"""Two-batch affine-graph oracle, F_2^4. All arithmetic determining a decision is exact."""
from functools import lru_cache
from collections import Counter
import argparse
import json
import numpy as np

N = 16
D = 11


def gf2_rank(vectors):
    pivots = {}
    for v in map(int, vectors):
        while v and v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        if v:
            pivots[v.bit_length()] = v
    return len(pivots)


def feat(x):
    return (1 | (x << 1) | sum((((x>>a)&(x>>b)&1) << k) for k,(a,b)
                    in enumerate(((a,b) for a in range(4) for b in range(a+1,4)),5)))


@lru_cache(None)
def eval_rank(mask):
    return gf2_rank(feat(x) for x in range(N) if mask>>x&1)


@lru_cache(None)
def permutations():
    # Build lists of images of all x in the growing standard affine flats.
    table=np.arange(N,dtype=np.uint8).reshape(-1,1)
    for _ in range(4):
        i,y=np.nonzero(~(table[:,:,None]==np.arange(N)).any(axis=1))
        block=table[i]
        table=np.concatenate([block,block ^ block[:,:1] ^ y.astype(np.uint8)[:,None]],axis=1)
    assert table.shape==(322560,16)
    return table


def board_from_hex(data):
    hexes=data['hex_cells'].split() if isinstance(data,dict) else data
    cells=[int(s,16) if isinstance(s,str) else int(s[0])*16+int(s[1]) for s in hexes]
    if len(cells)!=len(set(cells)) or any(c<0 or c>255 for c in cells):
        raise ValueError("expected distinct xy cells")
    board=np.zeros((N,N),dtype=bool)
    board.reshape(-1)[cells]=True
    return board


def groups(board):
    maps=permutations()
    hit=board[np.arange(N),maps]
    # Compress sixteen first answers as 16 bytes: y+1 for hits, 0 for misses.
    a=np.ascontiguousarray((maps+1)*hit).view('V16').ravel()
    order=np.argsort(a,kind='stable')
    sig=a[order]
    breaks=np.r_[0,np.flatnonzero(sig[1:]!=sig[:-1])+1,len(sig)]
    return maps,hit,order,breaks


def mask_of(bits):
    return sum(1<<i for i,b in enumerate(bits) if b)


def agree_mask(g,f):
    return mask_of(a==b for a,b in zip(g,f))


def fixed_family_chunk(G):
    return mask_of((G==G[0]).all(axis=0))


def basis_queries(G, first_mask):
    # A simultaneous interpolation basis, with cost of possible output values.
    counts=[len(set(map(int,G[:,x]))) for x in range(N)]
    weights=[0 if first_mask>>x&1 else w for x,w in enumerate(counts)]
    mask=0
    second=[]
    for x in sorted(range(N),key=weights.__getitem__):
        if eval_rank(mask|(1<<x))>eval_rank(mask):
            mask|=1<<x
            if weights[x]:
                second.extend(16*x+y for y in sorted(set(map(int,G[:,x]))))
    assert eval_rank(mask)==D
    return second


def shear_families(board,g):
    """Return (output direction, nullity, common input mask, exact subfamily cost)."""
    g=np.asarray(g)
    inverse=np.argsort(g)
    hit=board[np.arange(16),g]
    first_rank=eval_rank(mask_of(hit))
    for v in range(1,16):
        # Kernel conditions l(a)=0 plus affine evaluations at all blocking inputs.
        a=int(inverse[int(g[0])^v])
        block=np.flatnonzero(hit | board[np.arange(16),g^v])
        rows=[a]+[16|int(x) for x in block]
        s=5-gf2_rank(rows)
        forms=[f for f in range(32) if all((f&r).bit_count()%2==0 for r in rows)]
        assert len(forms)==1<<s
        fixed=mask_of(all((f&(16|x)).bit_count()%2==0 for f in forms) for x in range(16))
        yield (v,s,fixed,2*D-eval_rank(fixed)-first_rank)


def cost_low_budget(G,hit,cap):
    """Exact if <=cap, otherwise a proved lower bound. Contract: cap<=13."""
    if cap>13:
        raise ValueError("this oracle supports a terminal budget up to 13")
    m=len(G)
    r=eval_rank(hit)
    if m==1:
        return D-r,"singleton"
    eq=agree_mask(G[0],G[1])
    if m==2:
        return 2*D-r-eval_rank(eq),"pair"
    # Three maps imply cost >=12; much faster on very large fibers.
    if cap<12:
        return 12,"three_or_more"
    # When one comparison is not a hyperplane we immediately get >=14.
    if eq.bit_count()!=8:
        return 2*D-r-eval_rank(eq),"nonhyperplane_pair"
    if m>3:
        return 14,"four_or_more"
    eq2=agree_mask(G[0],G[2])
    eq12=agree_mask(G[1],G[2])
    if min(eq2.bit_count(),eq12.bit_count())<8:
        return max(2*D-r-eval_rank(eq2),2*D-r-eval_rank(eq12)),"nonhyperplane_pair"
    if eq==eq2:
        return 7-r+4*m,"same_form"
    # Exactly three in a full fiber is incompatible with independent same-vector forms.
    raise AssertionError("missing shear closure")


def check_board(board,cap=None):
    m,h,order,split=groups(board)
    p=int(board.sum())
    cap=81-p if cap is None else cap
    if cap>13:
        raise ValueError("terminal budget must be <=13")
    sizes=np.diff(split)
    unique,count=np.unique(sizes,return_counts=True)
    # Singletons: rank depends only on a 16-bit occupancy mask.
    mask=np.sum(h*(1<<np.arange(N)),axis=1)
    ids=order[split[:-1][sizes==1]]
    sigcounts=np.bincount(mask[ids],minlength=65536)
    costs=Counter()
    for z in np.flatnonzero(sigcounts):
        costs[D-eval_rank(int(z))]+=int(sigcounts[z])
    for j in np.flatnonzero(sizes!=1):
        entries=order[split[j]:split[j+1]]
        val,_=cost_low_budget(m[entries],int(mask[entries[0]]),cap)
        costs[val]+=1
    return dict(first=p,second_budget=cap,accepted=max(costs)<=cap,
                histogram_of_fiber_sizes=dict(zip(map(int,unique),map(int,count))),
                certified_fiber_cost_or_lower_histogram=dict(sorted(costs.items())),
                bad_fibers=sum(n for c,n in costs.items() if c>cap))


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument("board")
    ap.add_argument("--cap",type=int,default=None)
    args=ap.parse_args()
    with open(args.board) as f: board=board_from_hex(json.load(f))
    print(json.dumps(check_board(board,args.cap),indent=2))
