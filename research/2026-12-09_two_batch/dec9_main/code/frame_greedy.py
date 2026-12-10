"""Compare affine matroid greedy to every five-element affine basis."""
from itertools import combinations
from random import Random
import json

def insert(pivots,n):
    while n:
        i=n.bit_length()-1
        if pivots[i]:n^=pivots[i]
        else:pivots[i]=n;return True
    return False

def greedy(weights):
    pivots=[0]*5;selected=[]
    for i in sorted(range(16),key=lambda k:(-weights[k],k)):
        if insert(pivots,16|i):selected.append(i)
    return selected

def main():
    bases=[]
    for B in combinations(range(16),5):
        pivots=[0]*5
        if all(insert(pivots,16|i) for i in B):bases.append(B)
    rng=Random(20261209)
    weights=[[0]*16,[1]*16,[15 if i in (0,1,2,4,8) else 0 for i in range(16)]]
    for _ in range(100):
        board=rng.sample(range(256),72)
        for axis in (lambda n:n//16,lambda n:n%16):
            weights.append([sum(axis(x)==i for x in board) for i in range(16)])
    for a in weights:
        assert sum(a[i] for i in greedy(a))==max(sum(a[i] for i in B) for B in bases)
    assert len(bases)==2688
    return dict(affine_bases=len(bases),degree_vectors=len(weights),seed=20261209,disagreements=0)
if __name__=='__main__':print(json.dumps(main(),sort_keys=True))
