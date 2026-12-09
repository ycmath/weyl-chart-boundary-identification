"""Audit the first-size lower bound for two batches with total cost 81."""
from collections import Counter
from itertools import combinations
import json

from direction_bounds import cost, rank

def dot(a,x):
    return (a&x).bit_count()%2

def affine_map(table):
    return all((table[0]^table[x]^table[y])==table[x^y]
               for x in range(len(table)) for y in range(len(table)))

def small_profiles():
    additional={m:min(cost(s) for s in range(256) if s.bit_count()==m) for m in range(9)}
    required={e:e+min(additional[m] for m in range((e+1)//2,min(8,e)+1))
              for e in range(15)}
    required[0]=max(required[0],11) # Entire parallel translate is a candidate.
    types=[(e,required[e]-4) for e in range(15) if e!=4]
    # Since every exceptional direction contributes at least one to slack,
    # at most ten entries can differ from four. Enumerate each multiset once.
    def visit(chosen, remaining, start):
        hmax=(60+sum(e-4 for e in chosen))//15
        for h in range(hmax+1):
            p=60+sum(e-4 for e in chosen)+h
            if p<=55:
                yield (p,h,chosen)
        for i in range(start,len(types)):
            e,c=types[i]
            if c<=remaining:
                yield from visit(chosen+(e,),remaining-c,i)
    return required, sorted(visit((),10,0))

def check_incidence_profiles():
    # A profile deleting h diagonal first hits leaves at most 81-p+h cells
    # on the two directions and the terminal diagonal, including those h hits.
    cases=[]
    for p,h,first_edges in ((54,0,(1,1)),(55,1,(1,1)),(55,0,(1,2))):
        survivors=[]
        for d in range(11,17):
            for a in range(8,17):
                for b in range(8 if first_edges[1]==1 else 6,17):
                    if d+a+b>81-p+h:
                        continue
                    # Each incidence family counts identity with all d diagonal
                    # readings and each of its other maps at least eleven.
                    if 4*(d+a+2)<77+d:
                        continue
                    if first_edges[1]==1:
                        if 4*(d+b+2)<77+d:
                            continue
                    elif 2*(d+b+4)<33+d:
                        continue
                    survivors.append((d,a,b))
        assert not survivors
        cases.append((p,h,first_edges))
    return cases

def test_planes():
    # Normalize v=1, w=2, D={0,1,2,3}, P={0,...,7}; the affine symmetry
    # of the chart sends every pair and D-invariant hyperplane to these.
    v,w,z=1,2,3
    Dcosets=[set(range(4*k,4*(k+1))) for k in range(4)]
    P=set(range(8))
    checked=Counter()
    for cells in combinations(range(16),4):
        X=set(cells)
        empty=next((i for i,C in enumerate(Dcosets) if C.isdisjoint(X)),None)
        if empty is not None:
            free=next(i for i in (0,1) if i!=empty)
            label=[None]*4
            label[empty]=z
            label[free]=w
            other=[i for i in range(4) if label[i] is None]
            label[other[0]],label[other[1]]=0,v
            mapping=[x^label[x//4] for x in range(16)]
            unseen=Dcosets[empty]
            checked['empty_coset']+=1
        else:
            # Find a v-invariant affine m for which P AND m is a plane
            # avoiding the first z-addresses.
            for linear in range(0,16,2):
                for const in range(2):
                    m=[dot(linear,x)^const for x in range(16)]
                    unseen={x for x in P if m[x]}
                    if len(unseen)==4 and not (unseen&X):
                        break
                else:
                    continue
                break
            else:
                raise AssertionError(cells)
            mapping=[x^(w if x in P else 0)^(v if m[x] else 0) for x in range(16)]
            checked['transversal']+=1
        assert len(set(mapping))==16 and affine_map(mapping)
        assert rank(16|x for x in unseen)==3
        differences=[x^y for x,y in enumerate(mapping)]
        assert all(differences[x]==z for x in unseen)
        assert all(differences[x]!=z for x in X)
        assert all(d!=w or x in P for x,d in enumerate(differences))
        assert set(differences)<=set(range(4))
    return dict(checked)

def main():
    required,profiles=small_profiles()
    assert profiles==[(54,0,(1,1)),(55,0,(0,3)),(55,0,(1,2)),(55,1,(1,1))]
    print(json.dumps(dict(total_budget=81, min_first_size=56,
        local_terminal_lower=required,profiles_with_first_at_most_55=profiles,
        incidence_profiles_excluded=check_incidence_profiles(),
        geometry_four_subsets=test_planes()),indent=2))
if __name__=='__main__':
    main()
