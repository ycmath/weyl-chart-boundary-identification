"""Exact first50/first46 empty-response branches and the two one-deletion orbits."""
from collections import Counter
import json
import numpy as np
from opening_bound import maps,support_bound
from h1_plane48 import affine
from verify_fixed56 import feature,rank


def first_mask(holes,removed):
    return tuple((x,y) for x in (0,1,2,4) for y in range(16) if y not in holes and (x,y) not in removed)

def complete(observed):
    vectors=[feature(x) for x in observed];initial=rank(vectors)
    assert initial==len(vectors)
    result=[]
    for x in range(16):
        if rank(vectors+[feature(x)])>len(vectors):vectors.append(feature(x));result.append(x)
    assert len(vectors)==11
    return result

def inspect_branch(G,first,wanted):
    rows=np.zeros(16,dtype=np.uint16)
    for x,y in first:rows[x]|=1<<y
    hit=((rows[None,:]>>G)&1).astype(bool)
    h=hit.sum(1);minimum=int(h.min())
    ids=np.ones(len(G),dtype=bool)
    for x in range(16):
        if x in wanted:ids&=hit[:,x]&(G[:,x]==wanted[x])
        else:ids&=~hit[:,x]
    C=G[ids];assert len(C) and len(wanted)==minimum
    bound=Counter();excess=Counter()
    for g in C:
        obj=support_bound(first,list(map(int,g)))
        bound[obj['unavoidable_total']]+=1;excess[obj['excess_over_fully_adaptive']]+=1
    return C,dict(first=len(first),minimum_hits=minimum,chosen_first_hits=sorted(wanted.items()),
                  compatible_supports=len(C),opening_bound_histogram=dict(sorted(bound.items())),
                  excess_histogram=dict(sorted(excess.items())))

def empty50(C,first):
    second=tuple([(x,y) for x in (1,2) for y in (0,1)]+[(8,y) for y in range(8,15)])
    assert len(second)==11 and not set(second)&set(first)
    costs=Counter();example=None
    for g in C:
        hits={(x,y) for x,y in second if g[x]==y}
        def value(x,allowed):
            hit=[y for xx,y in hits if xx==x]
            if hit:return hit[0]
            remain=[y for y in allowed if (x,y) not in second];assert len(remain)==1
            return remain[0]
        y1=value(1,range(3));y2=value(2,range(3))
        assert y1!=y2
        y4=({0,1,2}-{y1,y2}).pop();y8=value(8,range(8,16))
        params=(4,y1,y2,y4,y8)
        assert [affine(params,x) for x in range(16)]==list(g)
        seen=sorted({x for x,y in hits});third=complete(seen)
        total=50+len(second)+len(third);assert total<=71;costs[total]+=1
        if total==71 and example is None:example=dict(basis_images=params,second_cells=second,
                                                     second_hits=sorted(hits),third_inputs=third)
    return dict(second=11,supports=len(C),total_histogram=dict(sorted(costs.items())),example=example)

def empty46(C,first):
    second=tuple([(2,y) for y in (0,1,2)]+[(x,y) for x in (3,5) for y in (5,6)]+[(0,4)]+[(8,y) for y in range(8,15)])
    assert len(second)==15 and not set(second)&set(first)
    costs=Counter();example=None
    for g in C:
        hits={(x,y) for x,y in second if g[x]==y}
        def value(x,allowed):
            hit=[y for xx,y in hits if xx==x]
            if hit:return hit[0]
            remain=[y for y in allowed if (x,y) not in second];assert len(remain)==1
            return remain[0]
        z=value(2,range(4));image3=value(3,(5,6,7));image5=value(5,(5,6,7))
        assert image3!=image5
        p=z^image3^4;w=p^image5^4
        if (0,4) in hits:y0,y1=4,p
        else:y0,y1=p,4
        t=value(8,range(8,16));params=(y0,y1,z,w,t)
        assert [affine(params,x) for x in range(16)]==list(g)
        seen=sorted({x for x,y in hits});third=complete(seen)
        total=46+len(second)+len(third);assert total<=71;costs[total]+=1
        if total==71 and example is None:example=dict(basis_images=params,second_cells=second,
                                                     second_hits=sorted(hits),third_inputs=third)
    return dict(second=15,supports=len(C),total_histogram=dict(sorted(costs.items())),example=example)

def run():
    G=np.array(maps(4),dtype=np.uint8)
    specs=[('delete_plane_point',first_mask((0,1,2),{(0,3)}),{4:4}),
           ('delete_outside_plane',first_mask((0,1,2),{(0,4)}),{}),
           ('first50',first_mask((0,1,2),{(0,3),(0,4)}),{}),
           ('first46',first_mask((0,1,2,3),{(0,4),(1,4)}),{})]
    data={}
    for label,first,wanted in specs:
        C,receipt=inspect_branch(G,first,wanted)
        if label.startswith('delete_'):assert receipt['opening_bound_histogram']=={72:len(C)}
        if label=='first50':
            assert len(C)==48 and receipt['excess_histogram']=={0:48}
            receipt['empty_branch_protocol']=empty50(C,first)
        if label=='first46':
            assert len(C)==384 and receipt['excess_histogram']=={0:384}
            receipt['empty_branch_protocol']=empty46(C,first)
        data[label]=receipt
    # The output stabilizer of the three omissions fixes their fourth plane point
    # and is transitive on every point outside that plane.
    stab=G[np.isin(G[:,:3],(0,1,2)).all(axis=1)]
    assert len(stab)==576 and set(stab[:,3])=={3} and set(stab[:,4])==set(range(4,16))
    data['single_deletion_symmetry']=dict(output_stabilizer=len(stab),deleted_output_orbit_sizes=[1,12],
                                       input_frame_permutations=24,one_cell_orbits=2)
    return data
if __name__=='__main__':print(json.dumps(run(),indent=2))
