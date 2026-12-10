"""Why the opening defect bound needs a hit-minimal first transcript."""
from collections import Counter
from itertools import permutations
import json
from opening_bound import support_bound
from h1_plane48 import affine
from verify_fixed56 import feature,rank


def run():
    first=tuple((x,y) for x in (0,1,2,4) for y in range(4,16))
    second=tuple([(2,y) for y in (0,1,2)]+[(6,y) for y in (5,6)])
    example=(4,8,3,0,14)
    expected_first={(0,4),(1,8)}
    hist=Counter();rank_obstruction=Counter();example_trace=None
    for z,w in permutations(range(4),2):
        imageH={affine((4,8,z,w,0),x) for x in range(8)}
        allowed=sorted(set(range(16))-imageH)
        for t in allowed:
            params=(4,8,z,w,t);g=[affine(params,x) for x in range(16)]
            assert len(set(g))==16
            assert {(x,y) for x,y in first if g[x]==y}==expected_first
            hit2=[(x,y) for x,y in second if g[x]==y]
            found_z=next((y for x,y in hit2 if x==2),3)
            found_e=next((y^4 for x,y in hit2 if x==6),3)
            assert found_z==z and found_z^found_e==w
            third=tuple((8,y) for y in allowed[:-1])
            hit3=[(x,y) for x,y in third if g[x]==y]
            found_t=hit3[0][1] if hit3 else allowed[-1]
            assert found_t==t
            observed={x for x,y in (*first,*second,*third) if g[x]==y}
            basis=[feature(x) for x in observed];r=rank(basis)
            assert r==len(basis)>=2
            fourth=[]
            for x in range(16):
                if rank(basis+[feature(x)])>len(basis):basis.append(feature(x));fourth.append(x)
            assert rank(basis)==11 and len(fourth)==11-r
            total=48+5+7+len(fourth)
            hist[total]+=1
            claimed=support_bound(first,g)['unavoidable_total']
            rank_obstruction[claimed]+=1
            assert claimed==73 and total<=69
            if params==example:
                assert not hit2 and not hit3 and total==69
                example_trace=dict(basis_images=params,second_cells=second,third_cells=third,
                                   fourth_inputs=fourth,actual_total=total,
                                   invalid_bound_without_minimality=claimed)
    smaller=[affine((4,0,1,2,8),x) for x in range(16)]
    assert len(set(smaller))==16
    smaller_hits={(x,y) for x,y in first if smaller[x]==y}
    assert smaller_hits=={(0,4)} and smaller_hits<expected_first
    return dict(first=48,conditional_supports=sum(hist.values()),conditional_four_batch_max=max(hist),
                conditional_total_histogram=dict(sorted(hist.items())),misapplied_bound_histogram=dict(rank_obstruction),
                smaller_first_hit_witness_basis=[4,0,1,2,8],example=example_trace)
if __name__=='__main__':print(json.dumps(run(),indent=2))
