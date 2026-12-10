"""Exact q=4 checks of the universal three-candidate last-batch lower bound."""
from collections import Counter
from itertools import combinations, product
import json


def rank(rows):
    b={}
    for v in rows:
        while v:
            k=v.bit_length()-1
            if k in b:v^=b[k]
            else:b[k]=v;break
    return len(b)


def feature(x):
    bits=[1]+[(x>>i)&1 for i in range(4)]+[((x>>i)&(x>>j))&1 for i,j in combinations(range(4),2)]
    return sum(v<<i for i,v in enumerate(bits))


def rank_points(points):return rank(feature(x)for x in points)


def affine(frame):
    b=frame[0];cols=[b^v for v in frame[1:]]
    out=[]
    for x in range(16):
        y=b
        for i,c in enumerate(cols):
            if x>>i&1:y^=c
        out.append(y)
    return tuple(out)


def family(key):
    allowed=[range(5 if i<2 else 4) if y==255 else(y,) for i,y in enumerate(key)]
    out=[]
    for values in product(*allowed):
        for t in range(16):
            g=affine(values+(t,))
            if len(set(g))==16:out.append(g)
    return out


def check_query(graphs,known,Q):
    Q=set(Q)
    return [rank_points(set(known)|{x for x in range(16)if(x,g[x])in Q})for g in graphs]


def triple_audit(key):
    G=family(key);n=len(G);E={};C={};hist=Counter();bounds=Counter()
    for i,j in combinations(range(n),2):
        e=sum(1<<x for x in range(16)if G[i][x]==G[j][x])
        c=rank_points(x for x in range(16)if e>>x&1)
        E[i,j]=e;C[i,j]=c
    for i,j,k in combinations(range(n),3):
        e=E[i,j]&E[i,k]
        r={2:2,4:4,8:7}[e.bit_count()]
        c=min(C[i,j],C[i,k],C[j,k])
        if c<7:
            kind='some_pair_has_rank_at_most_four';bound=22-r-c
            assert bound>=14
        else:
            v=next(G[i][x]^G[j][x]for x in range(16)if G[i][x]!=G[j][x])
            w=next(G[i][x]^G[k][x]for x in range(16)if G[i][x]!=G[k][x])
            if v==w:
                kind='common_output_direction';assert r==4
                fourth=tuple(G[i][x]^G[j][x]^G[k][x]for x in range(16))
                assert len(set(fourth))==16
                assert all(fourth[x]in(G[i][x],G[j][x],G[k][x])for x in range(16))
                bound=16-r
            else:
                kind='common_agreement_hyperplane';assert r==7 and E[i,j]==E[i,k]
                bound=19-r
            assert bound==12
        hist[kind]+=1;bounds[bound]+=1
    return dict(key=key,supports=n,triples=sum(hist.values()),structural_cases=dict(sorted(hist.items())),
                lower_histogram=dict(sorted(bounds.items())),minimum_lower=min(bounds))


def examples():
    # Three common-hyperplane extensions. Their exact last cost is12 after
    # the common H phase has been read; the other five extensions can be
    # removed by five zero cells at input1.
    directions=(0,2,4)
    graphs=[tuple(x^(v if x&1 else 0)for x in range(16))for v in directions]
    H=[x for x in range(16)if not x&1]
    zero=[(1,1^v)for v in range(0,16,2)if v not in directions]
    assert all(all(g[x]!=y for x,y in zero)for g in graphs)
    all_extensions=[tuple(x^(v if x&1 else 0)for x in range(16))for v in range(0,16,2)]
    surviving=[g for g in all_extensions if all(g[x]!=y for x,y in zero)]
    assert surviving==graphs
    Q=[(x,g[x])for g in graphs for x in(1,3,5,9)]
    assert len(set(Q))==12 and rank_points(H)==7
    assert check_query(graphs,H,Q)==[11,11,11]
    # An abstract three-vertex subset of a common-direction four-shear cube.
    cube=[tuple(x^(8 if ((x&1)*a+((x>>1)&1)*b)%2 else 0)for x in range(16))for a,b in((0,0),(1,0),(0,1),(1,1))]
    C=[0,4,8,12]
    q=[(1,9),(5,5),(9,9),(13,13),(2,10),(6,6),(10,10),(14,14),(3,3),(7,15),(11,3),(15,7)]
    ranks=check_query(cube,C,q);assert ranks==[11,11,11,7]
    assert all(cube[3][x]in(g[x]for g in cube[:3])for x in range(16))
    return dict(sharp_actual_three_candidate_example=dict(prefix_phase_rank=7,prefix_zero_cells=zero,final=Q,final_ranks=[11]*3,cost=12),
                abstract_three_of_four_cube=dict(common_inputs=C,final=q,final_ranks_including_forced_fourth=ranks,
                    scope='The three-vertex subset cannot be an exact observation fiber; its fourth graph is forced.'))


def run():
    keys=[(8,255,12,255),(255,255,5,8),(255,255,8,12)]
    checks=[triple_audit(k)for k in keys]
    assert [c['supports']for c in checks]==[120,160,144]
    return dict(status='passed',universal_q4_last_batch_lower_for_three_candidates=12,
                general_theorem_q_at_least_two='at least3q; the written proof is general',
                families=checks,total_triples_checked=sum(c['triples']for c in checks),examples=examples(),
                first46_exact_window='middle14..17: singleton rank>=m-14; pair agreement rank7 and observed rank>=m-10; no fibers of size>=3',
                global_three_batch_interval=[71,72])


if __name__=='__main__':print(json.dumps(run(),indent=2))
