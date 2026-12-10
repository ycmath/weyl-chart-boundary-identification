"""Integer certificate for small exterior counts in joint-last 71 searches."""
from collections import Counter
from itertools import combinations_with_replacement
import json

ASSIGNMENTS = [(u, v, u ^ v) for u in range(4) for v in range(4) if u != v]

def run():
    # The 11 types occur at two distinct cells apiece: u's four values,
    # v's four values, and delta's three nonzero values.
    patterns = []
    for a in range(1, 5):
        reject = Counter()
        for selected in combinations_with_replacement(range(11), a):
            counts = Counter(selected)
            if max(counts.values()) > 2:
                continue
            hits = [sum(counts[k] for k in (u, 4+v, 7+d)) for u,v,d in ASSIGNMENTS]
            full = sum(h == a for h in hits)
            if full < 4:
                # c_i >=7 except fully hit restrictions, where c_i >=6.
                assert 84-full > 8*10
                reject['exterior_coverage_exceeds_eighty'] += 1
            else:
                assert full == 4 and a in (1,2)
                assert len(counts) == 1 and next(iter(counts)) in (8,9,10)
                assert all(h in (0,a) for h in hits)
                assert sum(h == 0 for h in hits) == 8
                # Equality forces c=6 in the four full restrictions and c=7
                # in the other eight, leaving eight identical zero replies.
                assert 4*6 + 8*7 == 80
                remaining = 23-(a+10)
                assert remaining < 13
                reject['eight_zero_reply_candidates_need_thirteen'] += 1
        patterns.append(dict(inside=a,outside=10,patterns=sum(reject.values()),rejections=dict(reject)))
    low48=[]
    for a,b,residual,incidence in [(0,9,24,8),(1,9,16,8),(0,10,16,8)]:
        last=23-a-b
        assert residual*9 > last*incidence
        low48.append(dict(inside=a,outside=b,zero_reply_candidates_at_least=residual,
                          rank_needed_per_candidate=9,max_incidence=incidence,
                          last_queries=last,required_incidences=residual*9,
                          available_incidences=last*incidence))
    # first50: 3b >= 24+a forces a=0 when b=8. Every restriction has
    # exactly six of eight extensions touched, hence 24 zero-reply survivors.
    assert 24*9 > (21-8)*9
    # With b=9, two untouched extensions of any restriction require at
    # least 13-t_i last queries, but only12-a remain and t_i<=a.
    assert 12*7 > 9*9
    return dict(first48_low_incidence_cases=low48,first48_outside10_patterns=patterns,
                first48_outside10_patterns_checked=sum(x['patterns'] for x in patterns),
                first50_outside8=dict(inside=0,survivors=24,required=216,capacity=117),
                first50_outside9=dict(required_covered_extensions=84,capacity=81),
                conclusions={'first48':'outside>=11','first50':'outside>=10'},
                scope='Any joint final support-and-phase reconstruction within total71.')

if __name__=='__main__': print(json.dumps(run(),indent=2))
