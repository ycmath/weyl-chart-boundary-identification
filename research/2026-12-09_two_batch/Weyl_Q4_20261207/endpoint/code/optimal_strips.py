"""Check all sixteen labelled, signed 56-query designs on all 172,032 charts."""
from itertools import permutations
import json
from frame_validation import as_map, span

def run():
    graphs=[as_map(3,offset,cols) for cols in permutations(range(1,8),3)
            if len(span(cols))==8 for offset in range(8)]
    phases=[p for p in range(256) if p.bit_count()%2==0]
    records=[]
    for axis in ('input','output'):
        for omit in range(8):
            observations=set()
            for g in graphs:
                missing=omit if axis=='input' else g.index(omit)
                cols=[x for x in range(8) if x!=missing]
                hit=sum(1<<(8*x+g[x]) for x in cols)
                for p in phases:
                    signs=p & ~(1<<missing)
                    inferred=signs | ((signs.bit_count()%2)<<missing)
                    assert inferred==p
                    # Signs are indexed by input. The occupied addresses identify
                    # which measured cell carries each of these seven sign bits.
                    observations.add((hit,signs))
            assert len(observations)==172032
            records.append(dict(omitted_axis=axis,omitted_index=omit,
                                distinct_transcripts=len(observations)))
    return dict(cells_per_batch=56,designs=len(records),total_chart_design_tests=16*172032,
                records=records)
if __name__=='__main__':
    print(json.dumps(run(),indent=2))
