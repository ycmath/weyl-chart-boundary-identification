"""Verify explicit obstructions with no dependence on the C++ graph ordering."""
from collections import Counter
import gzip
import json
from pathlib import Path
from core_search import rank, eval_word

def audit(lines):
    hist=Counter()
    keys=set()
    for line in lines:
        fields=line.split()
        claimed=int(fields[0])
        F=tuple(map(int,fields[1:17]))
        assert F not in keys
        keys.add(F)
        p=sum(x.bit_count() for x in F)
        gs=[tuple(int(y,16) for y in word) for word in fields[17:]]
        if not gs:
            hist['unresolved']+=1;continue
        assert len(gs)==len(set(gs))
        for g in gs:
            assert len(g)==len(set(g))==16
            assert all(g[x]^g[y]^g[0]==g[x^y] for x in range(16) for y in range(16))
        hits={tuple((x,y) for x,y in enumerate(g) if F[x]>>y&1) for g in gs}
        assert len(hits)==1
        sig=hits.pop()
        r=rank(eval_word(x) for x,y in sig)
        freq=Counter((x,y) for g in gs for x,y in enumerate(g) if not F[x]>>y&1)
        if len(gs)==1:lower=11-r
        elif len(gs)==2:
            common=rank(eval_word(x) for x in range(16) if gs[0][x]==gs[1][x])
            lower=22-common-r
        else:
            required=(11-r)*len(gs);lower=0
            for n in sorted(freq.values(),reverse=True):
                if required<=0:break
                required-=n;lower+=1
        assert lower==claimed and lower>81-p
        hist[str(len(gs))]+=1
    return dict(unique_boards=len(keys),witness_counts=dict(sorted(hist.items())))

if __name__=='__main__':
    import sys
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('search_witnesses.txt.gz')
    with (gzip.open(path,'rt') if path.suffix=='.gz' else path.open()) as f:
        print(json.dumps(audit(f),indent=2))
