"""Reduce projected exceptional blockers under linear relabelling preserving a third hole."""
from pathlib import Path
from itertools import product
from collections import Counter
import sys,json

def gl3():
 for a,b,c in product(range(8), repeat=3):
  g=[(a if x&1 else 0)^(b if x&2 else 0)^(c if x&4 else 0) for x in range(8)]
  if len(set(g))==8:yield g

def run(raw_path,rep_path):
 gl=list(gl3())
 Q={int(line) for line in raw_path.read_text().splitlines()}
 hist=Counter(q.bit_count() for q in Q)
 assert hist[7]==1 and hist[8]==7 and hist[12]==196 and hist[13]==5586
 Q={q for q in Q if q.bit_count()>=12}
 ds=[[1<<(8*(f[j//8+1]-1)+g[j%8]) for j in range(56)] for f in gl for g in gl if g[1]==1]
 reps=[]
 # Every unmarked orbit member is removed in the first encounter.
 for m in sorted(Q):
  if m not in Q:continue
  pat=[x for x in range(56) if m>>x&1]
  orbit={sum(row[x] for x in pat) for row in ds}
  assert orbit<=Q
  reps.append((m,len(orbit)));Q.difference_update(orbit)
 assert not Q
 rep_path.write_text(''.join(f'{m} {w}\n' for m,w in reps))
 return dict(raw_counts=dict(sorted(hist.items())),exceptional_orbits_by_weight=dict(sorted(Counter(m.bit_count() for m,w in reps).items())))
if __name__=='__main__':print(json.dumps(run(Path(sys.argv[1]),Path(sys.argv[2]))))
