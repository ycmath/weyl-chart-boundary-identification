"""Exact replay of partial first46 policies; standard library, no optimizer.

Only the 85 certified orbit policies are claimed. Five first-response orbits
remain unresolved. All 322560 affine maps are classified; the policies are
then replayed on every one of the 284160 covered supports.
"""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json

I=(0,1,2,4)
FRAME=I+(8,)
FIRST={(x,y)for x in I for y in range(4,16)}-{(0,4),(1,4)}
PERMS=[(a,b,c,d)for a,b in((0,1),(1,0))for c,d in((2,3),(3,2))]

def affine(values):
 o=values[0];directions=[v^o for v in values[1:]]
 return tuple(o^sum_xor(directions[j] for j in range(4)if x>>j&1)for x in range(16))

def sum_xor(values):
 z=0
 for x in values:z^=x
 return z

def all_maps():
 G=[(i,)for i in range(16)]
 for _ in range(4):G=[g+tuple(x^g[0]^y for x in g)for g in G for y in range(16)if y not in g]
 assert len(G)==322560 and len(set(G))==len(G)
 return G

def signature(g):return tuple(g[x]if g[x]>=(5 if x in(0,1)else 4)else 255 for x in I)

def feature(x):
 bits=[1]+[x>>j&1 for j in range(4)]+[(x>>i&1)&(x>>j&1)for i,j in combinations(range(4),2)]
 return sum(v<<j for j,v in enumerate(bits))

FEATURES=tuple(feature(x)for x in range(16))

def insert(b,z):
 while z:
  k=z.bit_length()-1
  if b[k]:z^=b[k]
  else:b[k]=z;return True
 return False

@lru_cache(None)
def complete(mask):
 b=[0]*11
 for x in range(16):
  if mask>>x&1:insert(b,FEATURES[x])
 q=[]
 for x in range(16):
  if insert(b,FEATURES[x]):q.append(x)
 assert sum(bool(x)for x in b)==11
 return tuple(q)

def interpolate(values):
 b=[None]*11
 for x,v in values.items():
  z=FEATURES[x];a=int(v<0)
  while z:
   k=z.bit_length()-1
   if b[k]is None:b[k]=(z,a);break
   z^=b[k][0];a^=b[k][1]
  if not z:assert a==0
 assert all(z is not None for z in b)
 result=[]
 for z in FEATURES:
  a=0
  while z:k=z.bit_length()-1;z^=b[k][0];a^=b[k][1]
  result.append(-1 if a else 1)
 return tuple(result)

def run():
 rows=json.loads(Path(__file__).with_name('first46_policies.json').read_text())
 G=all_maps();stabilizer=[g for g in G if set(g[:4])==set(range(4))and g[4]==4]
 assert len(stabilizer)==192
 actual=Counter(signature(g)for g in G);assign={};canonical={}
 inverse_inputs=[]
 for perm in PERMS:
  h=affine(tuple(I[j]for j in perm)+(8,));assert sorted(h)==list(range(16))
  inverse_inputs.append(tuple(h.index(i)for i in range(16)))
 for row in rows:
  key=tuple(row['key']);orbit={}
  for s in stabilizer:
   for perm,inv in zip(PERMS,inverse_inputs):
    target=tuple(s[key[j]]if key[j]!=255 else 255 for j in perm)
    if target not in orbit:
     Q=tuple((inv[x],s[y])for x,y in row['second'])if'second'in row else None
     orbit[target]=Q
  assert len(orbit)==row['signatures']
  assert all(actual[k]==row['N']for k in orbit)
  assert sum(actual[k]for k in orbit)==row['supports']
  assert not set(orbit)&set(assign)
  assign.update(orbit)
  for k in orbit:canonical[k]=key
 assert set(assign)==set(actual)
 # Each actual first signature must lead to distinct middle support signatures.
 seen=defaultdict(set);costs=Counter();case_counts=Counter();fixtures={};unresolved=Counter()
 for g in G:
  key=signature(g);Q=assign[key]
  if Q is None:unresolved[canonical[key]]+=1;continue
  assert len(Q)==len(set(Q))and not set(Q)&FIRST
  sig=sum((g[x]==y)<<j for j,(x,y)in enumerate(Q))
  assert sig not in seen[key];seen[key].add(sig)
  first_inputs={x for x,y in zip(I,key)if y!=255}
  mask=sum(1<<x for x in first_inputs|{x for x,y in Q if g[x]==y})
  third=complete(mask)
  total=46+len(Q)+len(third);assert total<=71
  costs[total]+=1;case_counts[sum(y!=255 for y in key)]+=1
  fixtures.setdefault((canonical[key],total),(g,Q,mask,third))
 # For each canonical response orbit and cost kind, sign interpolation works
 # for all 2048 coefficient words. This is independent of middle lookup.
 signed=0
 for g,Q,mask,third in fixtures.values():
  inputs=[x for x in range(16)if mask>>x&1]+list(third)
  for anf in range(2048):
   phase=tuple(-1 if (f&anf).bit_count()%2 else 1 for f in FEATURES)
   values={x:phase[x]for x in inputs}
   assert interpolate(values)==phase
   signed+=1
 return dict(first=46,total_supports=len(G),first_signatures=len(actual),output_stabilizer=len(stabilizer),input_permutations=len(PERMS),orbits=len(rows),certified_orbits=sum('second'in r for r in rows),certified_supports=sum(costs.values()),cost_histogram=dict(sorted(costs.items())),covered_first_hit_histogram=dict(sorted(case_counts.items())),unresolved_orbits=[dict(key=k,supports=v)for k,v in sorted(unresolved.items())],phase_fixtures=len(fixtures),quadratic_phases_per_fixture=2048,phase_interpolations=signed,scope='Partial protocol only: five listed first-response orbits remain unresolved.')
if __name__=='__main__':print(json.dumps(run(),indent=2))
