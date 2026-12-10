"""Independent finite audit of the proposed fixed-first46 unconditional closure."""
from collections import Counter,defaultdict
from itertools import product
from math import comb
import json


def affine(frame):
 b=frame[0];cols=[b^y for y in frame[1:]];out=[]
 for x in range(16):
  y=b
  for i,c in enumerate(cols):
   if x>>i&1:y^=c
  out.append(y)
 return tuple(out)


def mass(m,N=384):
 remaining=N;answer=0;profile=[]
 for t in range(m+1):
  cap=0 if t<m-15 else 1 if t<m-11 else 2 if t<m-8 else N
  count=min(remaining,comb(m,t)*cap)
  answer+=count*t;remaining-=count
  if count:profile.append([t,count])
  if not remaining:return answer,profile
 return None,profile


def run():
 first={(x,y)for x in(0,1,2,4)for y in range(4,16)}-{(0,4),(1,4)}
 families=[]
 for u,v,w in product(range(5),range(5),range(4)):
  g=[affine((u,v,8,w,t))for t in range(16)];g=[h for h in g if len(set(h))==16]
  if g:families.append(g)
 assert len(families)==48 and all(len(f)==8 for f in families)
 graphs=[g for f in families for g in f];assert len(set(graphs))==384
 assert all({(x,y)for x,y in first if g[x]==y}=={(2,8)}for g in graphs)
 inside=[(x,y)for x in range(8)for y in range(16)if(x,y)not in first and any(g[x]==y for g in graphs)]
 outside=[(x,y)for x in range(8,16)for y in range(16)if any(g[x]==y for g in graphs)]
 assert len(inside)==42
 assert max(sum(g[x]==y for g in graphs)for x,y in inside)==96
 assert max(sum(g[x]==y for g in graphs)for x,y in outside)==40
 profiles={};remaining=[]
 for m in range(10,19):
  value,p=mass(m);profiles[m]={'minimum_hits':value,'weights':p}
 for a in range(43):
  for b in range(129):
   if b<8 or 36*a+43*b>720 or 28*b<156+9*a:continue
   m=a+b
   assert 8<=m<=18
   if m<10:continue # exact separate zero-response bounds
   value,p=mass(m)
   if value<=96*a+40*b:remaining.append((a,b))
 expected=[(6,11),(7,9),(7,10),(8,9),(8,10),(9,9)]
 assert remaining==expected
 byH=defaultdict(list)
 for i,f in enumerate(families):byH[tuple(sorted(f[0][:8]))].append(i)
 small=[]
 for v in(1,2,3):
  H=tuple(sorted({a^b^c for a in(0,4)for b in(0,8)for c in(0,v)}))
  ids=byH[H];assert len(ids)==4
  degrees=[sum(families[i][0][x]==y for i in ids)for x,y in inside]
  assert Counter(degrees)=={0:25,1:8,2:8,4:1}
  assert sum(sorted(degrees,reverse=True)[:7])==16
  assert sum(sorted(degrees,reverse=True)[:8])==18
  small.append(dict(output_hyperplane=H,restrictions=ids,degree_histogram=dict(sorted(Counter(degrees).items()))))
 assert set().union(*(set(row['output_hyperplane'])for row in small))==set(range(16))
 assert max(sum(y not in row['output_hyperplane']for row in small)for y in range(16))==2
 rejected=[]
 for a,b in remaining:
  m=a+b;R=25-m
  if(a,b)==(6,11):
   minimum,p=mass(m)
   assert minimum==96*a+40*b==1016
   assert p==[[2,136],[3,248]]
   assert b>8 # two exterior queries share one input; their joint 2-hit word is impossible.
   rejected.append(dict(inside=a,outside=b,reason='Hamming equality requires all136 weight-two words, but two exterior cells share an input.'))
  else:
   assert b<=10 and 21>2*b
   if m<18:
    assert a<=8 and R<=9
    assert 15-(1+4)>R # selected restriction t_i<=4 cannot leave two zero extensions
   else:
    assert R==7 and 8>R # every support must already be unique
   rejected.append(dict(inside=a,outside=b,reason='Three covering output hyperplanes need21 extension hits; capacity is2b.',required=21,capacity=2*b))
 # The m=8,9 zero-response cases used before the Hamming table.
 assert 12*64>40*17 # m8: at least N/8 internal final queries, totalphase capacity<=680-2N
 assert 384-9*40>=3 # m9,a0: all zero gives >=24 candidates, rank1, final16<17
 assert 384-8*40-12*2>=3 # m9,a1: all zero gives >=40 candidates
 return dict(status='passed',supports=384,first_cells=46,first_positive=[2,8],
             signature_mass=profiles,remaining_pairs=remaining,
             small_output_hyperplanes=small,rejections=rejected,
             conclusion='The proposed first46 total71 closure is supported by every exact finite check.',
             needed_written_lemmas=['last batch for an observation-closed family of at least3 supports costs at least18-r','initial exterior count b>=8','phase dimension and extension-group inequalities'],
             global_three_batch_interval=[71,72])

if __name__=='__main__':print(json.dumps(run(),indent=2))
