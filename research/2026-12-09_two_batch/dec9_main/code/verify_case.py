"""Integer replay for one budget and one first-round size, in its own interpreter."""
import argparse
from collections import Counter
import ctypes
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

import numpy as np

from model import ROOT,pl
from square import verify

# top 5 sum, threshold for S, minimum number of occupied axis labels
CASES={
 80:{60:(59,986,6),61:(60,1026,6),65:(64,1080,6),68:(66,1154,7),
     69:(67,1258,7),72:(62,1306,7)},
 81:{60:(59,932,6),61:(60,999,6),62:(61,1018,6),63:(62,1016,6),65:(64,1043,6),66:(65,1036,6),68:(66,1134,7),
     69:(67,1120,7),70:(68,1186,7),72:(64,1256,7),73:(59,1219,7)}}

def integer_transport(row,col,theta,H):
    nr,nc=Counter(row),Counter(col)
    # Integer successive shortest augmentations. The initial residual graph
    # is a DAG; choosing a shortest augmentation preserves min-cost optimality.
    source,sink=34,35
    graph=[[] for _ in range(36)]
    def arc(i,j,cap,cost):
        graph[i].append([j,len(graph[j]),cap,cost])
        graph[j].append([i,len(graph[i])-1,0,-cost])
    supply={a:a*n for a,n in nr.items()};demand={c:c*m for c,m in nc.items()}
    base=0
    for a,n in nr.items():
        for c,m in nc.items():
            cap=n*m;cost=int(H[a,c])
            if a+c>theta:
                base+=cap*cost;supply[a]-=cap;demand[c]-=cap
            else:arc(a,17+c,cap,cost)
    if min(*supply.values(),*demand.values())<0:return None
    for a,n in supply.items():arc(source,a,n,0)
    for c,n in demand.items():arc(17+c,sink,n,0)
    left=sum(supply.values())
    while left:
        dist=[None]*36;prev=[None]*36;dist[source]=0
        for _ in range(35):
            changed=False
            for u,edges in enumerate(graph):
                if dist[u] is None:continue
                for i,(v,rev,cap,w) in enumerate(edges):
                    if cap and (dist[v] is None or dist[u]+w<dist[v]):
                        changed=True;dist[v]=dist[u]+w;prev[v]=(u,i)
            if not changed:break
        if dist[sink] is None:return None
        add=left;v=sink
        while v!=source:
            u,i=prev[v];add=min(add,graph[u][i][2]);v=u
        v=sink
        while v!=source:
            u,i=prev[v];e=graph[u][i];graph[v][e[1]][2]+=add;e[2]-=add;v=u
        base+=add*dist[sink];left-=add
    return base

def read_tree(path):
    return json.loads(path.read_text())

def run(p,B):
    top,threshold,nz=CASES[B][p]
    if B==81 and p in (61,62):
        import sys
        sys.path.insert(0,str(ROOT.parent/'dec9_search'))
        from strong_init import setup
        import square
        setup(p,B)
        square.init=lambda *args:None  # Stronger flat bounds already installed.
    data=verify(p,B,B==81,False,threshold)
    theta=data['max_degree_sum'];theta0=data['max_missing_sum']
    code=ROOT/'code'; path=ROOT/'certificates'/f'tree_{p}_{B}.json'
    occ=path.is_file() and '"occ":true' in path.read_text()
    def ptr(a):return ctypes.c_void_p(a.ctypes.data)
    with tempfile.TemporaryDirectory() as dir_:
        dest=Path(dir_)
        def build(stem,shared=False):
            exe=dest/(stem+('.so' if shared else ''))
            subprocess.run(['c++','-O3','-std=c++17',*(['-shared','-fPIC'] if shared else []),
                            str(code/(stem+'.cpp')),'-o',str(exe)],check=True)
            return exe
        f=dest/'profiles'
        degrees=subprocess.check_output([str(build('degree_profiles')),*map(str,[p,theta,theta0,top,threshold,nz]),str(f)],text=True).split()
        data.update(top_five=top,min_active=nz,square_envelope=int(degrees[7]),profile_count=int(degrees[-1]))
        assert f.stat().st_size==34*data['profile_count']
        if occ or (p,B)==(66,81):
            b=B-p;ell=8-b//4
            while True:
                improved=max(ell,8-(b-7+(p-3*ell)//8)//4)
                if improved==ell:break
                ell=improved
            strip=next(n for n in range(2*ell,50) if 16*n<=n*n+15*(n-2*ell)**2)
            if b==8 and p<=73:strip=max(strip,15)
            L=[pl.PROOFS[f'{b},1,{j}']['lower'] for j in range(3)]
            cut=dest/'filtered'
            with f.open('rb') as inp,cut.open('wb') as out:
                subprocess.run([str(build('rectangle')),*map(str,[p,theta0,*L,strip])],stdin=inp,stdout=out,stderr=subprocess.PIPE,check=True)
            f=cut
            data.update(block_min=ell,strip_min=strip,rectangle_exteriors=L)
        n=f.stat().st_size//34
        data.update(replayed_profiles=n,profile_sha256=hashlib.sha256(f.read_bytes()).hexdigest())
        if not n:
            assert not path.is_file()
            return data
        records=np.memmap(f,dtype=np.uint8,mode='r').reshape(-1,34)
        library=ctypes.CDLL(str(build('occupancy' if occ else 'score',True)))
        A,h,_,keys=pl.make(p,B)
        tags=sorted({k[2:] for k in keys if k[0]=='e'})
        where={t:i for i,t in enumerate(tags)}
        ka=len(tags);na=len(h)
        leaves=[]; flowcount=0;geometry=Counter();geom_records=[]
        def visit(t,ids):
            nonlocal flowcount
            if not len(ids):return 0
            if t.get('open'):
                assert (p,B)==(66,81)
                for i in ids:
                    r=tuple(int(v)-97 for v in records[i,:16]);c=tuple(int(v)-97 for v in records[i,17:33])
                    if sum(r[:4])>=54:
                        kind='hyperplane_complement_at_most_12'
                    elif r[:5]==(13,13,13,13,11) and sum(r[5:])==3:
                        kind='five_holes_three_exterior'
                    elif r[:5]==(13,)*5 and sum(r[5:])==1 and sum(c[-3:])<=1:
                        kind='three_permuted_outputs'
                    else:raise AssertionError((r,c))
                    geometry[kind]+=1;geom_records.append(records[i].tobytes().decode('ascii').strip())
                return len(ids)
            if 'field' in t:
                i=t['field'];assert i in (*range(16),*range(17,33))
                take=records[ids,i]<=97+t['at']
                return visit(t['left'],ids[take])+visit(t['right'],ids[~take])
            assert len(ids) and 'weights' in t and bool(t.get('occ'))==occ
            w=[0]*(na+(4 if occ else 2)*ka+2)
            for i,value in t['weights']:
                assert 0<=i<len(w) and type(value) is int and value>0 and not w[i]
                w[i]=value
            col=[0]*len(keys);rhs=0
            for i in range(na):
                if w[i]:
                    rhs+=w[i]*int(h[i])
                    for z in range(A.indptr[i],A.indptr[i+1]):
                        col[A.indices[z]]+=w[i]*int(A.data[z])
            F=np.zeros((17,17),dtype=np.int64);H=F.copy()
            for j,(a,c) in enumerate(tags):
                F[a,c]=F[c,a]=w[na+ka+j]-w[na+j]
                if occ:H[a,c]=H[c,a]=w[na+3*ka+j]-w[na+2*ka+j]
            for i,k in enumerate(keys):
                if k[0]=='e':
                    _,delta,a,c=k;col[i]-=int(F[a,c])+delta*int(H[a,c])
            base=sum(mass*min(col[i] for i,k in enumerate(keys) if k[0]==tag)
                        for tag,mass in [('u',1),('e',256),('w',256)])-rhs
            # Scoring loops accumulate at most 256 terms per matrix, plus
            # 16 infeasible per-axis sentinels. Invalid profiles cannot realize a board.
            assert max(max(abs(int(z)) for z in v.flat) for v in (F,H))<2**44
            assert abs(base)<2**59
            prices=np.empty(len(ids),dtype=np.int64)
            args=[ptr(records),ptr(ids),ctypes.c_int(len(ids)),ptr(F)]
            if occ:library.occscore(*args,ptr(H),ctypes.c_int(theta0),ptr(prices))
            else:library.score(*args,ptr(prices))
            bad=np.flatnonzero(prices+base<=0)
            if len(bad):
                assert occ
                for idx in bad:
                    record=records[ids[idx]]
                    row=[int(x)-97 for x in record[:16]];coldegree=[int(x)-97 for x in record[17:33]]
                    cost=integer_transport(row,coldegree,theta0,H);flowcount+=1
                    if cost is None:prices[idx]=1-base
                    else:prices[idx]=sum(int(F[a,c]) for a in row for c in coldegree)+cost
            gap=base+int(prices.min())
            assert gap>0,(p,B,gap)
            if 'gap' in t:assert gap>=t['gap'] if (p,B)==(66,81) else gap==t['gap']
            leaves.append(gap)
            return len(ids)
        assert visit(read_tree(path),np.arange(n,dtype=np.int32))==n
        data.update(branch_leaves=len(leaves),min_integer_margin=min(leaves),integer_transport_checks=flowcount)
        if geometry:
            data.update(geometric_end_cases=dict(geometry),geometric_profiles=sorted(geom_records))
        return data
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('p',type=int);ap.add_argument('budget',type=int)
    a=ap.parse_args();print(json.dumps(run(a.p,a.budget),sort_keys=True))
