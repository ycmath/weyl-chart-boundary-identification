#!/usr/bin/env python3
"""Independent audit of the 31-query exclusion. Generates the hypotheses afresh.

The Python per-profile verifier uses exact bitsets of unresolved clauses, also
allowing short subfamilies of clauses. No C++ extension or SAT package needed.
"""
from itertools import combinations, permutations, product
from functools import cache
import argparse, json

def pack(addresses):
    return sum(1 << i for i in addresses)

def subsets(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b

# Enumerate affine maps directly by testing all permutations of eight labels
# on a basis and its four remaining inputs.
PERMS = [p for p in permutations(range(8)) if all(p[x^y]==(p[x]^p[y]^p[0])
          for x in range(8) for y in (1,2,4))]
GRAPHS = [pack(8*x+y for x,y in enumerate(p)) for p in PERMS]
RING = [pack(8*x+(x^v) for x in range(8)) for v in range(8)]
DIAG = RING[0]

@cache
def families():
    # All subsets of two to four maps extending one restriction to a plane.
    found=set()
    # Four distinct F2^3 points form an affine plane iff their xor is zero.
    for x0,x1,x2,x3 in combinations(range(8),4):
        if x0^x1^x2^x3:continue
        mask=pack(8*x+y for x in (x0,x1,x2,x3) for y in range(8))
        groups={}
        for g in GRAPHS:
            groups.setdefault(g&mask,[]).append(g)
        for rows in groups.values():
            assert len(rows)==4
            for j in (2,3,4):
                for sel in combinations(rows,j):
                    u=0;c=sel[0]
                    for g in sel:u|=g;c&=g
                    found.add((u^c,c,u.bit_count()-j))
    for a,b in combinations(GRAPHS,2):
        u=a|b
        if (a&b).bit_count()<4 and sum(bool(v&u) for v in RING[1:])<=4:
            found.add((a^b,a&b,u.bit_count()-2))
    return tuple(found)

def require_at_least(clauses, any_hit, a, count):
    if count<=0:return
    if count>a.bit_count():
        clauses.add(any_hit);return
    for comb in combinations(subsets(a),a.bit_count()-count+1):
        clauses.add(any_hit|sum(comb))

def build_clauses(f,h,H):
    out=set()
    for changes, common, need in families():
        if changes&H:continue
        require_at_least(out,changes&~DIAG,common&~DIAG,
                         need-(31-f)-(common&H).bit_count())
    for g in GRAPHS:
        require_at_least(out,0,g&~DIAG,h-(g&H).bit_count())
        if g&H==H and f-h+7+7-(g&DIAG).bit_count()>31:
            out.add(g&~DIAG)
    return out

def representatives(h):
    # If identity is a least-hit map, H is its diagonal occupied subset.
    # All triples are affinely independent; relabel simultaneously to H.
    z=set(range(h));H=pack(9*x for x in z)
    group={tuple(p[i]^p[0] for i in range(1,8)) for p in PERMS
           if {p[x] for x in z}==z}
    admissible=[]
    for v in range(1,8):
        lines=tuple({x,x^v} for x in range(8) if x<x^v)
        ds={}
        for addr in range(256):
            X={i for i in range(8) if addr>>i&1}
            e=len(X);m=sum(bool(line & X) for line in lines)
            extra=(max(0,2*(4-m)-1) if m<=2 else 0)
            loss=e+extra-3
            if loss>3:continue
            if any(len(X&(i|j))<len(z&(i|j)) for i,j in combinations(lines,2)):continue
            ds.setdefault((e,m,loss),[]).append(pack(8*x+(x^v) for x in X))
        admissible.append(ds)
    collected={}
    def extend(t,overflow):
        if len(t)==7:
            f=h+sum(i[0] for i in t)
            if f>27 or h>f//8:return
            key=tuple(t)
            canonical=min(tuple(key[j-1] for j in perm) for perm in group)
            if canonical==key:
                collected.setdefault(f,[]).append([admissible[j][typ] for j,typ in enumerate(key)])
            return
        for typ in admissible[len(t)]:
            if overflow+typ[2]<=3:extend(t+[typ],overflow+typ[2])
    extend([],0)
    return H,collected

def check_domains(ds, clauses):
    # Freeze a variable order. Test all choices with a bitset representing
    # constraints still violated by the prefix. One set bit is one clause.
    order=[]
    while len(order)<7:
        def priority(i):
            adds=sum((i^j) in order for j in order)
            return (-adds,len(ds[i-1]),i)
        order.append(min(set(range(1,8))-set(order), key=priority))
    ds=[ds[i-1] for i in order]
    # Use the clauses supported on at most four rings first; if
    # this restricted system is satisfiable, retry with complete constraints.
    suffix=[0]*8
    for i in reversed(range(7)):
        s=0
        for v in ds[i]:s|=v
        suffix[i]=suffix[i+1]|s
    for limit in (4,7):
        live=[]
        for clause in clauses:
            clause &= suffix[0]
            if not clause:return False,0
            if sum(bool(clause & RING[v]) for v in order)>limit:continue
            live.append(clause)
        if not live:continue
        live=sorted(set(live),key=lambda x: (max(i for i,v in enumerate(order) if x&RING[v]),x))
        width=(len(live)+7)//8
        point=[bytearray(width) for _ in range(64)]
        ends=[0]*8
        for j,cl in enumerate(live):
            p=j//8;bit=1<<(j%8)
            for z in subsets(cl):point[z.bit_length()-1][p]|=bit
            last=max(i for i,v in enumerate(order) if cl&RING[v])
            ends[last]=j+1
        point=[int.from_bytes(x,'little') for x in point]
        considered=0; levels=[]
        for i,d in enumerate(ds):
            end=max(considered,ends[i])
            short=(1<<end)-1
            need=short^((1<<considered)-1)
            considered=end
            values=[]
            for v in d:
                hits=0
                for b in subsets(v):hits|=point[b.bit_length()-1]
                values.append((hits,need&~hits))
            levels.append((need,values))
        calls=0
        def dfs(depth,remain):
            nonlocal calls
            calls+=1
            if depth==7:return True
            need,opts=levels[depth]
            active=remain&need
            for hits,miss in opts:
                if not active & miss and dfs(depth+1,remain&~hits):
                    return True
            return False
        if not dfs(0,(1<<len(live))-1):return False,calls
        if limit==7:return True,calls
    return True,0

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--h',type=int,choices=range(4))
    args=parser.parse_args()
    rows=[]
    assert len(GRAPHS)==1344
    for h in (range(4) if args.h is None else [args.h]):
        H,profiles=representatives(h)
        for f,doms in sorted(profiles.items()):
            clauses=build_clauses(f,h,H)
            nodes=0
            for ds in doms:
                feasible,count=check_domains(ds,clauses)
                if feasible:raise ValueError(('constraints survived',h,f))
                nodes+=count
            rows.append(dict(h=h,first=f,profiles=len(doms),nodes=nodes))
            print(json.dumps(rows[-1]),flush=True)
    print(json.dumps({'total_profiles':sum(row['profiles'] for row in rows),'survivors':0}))
if __name__=='__main__':
    main()
