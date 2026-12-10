"""Reference checks of actual full signatures, returned certificates, and adversarial cases."""
from pathlib import Path
import json,subprocess,tempfile,random
import numpy as np
from itertools import permutations

ROOT=Path(__file__).resolve().parent

def charts():
    table=np.arange(16).reshape(-1,1)
    for _ in range(4):
        a,b=np.nonzero((table[:,:,None]!=np.arange(16)).all(axis=1))
        block=table[a]
        table=np.c_[block,block^block[:,:1]^b[:,None]]
    assert table.shape==(322560,16)
    return table.astype(np.uint8)

def run():
    maps=charts(); rng=random.Random(91204)
    frame={(x,y) for x in (0,1,2,4,8) for y in range(15)}
    boards={'frame75':frame,'empty':set(),'full':set(divmod(i,16) for i in range(256))}
    for n in (72,73,128,180,220):
        boards[f'random{n}']={divmod(x,16) for x in rng.sample(range(256),n)}
    # Omit precisely the cells through the varying parts of two plane-agreement maps.
    g=lambda x:x
    h=lambda x:x^(x>>2)
    boards['plane_pair_only']={(x,y) for x in range(16) for y in range(16)
                                if g(x)==h(x) or y not in (g(x),h(x))}
    rec={}
    with tempfile.TemporaryDirectory() as name:
        exe=Path(name)/'screen'
        subprocess.run(['c++','-std=c++20','-O2',ROOT/'minor_screen.cpp','-o',exe],check=True)
        for label,board in boards.items():
            probe=' '.join(f'{x:x}{y:x}' for x,y in sorted(board))
            out=json.loads(subprocess.check_output([exe],input=probe,text=True))
            B=np.zeros((16,16),bool)
            for x,y in board:B[x,y]=True
            hit=B[np.arange(16),maps]
            sig=np.ascontiguousarray((maps+1)*hit).view('V16').ravel()
            distinct=len(np.unique(sig));m=int(hit.sum(1).min())
            assert (out['rule']=='pass')==(m>=3 and distinct==322560)
            gs=out['maps']
            for g in gs:
                assert len(set(g))==16 and all(g[i^j]==g[i]^g[j]^g[0] for i in range(16) for j in range(16))
            if len(gs)==2:
                A,C=gs
                assert A!=C and {(x,A[x]) for x in range(16) if (x,A[x]) in board}=={(x,C[x]) for x in range(16) if (x,C[x]) in board}
            if len(gs)==1:assert sum((x,gs[0][x]) in board for x in range(16))<3
            if label=='plane_pair_only':assert out['rule']=='three_cosets'
            rec[label]=dict(first=len(board),min_hits=m,signatures=distinct,screen=out)
    return rec
if __name__=='__main__':print(json.dumps(run(),indent=2))
