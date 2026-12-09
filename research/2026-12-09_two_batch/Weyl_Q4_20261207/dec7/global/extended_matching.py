"""Replay extra low-density exclusions with the longer affine-plane profile table.

The verifier compiles plane_profiles.cpp in a temporary directory and recomputes the bounds.
"""
import json
import subprocess
import sys
import tempfile
from pathlib import Path
import numpy as np
import shadow
from matching_bound import min_score,verify


def use_profiles():
    base=Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as temp:
        binary=Path(temp)/'plane_profiles'
        subprocess.run(['c++','-std=c++17','-O3',str(base/'plane_profiles.cpp'),'-o',str(binary)],check=True)
        result=subprocess.run([str(binary)],check=True,capture_output=True,text=True)
    caps=dict(tuple(map(int,line.split())) for line in result.stdout.splitlines())
    assert set(caps)==set(range(28))
    original=shadow.plane_capacity
    shadow.plane_capacity=lambda n:0 if n<0 else caps[n] if n<=27 else original(n)
    return caps


if __name__=='__main__':
    caps=use_profiles()
    path=Path(__file__).with_name('extended_weights.json')
    if '--discover' in sys.argv:
        from find_matching_weights import find,solve_min
        data={'mean':{},'matching':{}}
        for B,p in [(80,55),(80,56)]:
            j,A,_=shadow.rows(B-p,shadow.orbit_reps())
            data['mean'][f'{B},{p}']=solve_min(j,A,16*j)
        for B,p in [(81,54),(81,55)]:
            data['matching'][f'{B},{p}']=find(B,p)
        path.write_text(json.dumps(data,indent=2)+'\n')
    data=json.loads(path.read_text())
    means=[]
    for key,cert in data['mean'].items():
        B,p=map(int,key.split(','))
        j,A,_=shadow.rows(B-p,np.arange(65536))
        score=min_score(j,A,16*j,cert)
        assert cert['rate']==0 and score>p*cert['unit']
        means.append([B,p,score,cert['unit']])
    matches=[verify(*map(int,k.split(',')),v) for k,v in data['matching'].items()]
    print(json.dumps(dict(profile=caps,mean=means,matching=matches),indent=2))
