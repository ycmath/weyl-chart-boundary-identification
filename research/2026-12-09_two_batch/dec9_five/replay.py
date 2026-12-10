"""Regenerate native blockers, marked orbits, and all physical lift checks."""
from pathlib import Path
import json, os, subprocess, tempfile
from representatives import run
ROOT=Path(__file__).resolve().parent

def main():
    receipt={}
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        for exe in ('blockers','five_lifts'):
            subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3',str(ROOT/(exe+'.cpp')),'-o',str(work/exe)],check=True)
        for limit in (14,15):
            with (work/'list').open('w') as out:
                r=subprocess.run([work/'blockers',str(limit)],stdout=out,stderr=subprocess.PIPE,text=True,check=True)
            reps=run(work/'list',work/'reps')
            check=subprocess.run([work/'five_lifts',str(limit),work/'reps'],capture_output=True,text=True,check=True)
            z=json.loads(check.stdout)
            assert z['five_paths']==0 and z['reps']==(74 if limit==14 else 203)
            receipt[limit]=dict(search=json.loads(r.stderr),orbits=reps,lifts=z)
    return receipt
if __name__=='__main__':print(json.dumps(main(),indent=2))
