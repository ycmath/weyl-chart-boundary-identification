"""Replay the old reduction, necessary conditions and exact upper/lower certificates."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent
OLD=ROOT/'Weyl_Q4_20261207'/'dec7'
NEW=ROOT/'dec9_main'
ENV=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1')

def read(path):
    return json.loads(path.read_text())

def run(args,expected,cwd=None):
    out=subprocess.check_output(list(map(str,args)),cwd=cwd or ROOT,env=ENV,text=True)
    assert json.loads(out)==read(expected),expected
    return json.loads(out)

def main():
    old=run([sys.executable,OLD/'replay.py'],OLD/'results/REPLAY.json')
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'plane'
        subprocess.run(['c++','-O3','-std=c++17',str(OLD/'global/local_plane.cpp'),'-o',str(exe)],check=True)
        run([exe],OLD/'results/local_plane.json')
    low=run([sys.executable,ROOT/'dec9_search/low_replay.py'],ROOT/'dec9_search/low_receipt.json')
    runs=sorted((NEW/'results').glob('case_*_*.json'))
    def case(f):
        _,p,B=f.stem.split('_')
        return run([sys.executable,NEW/'code/verify_case.py',p,B],f)
    with ThreadPoolExecutor(max_workers=2) as pool:results=list(pool.map(case,runs))
    by_budget={B:{o['first'] for o in results if o['budget']==B} for B in (80,81)}
    by_budget[81].update(o['p'] for o in low['exclusions'])
    assert all(by_budget[B]==set(old['remaining_first_sizes'][str(B)]) for B in (80,81))
    final=next(r for r in results if (r['first'],r['budget'])==(66,81))
    assert final['geometric_profiles']==sorted((ROOT/'dec9_strip_extra/p66_profiles.txt').read_text().splitlines())
    run([sys.executable,ROOT/'dec9_strip_extra/finish66.py'],ROOT/'dec9_strip_extra/receipt.json')
    run([sys.executable,ROOT/'dec9_66_frame/symmetric.py'],ROOT/'dec9_66_frame/symmetric.json')
    run([sys.executable,ROOT/'dec9_66_frame/strip.py'],ROOT/'dec9_66_frame/strip.json')
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'holes'
        subprocess.run(['c++','-O3','-std=c++20',str(ROOT/'dec9_66_frame/five_holes.cpp'),'-o',str(exe)],check=True)
        assert subprocess.check_output([exe],text=True)==(ROOT/'dec9_66_frame/five_holes.txt').read_text()
    run([sys.executable,ROOT/'dec9_frames/frame14.py'],ROOT/'dec9_frames/frame14.json')
    run([sys.executable,ROOT/'dec9_five/replay.py'],ROOT/'dec9_five/receipt.json')
    run([sys.executable,NEW/'code/frame_greedy.py'],NEW/'results/frame_greedy.json')
    assert read(NEW/'results/regression70.json')==read(OLD/'results/regression70.json')
    controls=read(OLD/'results/board_controls.json')
    for label,p,b in [('frame70',70,12),('frame75',75,7)]:
        assert any(s['first']==p and s['second_budget']==b and s['accepted'] for s in controls[label]['checks'])
    return dict(q=4,k=4,supports=322560,phases_per_support=2048,oracle='signed exact component',
                deterministic_batches=2,worst_case_minimum=82,
                excluded_remaining_first_sizes={B:sorted(v) for B,v in by_budget.items()},
                positive_controls=[[70,12],[75,7]],last_geometric_cases=final['geometric_end_cases'])
if __name__=='__main__':print(json.dumps(main(),indent=2))
