"""Replay all archived results, keeping receipt comparison on decoded exact data."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import os
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
ENV=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1')
CASES=[
 ('protocol.py','receipt.json'),
 ('protocol72.py','receipt72.json'),
 ('verify_fixed56.py','fixed56_receipt.json'),
 ('opening_bound.py','opening_receipt.json'),
 ('h1_plane48.py','h1_plane48_receipt.json'),
 ('nonminimal_counterexample.py','nonminimal_receipt.json'),
 ('opening_structure.py','opening_structure_receipt.json'),
 ('verify_first48_middle.py','first48_middle.json'),
 ('zero46.py','zero46_receipt.json'),
 ('promising_openings.py','promising_receipt.json'),
 ('verify_first50_middle.py','first50_middle.json')]
def case(names):
    script,receipt=names
    fresh=json.loads(subprocess.check_output([sys.executable,str(ROOT/'code'/script)],env=ENV,text=True))
    assert fresh==json.loads((ROOT/'results'/receipt).read_text()),script
    return script
def main():
    if not __debug__:raise SystemExit('Run without -O: the exact verifiers require assertions.')
    with ThreadPoolExecutor(max_workers=2) as pool:passed=list(pool.map(case,CASES))
    check=json.loads(subprocess.check_output([sys.executable,str(ROOT/'code/verify_screen.py')],env=ENV,text=True))
    return dict(all_replays_passed=True,passed=passed,independent_opening_filter=check,
                global_three_batch_interval=[71,72],fixed_first_minima_with_arbitrary_later_adaptivity={'56':73,'52':72},
                lean_status='candidates; not compiled in this update')
if __name__=='__main__':print(json.dumps(main(),indent=2))
