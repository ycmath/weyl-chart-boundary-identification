"""Regenerate the December 7 exact receipts and compare decoded data."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import os
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
ENV=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1')
CASES=[
 ('code/regression70.py','results/regression70.json',[]),
 ('code/eight.py','results/eight.json',[]),
 ('code/board_cli.py','results/board_controls.json',['--controls']),
 ('classification/rank17_audit.py','classification/rank17_audit.json',[]),
 ('classification/rank18_audit.py','classification/rank18_audit.json',[]),
 ('global/verify_certificates.py','results/certificates_receipt.json',[]),
 ('global/matching_bound.py','global/matching_receipt.json',[]),
 ('global/verify_point.py','results/point_receipt.json',[]),
 ('global/point_positive.py','global/point_positive.json',[]),
 ('global/extended_matching.py','global/extended_receipt.json',[]),
 ('global/exclude71.py','global/exclude71.json',[]),
 ('global/exclude74.py','global/exclude74.json',[]),
 ('search/audit_boards.py','search/board_audit.json',[]),
 ('search/core_search.py','search/core_search.json',[]),
]

def run(case):
    script,receipt,args=case
    res=subprocess.run([sys.executable,str(ROOT/script),*args],cwd=ROOT,env=ENV,
        capture_output=True,text=True)
    if res.returncode:raise RuntimeError(f'{script}\n{res.stderr}')
    if json.loads(res.stdout)!=json.loads((ROOT/receipt).read_text()):
        raise AssertionError(f'{receipt} differs from fresh output of {script}')
    return receipt

def main():
    with ThreadPoolExecutor(max_workers=3) as pool:
        receipts=list(pool.map(run,CASES))
    point=json.loads((ROOT/'results/point_receipt.json').read_text())
    extra=json.loads((ROOT/'global/extended_receipt.json').read_text())
    sizes={int(k):set(v) for k,v in point['remaining_first_sizes'].items()}
    for B,p,n,d in extra['mean']:
        if B in sizes and n>p*d:sizes[B].discard(p)
    assert not sizes[79]
    assert sizes[80]=={60,61,65,68,69,72}
    assert sizes[81]==set(range(56,75))-{64,67,71,74}
    return dict(all_replays_passed=True,receipts=receipts,global_two_batch_interval=[80,82],
                remaining_first_sizes={str(B):sorted(v) for B,v in sizes.items()})

if __name__=='__main__':print(json.dumps(main(),indent=2))
