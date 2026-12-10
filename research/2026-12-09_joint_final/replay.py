"""Replay the joint-final proof certificates with exact JSON comparison."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import os
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CASES = [('joint_final.py','joint_final_receipt.json'),
         ('verify_low_outside.py','low_outside_receipt.json'),
         ('audit.py','audit_receipt.json'),
         ('verify_first48_joint.py','first48_joint_receipt.json'),
         ('verify_first50_joint.py','first50_joint_receipt.json'),
         ('verify_construct46.py','first46_receipt.json'),
         ('verify_first46_low.py','first46_low_receipt.json')]

def check(case):
    script,receipt=case
    env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1')
    data=json.loads(subprocess.check_output([sys.executable,str(ROOT/'code'/script)],env=env,text=True))
    assert data==json.loads((ROOT/'results'/receipt).read_text()),script
    return script

def main():
    if not __debug__:raise SystemExit('Do not use -O: assertions are the certificate checks.')
    with ThreadPoolExecutor(max_workers=2) as pool:
        passed=list(pool.map(check,CASES))
    return dict(all_checks_passed=True,checks=passed,
                first48_71_excluded_with_joint_final=True,
                first50_71_excluded_with_joint_final=True,
                global_three_batch_interval=[71,72],
                first46_partial=dict(certified_orbits=85,total_orbits=90,certified_supports=284160,unresolved_supports=38400),
                fixed_opening_72_upper_bounds='not asserted in this packet',
                numerical_method='Python standard library, integer and GF(2) arithmetic')

if __name__=='__main__':print(json.dumps(main(),indent=2))
