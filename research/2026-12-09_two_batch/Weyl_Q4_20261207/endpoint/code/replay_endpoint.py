#!/usr/bin/env python3
"""Rebuild and compare the sparse-endpoint evidence in a temporary folder."""
from pathlib import Path
import argparse
import json
import os
import subprocess
import sys
import tempfile

def run(cmd):
    result=subprocess.run(cmd,check=True,stdout=subprocess.PIPE,text=True,
                          env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1'))
    return result.stdout

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--independent-only',action='store_true',
                        help='pure-Python 31-query impossibility proof only')
    args=parser.parse_args()
    code=Path(__file__).resolve().parent
    data=code.parent/'results'
    verified=[]
    with tempfile.TemporaryDirectory(prefix='weyl-endpoint-') as temp:
        if not args.independent_only:
            for script,ref in [('frame_validation.py','frame_validation.json'),
                               ('extra_protocols.py','extra_protocols.json'),
                               ('optimal_strips.py','optimal_strips.json'),
                               ('three_round_28.py','three_round_28.json'),
                               ('strict_gap_checks.py','strict_gap_checks.json'),
                               ('round_pipeline.py','round_pipeline.json')]:
                assert json.loads(run([sys.executable,str(code/script)]))==json.loads((data/ref).read_text())
                verified.append(ref)
            report=Path(temp)/'lower32.json'
            run([sys.executable,str(code/'endpoint_lower32.py'),'--output',str(report)])
            assert json.loads(report.read_text())==json.loads((data/'endpoint_lower32.json').read_text())
            verified.append('endpoint_lower32.json')
            for name,cases in [('unsigned_first',[(['27','0'],'unsigned_27.txt'),(['28','0'],'unsigned_28.txt')]),
                               ('known_parity',[([],'known_parity.txt')])]:
                exe=str(Path(temp)/name)
                run([os.environ.get('CXX','c++'),'-O3','-std=c++17',str(code/(name+'.cpp')),'-o',exe])
                for options,ref in cases:
                    actual=run([exe,*options])
                    assert actual.strip()==(data/ref).read_text().strip(), ref
                    verified.append(ref)
        for h in range(4):
            fname=f'independent_h{h}.jsonl'
            actual=run([sys.executable,str(code/'audit_profiles.py'),'--h',str(h)])
            assert [json.loads(s) for s in actual.splitlines()]==[
                json.loads(s) for s in (data/fname).read_text().splitlines()]
            verified.append(fname)
    print(json.dumps({'status':'PASS','matched_experiments':verified},indent=2))
if __name__=='__main__':
    main()
