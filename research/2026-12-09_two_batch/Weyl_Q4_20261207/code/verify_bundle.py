#!/usr/bin/env python3
"""Verify frozen files, optionally replay every CPU experiment in a temp copy.

Usage:
  python3 code/verify_bundle.py
  python3 code/verify_bundle.py --replay
  python3 code/verify_bundle.py --replay --lean /path/to/lean

No installation or network calls. The frozen evidence is not overwritten.
Use --record only when intentionally writing a new integration receipt.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--replay', action='store_true')
    ap.add_argument('--lean', help='optional Lean executable for the separate kernel check')
    ap.add_argument('--record', type=Path, help='optional integration JSON output')
    args = ap.parse_args()
    base = Path(__file__).resolve().parents[1]
    manifest = base / 'SHA256SUMS'
    hashes = 0
    if manifest.exists():
        for line in manifest.read_text().splitlines():
            digest, rel = line.split('  ', 1)
            path = (base / rel).resolve()
            assert path.is_relative_to(base), rel
            assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, rel
            hashes += 1
    for path in (base / 'code').glob('*.py'):
        compile(path.read_text(), str(path), 'exec')
    for path in base.rglob('*.json'):
        json.loads(path.read_text())
    exact = json.loads((base/'results/exact_summary.json').read_text())
    assert exact['status'] == 'PASS'
    for name, digest in exact['source_sha256'].items():
        assert hashlib.sha256((base/'code'/name).read_bytes()).hexdigest() == digest
    formal = json.loads((base/'lean/verification.json').read_text())
    assert formal['status'] == 'PASS' and formal['audited_theorems'] == 29
    assert hashlib.sha256((base/'lean/MultiHadamardCore.lean').read_bytes()).hexdigest() == formal['source_sha256']
    result = {'status': 'PASS', 'manifest_files_checked': hashes,
              'frozen_source_hashes_match': True, 'replays': [],
              'lean_replayed': False,
              'original_lean_4_35_tested': False}
    if args.replay:
        with tempfile.TemporaryDirectory(prefix='weyl_replay_') as td:
            work = Path(td) / 'bundle'
            shutil.copytree(base, work, ignore=shutil.ignore_patterns('__pycache__', '*.pyc', 'SHA256SUMS', 'INTEGRATION_CHECK.json'))
            scripts = ['run_exact.py', 'query_recovery.py', 'known_support_optimal.py',
                       'gauge_geometry_checks.py', 'gauge_intersection.py',
                       'nonadaptive_queries.py']
            env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
            for script in scripts:
                started = time.perf_counter()
                run = subprocess.run([sys.executable, str(work/'code'/script)],
                                     cwd=work, env=env, capture_output=True, text=True, timeout=180)
                if run.returncode:
                    print(run.stdout, file=sys.stderr)
                    print(run.stderr, file=sys.stderr)
                    raise RuntimeError(script + ' failed')
                row = {'script': script, 'exit_code': 0,
                       'seconds': time.perf_counter()-started,
                       'stdout_sha256': hashlib.sha256(run.stdout.encode()).hexdigest()}
                result['replays'].append(row)
                print(script + ': PASS', flush=True)
            if args.lean:
                lean_path = str(Path(args.lean).resolve())
                run = subprocess.run([sys.executable, str(work/'lean/verify_lean.py'),
                                      '--lean', lean_path], cwd=work,
                                     env=env, capture_output=True, text=True, timeout=180)
                if run.returncode:
                    print(run.stdout, file=sys.stderr)
                    print(run.stderr, file=sys.stderr)
                    raise RuntimeError('Lean replay failed')
                receipt = json.loads((work/'lean/verification.json').read_text())
                assert receipt['status'] == 'PASS'
                result['lean_replayed'] = True
                result['lean_version'] = receipt['lean_version']
                result['lean_theorems'] = receipt['audited_theorems']
                print('Lean kernel and axiom audit: PASS', flush=True)
    if args.record:
        args.record.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
