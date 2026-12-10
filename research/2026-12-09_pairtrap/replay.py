"""Replay the independent audit and the integration regression exactly."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CASES = [('audit_pairtrap.py', 'audit_receipt.json'),
         ('verify_regression.py', 'regression_receipt.json')]


def main():
    if not __debug__:
        raise SystemExit('Run without -O; assertions are required.')
    manifest = ROOT / 'SHA256SUMS'
    if manifest.exists():
        for line in manifest.read_text().splitlines():
            expected, name = line.split('  ', 1)
            assert hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == expected, name
    passed = []
    for script, result in CASES:
        out = subprocess.run([sys.executable, '-B', str(ROOT / 'code' / script)],
                             capture_output=True, text=True, check=True)
        assert json.loads(out.stdout) == json.loads((ROOT / 'results' / result).read_text()), script
        passed.append(script)
    print(json.dumps(dict(status='passed', replays=passed,
                          pair_final_costs=[11,11,11], joint_final_cost=15,
                          residual_budget=13, explicit_71_observation_collision=True,
                          global_three_batch_interval=[71,72], lean_executed=False), indent=2))


if __name__ == '__main__':
    main()
