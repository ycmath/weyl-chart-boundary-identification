"""Replay exact first46 certificates and compare every stored receipt."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CASES = [
    ("verify_first46_compact.py", "first46_compact_receipt.json"),
    ("verify_first46_long.py", "first46_long_receipt.json"),
    ("audit_first46.py", "first46_audit_receipt.json"),
    ("triple_bound.py", "triple_bound_receipt.json"),
]

def main():
    if not __debug__:
        raise SystemExit("Run without -O; assertions are part of the verifier.")
    checks = []
    manifest = ROOT / "SHA256SUMS"
    if manifest.exists():
        for line in manifest.read_text().splitlines():
            expected, name = line.split("  ", 1)
            actual = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
            assert actual == expected, name
    for script, receipt in CASES:
        result = subprocess.run([sys.executable, "-B", str(ROOT / "code" / script)],
                                text=True, capture_output=True, check=True)
        actual = json.loads(result.stdout)
        expected = json.loads((ROOT / "results" / receipt).read_text())
        assert actual == expected, script
        checks.append(script)
    answer = dict(all_replays_passed=True, passed=checks,
                  fixed_first46_total71_impossible=True,
                  joint_final_recovery_allowed=True,
                  fixed_first46_lower=72,
                  fixed_first46_upper="not established here",
                  global_three_batch_interval=[71,72],
                  lean_status="Uncompiled candidates, not a new kernel-checked proof.")
    print(json.dumps(answer, indent=2))

if __name__ == "__main__":
    main()
