#!/usr/bin/env python3
"""Replay every follow-up exact experiment, compare results as JSON, without writing them."""
import json
import os
import subprocess
import sys
from pathlib import Path

CHECKS = {
    "known_support_batch.py": "known_support_batch.json",
    "small_unknown.py": "small_unknown.json",
    "hyperplane_exact.py": "hyperplane_exact.json",
    "two_batches_small.py": "two_batches_small.json",
    "check_batch_certificate.py": "batch_certificate_check.json",
    "partial_anchor_exact.py": "partial_anchor_results.json",
}

def main():
    folder = Path(__file__).resolve().parent
    outputs = []
    for script, expected in CHECKS.items():
        run = subprocess.run([sys.executable, str(folder / script)], check=True,
                             env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1"),
                             capture_output=True, text=True)
        observed = json.loads(run.stdout)
        stored = json.loads((folder.parent / "results" / expected).read_text())
        if observed != stored:
            raise ValueError(f"Replay differs from {expected}")
        outputs.append({"script":script, "against":expected, "matches":True})
    print(json.dumps({"status":"PASS", "exact_replays":outputs}, indent=2))

if __name__ == "__main__":
    main()
