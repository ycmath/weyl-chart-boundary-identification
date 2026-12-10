"""Replay the original seed in memory and compare every stored circuit record."""
import json
from pathlib import Path
import random
import sys

BASE=Path(__file__).resolve().parents[2]/'Weyl_Q4_20261207'
sys.path.insert(0,str(BASE/'code'))
import run_exact

rng=random.Random(run_exact.SEED)
abstract=run_exact.verify_abstract(rng)
circuits=run_exact.verify_circuits(rng)
arch=json.loads((BASE/'results/exact_summary.json').read_text())
assert abstract==arch['abstract']
records=circuits.pop('records')
assert circuits==arch['circuits']
saved=json.loads((BASE/'results/circuit_cases.json').read_text())
if isinstance(saved,dict):saved=saved['records']
assert records==saved
high=run_exact.verify_higher_degree(rng)
high.pop('records')
assert high==arch['higher_degree']
print(json.dumps(dict(seed=run_exact.SEED,circuits=len(records),checks=circuits,hyperquadratic_checks=high),sort_keys=True))
