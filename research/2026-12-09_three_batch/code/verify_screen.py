"""Independently re-evaluate every support in each output witness fiber."""
import json
from pathlib import Path
from opening_screen import run
from opening_bound import maps,transcript,support_bound

ROOT=Path(__file__).resolve().parents[1]
def main():
    saved=json.loads((ROOT/'results/screen_receipt.json').read_text())
    G=maps(4);out={}
    for file in sorted((ROOT/'examples').glob('first*.json')):
        first=[tuple(p) for p in json.loads(file.read_text())]
        now=run(first)
        assert now in list(saved.values())
        sig=tuple((x,y-1) for x,y in enumerate(now['witness_signature']) if y)
        fiber=[g for g in G if transcript(first,g)==sig]
        assert len(fiber)==now['witness_fiber_size']
        minimum=min(support_bound(first,g)['unavoidable_total'] for g in fiber)
        assert minimum==now['adaptive_lower']
        out[file.stem]=dict(lower=minimum,witness_supports=len(fiber))
    return out
if __name__=='__main__':print(json.dumps(main(),indent=2))
