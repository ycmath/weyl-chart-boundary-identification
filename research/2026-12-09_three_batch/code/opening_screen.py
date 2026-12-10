"""Exact first-mask lower-bound filter, including all terminal supports in each fiber."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parent
def run(first):
    first=[tuple(map(int,c)) for c in first]
    assert len(first)==len(set(first)) and all(0<=x<16 and 0<=y<16 for x,y in first)
    masks=[sum(1<<y for xx,y in first if xx==x) for x in range(16)]
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'screen'
        subprocess.run(['c++','-O3','-std=c++17',str(ROOT/'opening_screen.cpp'),'-o',str(exe)],check=True)
        output=subprocess.check_output([exe],input=' '.join(map(str,masks)),text=True)
    return json.loads(output)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('mask',help='JSON array of [input,output] cells, or {"hex_cells":"00 01 ..."}')
    args=parser.parse_args()
    data=json.loads(Path(args.mask).read_text())
    if isinstance(data,dict):data=[divmod(int(x,16),16) for x in data['hex_cells'].split()]
    print(json.dumps(run(data),indent=2))
if __name__=='__main__':main()
