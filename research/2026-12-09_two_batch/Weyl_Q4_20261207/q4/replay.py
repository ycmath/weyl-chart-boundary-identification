"""Replay q=4 proof computations and compare to the shipped receipts.

Python >=3.10, NumPy, a g++ compiler with C++20. No network access required.
"""
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

HERE=Path(__file__).resolve().parent
ENV=dict(os.environ,PYTHONDONTWRITEBYTECODE="1",OPENBLAS_NUM_THREADS="1")


def run(args):
    return subprocess.run(list(map(str,args)),check=True,stdout=subprocess.PIPE,
                          env=ENV,cwd=HERE).stdout


def compare(actual, file):
    data=file.read_bytes()
    if file.suffix==".json":
        if json.loads(actual)!=json.loads(data):
            raise AssertionError(file)
    elif actual!=data:
        raise AssertionError(file)
    return file.relative_to(HERE).as_posix()


def replay():
    scripts=[
        ("code/erasure_audit","results/erasure_audit"),("code/check_completion","results/check_completion"),
        ("code/solve_fiber","results/solve_fiber"),("global/verify_lower74","global/lower74_receipt"),
        ("global/audit_integer","global/audit_integer"),("global/direction_bounds","global/direction_receipt"),
        ("global/size81_check","global/size81_receipt"),("global/positive_control","global/positive_control"),
        ("five_columns/check_frame82","five_columns/frame82"),("five_columns/audit_frame82","five_columns/audit_frame82"),
        ("five_columns/audit_dependent","five_columns/audit_dependent"),("five_columns/flat_check","five_columns/flat_check"),
        ("five_columns/hyperplane_filter","five_columns/hyperplane_filter"),("six_columns/frame_checks","six_columns/frame_checks")]
    def python_job(pair):
        src,out=pair
        return [compare(run([sys.executable,HERE/(src+".py")]),HERE/(out+".json"))]
    with tempfile.TemporaryDirectory() as tmp:
        def cpp_job(name):
            exe=Path(tmp)/Path(name).name
            run(["g++","-O3","-std=c++20",HERE/(name+".cpp"),"-o",exe])
            if name=="five_columns/frame82":
                receipt=[]
                for stem,mode in (("frame82",[]),("dependent",["dependent"])):
                    witness=Path(tmp)/(stem+"_witnesses.tsv")
                    raw=run([exe,witness,*mode])
                    receipt.append(compare(raw,HERE/"five_columns"/(stem+".tsv")))
                    receipt.append(compare(witness.read_bytes(),HERE/"five_columns"/witness.name))
                return receipt
            ref={"code/fiber_design":"results/fiber_design.json",
                 "six_columns/circuit69":"six_columns/circuit69.txt",
                 "six_columns/circuit67_68":"six_columns/circuit67_68.txt"}[name]
            return [compare(run([exe]),HERE/ref)]
        with ThreadPoolExecutor(max_workers=4) as pool:
            jobs=[pool.submit(cpp_job,name) for name in ("code/fiber_design","five_columns/frame82",
                                    "six_columns/circuit69","six_columns/circuit67_68")]
            jobs.extend(pool.submit(python_job,pair) for pair in scripts)
            matches=sorted(item for job in jobs for item in job.result())
    return dict(matched=len(matches),files=matches)


if __name__=="__main__":
    print(json.dumps(replay(),indent=2))
