"""Optional floating-point discovery of integer witnesses. Verification is exact."""
from math import comb
from pathlib import Path
import json
import numpy as np
from scipy.optimize import linprog
from conditional import cond_rows
from shadow import orbit_reps,rows


def solve_min(j,A,obj,first=None):
    eq=[np.ones(len(j))];target=[1]
    if first is not None:
        eq.append(j);target.append(first/16)
    solution=linprog(obj,A_eq=eq,b_eq=target,A_ub=A,b_ub=np.zeros(len(A)),bounds=(0,None))
    if not solution.success:
        raise ArithmeticError(solution.message)
    scale=10**7
    return dict(unit=scale, weights=[round(-x*scale) for x in solution.ineqlin.marginals],
                rate=round(solution.eqlin.marginals[-1]*scale) if first is not None else 0)


def find(B,p):
    b=B-p
    j,A,names=cond_rows(0,1,b)
    keep=j+1+b>=11
    cell=solve_min(j[keep],A[:,keep],15*j[keep])
    # Recover a valid integer ceiling from the discovery representatives.
    L=15*j[keep]*cell['unit']+np.asarray(cell['weights'],dtype=np.int64)@A[:,keep]
    smin=-(-int(L.min())//cell['unit'])
    theta=p+1-smin
    j,A,names=rows(b,orbit_reps())
    keep=j+b>=11;j=j[keep]
    m2=np.array([240*comb(int(v),2) for v in j])
    m3=np.array([3360*comb(int(v),3) for v in j])
    obj=3*m3-(3*(p-2)-2*(theta-6))*m2
    hist=solve_min(j,A[:,keep],obj,p)
    return dict(cell=cell,hist=hist,theta=theta)


if __name__=='__main__':
    pairs=[(79,63),(79,64),(79,67),(79,68),(80,63)]
    data={f'{B},{p}':find(B,p) for B,p in pairs}
    Path(__file__).with_name('matching_weights.json').write_text(json.dumps(data,indent=2)+'\n')
