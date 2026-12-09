"""Optional certificate discovery. Verification in verify_lower74.py is integer-only."""
import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

from verify_lower74 import constraints, parameters, separates, strata


def find(rows, values, caps):
    dimension = len(rows)
    # A linear combination of constraints has a lower bound from its RHS and
    # an upper bound from the integer histogram's known box. Seek a strict gap.
    nonempty = [j for j,c in enumerate(caps) if c]
    matrix = np.array([[r[j] for r in rows] for j in nonempty],dtype=float)
    constraints_ub = np.hstack((matrix,-np.eye(len(nonempty))))
    objective = [-v for v in values] + [caps[j] for j in nonempty]
    bounds = [(-1,1)]*3 + [(-1,0)]*(dimension-3) + [(0,None)]*len(nonempty)
    optimal = linprog(objective, A_ub=constraints_ub,b_ub=[0]*len(nonempty),
                      bounds=bounds, method='highs')
    if not optimal.success or optimal.fun >= -1e-7:
        return None
    for denominator in (100,10000,10000000,10000000000):
        fractions = [Fraction(float(x)).limit_denominator(denominator)
                     for x in optimal.x[:dimension]]
        mult = math.lcm(*(q.denominator for q in fractions))
        integers = [int(q*mult) for q in fractions]
        if separates(integers, rows, values, caps):
            return integers
    raise ArithmeticError('Failed to rationalize a numerical separator.')


def main():
    output = {}
    for p,h in strata():
        top,low,high = parameters(p,h)
        weights = []
        for m in range(low,high+1):
            rows,values,caps = constraints(p,h,m,top)
            if not any(separates(w,rows,values,caps) for w in weights):
                new = find(rows,values,caps)
                if new is None:
                    raise RuntimeError(('relaxation feasible',p,h,m))
                weights.append(new)
        output[f'{p},{h}'] = weights
    Path(__file__).with_name('separators74.json').write_text(json.dumps(output,indent=2)+'\n')

if __name__=='__main__':
    main()
