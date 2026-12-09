"""Exact certificate for excluding all 74-cell openings at total budget 81."""
from collections import Counter
from itertools import combinations
from fractions import Fraction
from math import comb
import json


def flat_masks():
    planes = [sum(1<<x for x in range(16) if (a&x).bit_count()%2==b)
              for a in range(1,16) for b in (0,1)]
    affine_weights = {}
    for points in combinations(range(16),4):
        z = points[0]^points[1]^points[2]^points[3]
        affine_weights[sum(1<<x for x in points)] = 3 if z else 1
    affine_max = [0]*17
    for mask in range(65536):
        j = mask.bit_count()
        score = sum(affine_weights.get(plane & mask,0) for plane in planes)
        affine_max[j] = max(affine_max[j],score)
    linear_planes=[m & ~1 for m in planes if m&1]
    linear_weights={}
    for pts in combinations(range(1,16),3):
        linear_weights[sum(1<<x for x in pts)] = 3 if pts[0]^pts[1]^pts[2] else 1
    linear_max=[0]*16
    for mask in range(0,65536,2):
        j=mask.bit_count()
        score=sum(linear_weights.get(m&mask,0) for m in linear_planes)
        linear_max[j]=max(linear_max[j],score)
    return affine_max,linear_max


def sharp_square_cap(total, maximum):
    blocks, rest = divmod(total, maximum)
    return blocks*maximum**2+rest**2


def main():
    A,L=flat_masks()
    assert A[5:] == [3*x for x in (5,15,9,18,9,15,5,1,0,0,0,0)]
    # Normalized shadow contributes at most a_j on the RHS; a_4=7.
    assert 2*comb(4,2) <= 20*4-75+7
    for j in range(5,17):
        assert 6*comb(j,2) <= 60*j-225-A[j]
    m2_upper=120*(20*Fraction(74,16)-75)
    assert m2_upper==2100
    square_min=2*(comb(74,2)-int(m2_upper))+2*74
    one_side={9:sharp_square_cap(74,9)}
    for r in range(10,15):
        one_side[r]=r*r+sharp_square_cap(74-r,18-r)
    assert 2*max(one_side.values())<square_min
    assert L[4]<=12 and max(L[5:])<=45
    for j in range(4,16):
        assert 21+L[j]<=33*(j-3)
    residual_min=(15*40+10)//11
    assert residual_min==55 and 16*(59-residual_min)<74
    return dict(global_total_budget=81,first_size_excluded=74,affine_three_times_A_j=A,
                linear_three_times_A_j=L,bipartite_matchings_two_upper=int(m2_upper),
                sum_degrees_squared_lower=square_min,
                one_side_sum_degree_squared_caps_no_full_line=one_side,
                full_row_residual_size_min=residual_min,
                consequent_max_column_degree=59-residual_min)


if __name__ == "__main__":
    print(json.dumps(main(),indent=2))
