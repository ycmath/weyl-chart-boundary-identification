"""Exact second-batch necessary condition from parallel lifts on affine halfspaces.
CLI: python3 hyperplane_filter.py [input.json]
Input JSON is a list of distinct [input,output] cells, integers 0..15.
"""
from itertools import product
import json
import sys
import numpy as np


def cube_chart(normal, bit):
    kernel = [x for x in range(16) if (x & normal).bit_count() % 2 == 0]
    off = next(x for x in range(16) if x not in kernel)
    span = [0]
    for x in kernel:
        if x not in span:
            span += [x ^ old for old in span]
    return np.array([y ^ (off if bit else 0) for y in span])


def linear_group():
    maps = []
    for cols in product(range(1,8), repeat=3):
        table = [0]
        for col in cols:
            table += [x ^ col for x in table]
        if len(set(table)) == 8:
            maps.append(table)
    assert len(maps)==168
    return np.array(maps)


def check(cells):
    assert len(set(map(tuple,cells))) == len(cells)
    board = np.zeros((16,16), dtype=np.uint8)
    for x,y in cells:
        assert 0 <= x < 16 and 0 <= y < 16
        board[x,y] = 1
    maps = linear_group()
    xcoords = np.arange(8)
    translated = maps[:,None,:] ^ np.arange(8)[None,:,None]
    shapes = {(ell,b): cube_chart(ell,b) for ell in range(1,16) for b in (0,1)}
    best, record = 0, None
    for lin in range(1,16):
        for lout in range(1,16):
            counts = {}
            for a,b in product((0,1), repeat=2):
                sub = board[np.ix_(shapes[lin,a], shapes[lout,b])]
                counts[a,b] = sub[xcoords, translated].sum(axis=2, dtype=np.int32)
            for (a,b), arr in counts.items():
                misses = (arr==0).sum(axis=1)
                other = counts[1^a,1^b]
                h = np.minimum(7, other.min(axis=1))
                required = np.where(misses>0, 7-h+4*misses, 0)
                idx = int(required.argmax())
                if int(required[idx])>best:
                    best = int(required[idx])
                    record = dict(input_normal=lin,input_bit=a,output_normal=lout,output_bit=b,
                                  linear_table=maps[idx].tolist(), escape_lifts=int(misses[idx]),
                                  common_rank=int(h[idx]), complementary_shift=int(other[idx].argmin()))
    return dict(first_size=len(cells), largest_second_lower=best, lower_total=best+len(cells),
                tested_block_linear_maps=900*168, witness=record)


if __name__=='__main__':
    if len(sys.argv)>1:
        with open(sys.argv[1]) as f:
            print(json.dumps(check(json.load(f)),indent=2))
    else:
        upper = check([(x,y) for x in (0,1,2,4,8) for y in range(15)])
        assert upper['lower_total'] == 82
        cross = check([(x,y) for x in range(16) for y in range(16)
                       if (x<3 or y<3) and (x+y)%3!=2])
        assert cross['largest_second_lower'] >= 32
        print(json.dumps(dict(known_82=upper, mixed_board=cross), indent=2))
