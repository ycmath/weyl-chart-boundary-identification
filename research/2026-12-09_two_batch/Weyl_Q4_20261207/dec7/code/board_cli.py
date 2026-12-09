"""Decide noiseless two-batch completion for any F2^4 affine-graph board, caps 0..18.

Input: a JSON array of hexadecimal xy strings or integer coordinate pairs,
or {"hex_cells":"00 10 ..."}. Example: python board_cli.py board.json --cap 14.
With --controls, run the bundled exact regression and synthetic boundary checks.
"""
import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
import re
import sys

import numpy as np

from rank_oracle import N, check_board, eval_rank, groups, mask_of

PACKAGE = Path(__file__).resolve().parents[1]
CLASSIFICATION = PACKAGE / "classification"
if not (CLASSIFICATION / "rank17.py").is_file():
    CLASSIFICATION = PACKAGE.parent / "dec7_class"
sys.path.insert(0, str(CLASSIFICATION))
from rank17 import classify
from rank18 import classify18


def read_mask(data):
    cells = data.get("hex_cells") if isinstance(data, dict) else data
    if isinstance(cells, str):
        cells = cells.split()
    if not isinstance(cells, list):
        raise ValueError("expected a list of cells or an object with hex_cells")
    board = np.zeros((N, N), dtype=bool)
    for cell in cells:
        if isinstance(cell, str) and re.fullmatch(r"[a-fA-F0-9]{2}", cell):
            x, y = divmod(int(cell, 16), 16)
        elif (isinstance(cell, list) and len(cell) == 2 and
              all(type(v) is int and 0 <= v < N for v in cell)):
            x, y = cell
        else:
            raise ValueError(f"invalid xy cell: {cell!r}")
        if board[x, y]:
            raise ValueError(f"duplicate xy cell: {x:x}{y:x}")
        board[x, y] = True
    return board


def integer_histogram(values):
    keys, occurrences = np.unique(values, return_counts=True)
    return dict(zip(map(int, keys), map(int, occurrences)))


def classify_large(family, inputs, r, cap):
    # A cell gives one new evaluation to each graph containing it. Summing the
    # largest b graph multiplicities (outside the first hits) upper-bounds the
    # number of new evaluations a b-cell second batch can provide.
    if len(family) >= 16:
        outside = np.flatnonzero(~inputs)
        incidence = np.bincount((16 * outside + family[:, outside]).ravel(),
                                minlength=256)
        received = int(np.sort(incidence)[::-1][:cap].sum())
        needed = len(family) * (11 - r)
        if received < needed:
            return dict(accepted=False, kind="incidence bound",
                        required_hits=needed, available_hits=received)
        # Any pair can certify rejection. Agreement of distinct affine maps
        # has 0,1,2,4,8 points and quadratic evaluation rank 0,1,2,4,7.
        common = (family[1:] == family[0]).sum(axis=1)
        costs = 22 - r - np.minimum(common, 7)
        j = int(np.argmax(costs))
        if int(costs[j]) > cap:
            return dict(accepted=False, kind="pair exceeds budget",
                        pair_lower=int(costs[j]), pair=[family[0].tolist(), family[1+j].tolist()])
    hs = np.flatnonzero(inputs).tolist()
    maps = family.tolist()
    return classify18(maps, hs) if cap == 18 else classify(maps, hs, cap)


def decide(board, cap):
    if type(cap) is not int or not 0 <= cap <= 18:
        raise ValueError("supported second-batch budgets are 0 through 18")
    if cap <= 13:
        out = check_board(board, cap)
        if out["accepted"]:
            out["worst_second"] = max(out["certified_fiber_cost_or_lower_histogram"])
        return out
    maps, hit, order, boundaries = groups(board)
    sizes = np.diff(boundaries)
    sizes_hist = integer_histogram(sizes)
    initial = order[boundaries[:-1]]
    weights = 1 << np.arange(N)
    masks = hit[initial] @ weights
    out = dict(first=int(board.sum()), second_budget=cap,
               histogram_of_fiber_sizes=sizes_hist)
    exact_costs = Counter()
    for size in (1, 2):
        js = np.flatnonzero(sizes == size)
        if not len(js):
            continue
        values, inv = np.unique(masks[js], return_inverse=True)
        r = np.array([eval_rank(int(x)) for x in values])[inv]
        if size == 1:
            cost = 11 - r
        else:
            second = order[boundaries[js] + 1]
            agreement = (maps[initial[js]] == maps[second]).sum(axis=1)
            cost = 22 - r - np.minimum(agreement, 7)
        counts = integer_histogram(cost)
        exact_costs.update(counts)
        if max(counts) > cap:
            j = int(js[np.argmax(cost)])
            return dict(out, accepted=False,
                        rejected_fiber=dict(size=size, kind="one" if size == 1 else "pair",
                                            first_hits=hit_strings(maps[initial[j]], hit[initial[j]]),
                                            minimum=max(counts)))
    for j in np.flatnonzero(sizes >= 3):
        idx = order[boundaries[j]:boundaries[j+1]]
        g = int(initial[j])
        result = classify_large(maps[idx], hit[g], eval_rank(int(masks[j])), cap)
        if not result["accepted"]:
            result.pop("accepted")
            return dict(out, accepted=False,
                        rejected_fiber=dict(size=len(idx), first_hits=hit_strings(maps[g], hit[g]),
                                            **result))
        exact_costs[result["minimum"]] += 1
    return dict(out, accepted=True, worst_second=max(exact_costs),
                exact_fiber_cost_histogram=dict(sorted(exact_costs.items())))


def hit_strings(g, inputs):
    return [f"{x:x}{int(g[x]):x}" for x in range(N) if inputs[x]]


def old_filter(board):
    # AGL(3,2) inside each affine halfspace, grouped by its common linear part.
    charts = []
    maps = []
    for normal in range(1, 16):
        kernel = [x for x in range(16) if not (x & normal).bit_count() % 2]
        span = [0]
        for v in kernel:
            if v not in span:
                span += [x ^ v for x in span]
        off = next(x for x in range(16) if x not in kernel)
        charts.append((np.array(span), np.array(span) ^ off))
    for cols in product(range(1, 8), repeat=3):
        tab = [0]
        for v in cols:
            tab += [x ^ v for x in tab]
        if len(set(tab)) == 8:
            maps.append(tab)
    assert len(maps) == 168
    perms = np.array(maps)[:, None, :] ^ np.arange(8)[None, :, None]
    best, witness = 0, None
    for (nx, X), (ny, Y) in product(enumerate(charts, 1), repeat=2):
        blocks = {(a,b): board[np.ix_(X[a], Y[b])][np.arange(8), perms].sum(axis=2)
                  for a,b in product(range(2), repeat=2)}
        for (a,b), counts in blocks.items():
            missing = (counts == 0).sum(axis=1)
            shared = np.minimum(7, blocks[a^1,b^1].min(axis=1))
            lower = np.where(missing, 7-shared+4*missing, 0)
            j = int(lower.argmax())
            if int(lower[j]) > best:
                best = int(lower[j])
                witness = dict(input_normal=nx, input_bit=a, output_normal=ny, output_bit=b,
                               linear_table=maps[j], escape_lifts=int(missing[j]),
                               common_rank=int(shared[j]),
                               complementary_shift=int(blocks[a^1,b^1][j].argmin()))
    return best, witness


def branch_hyperplane_lower(family, first_mask):
    # Fixing the map on H leaves only distinct parallel shifts on H-complement.
    # The legacy parallel-lift bound sees these families one hyperplane at a time.
    r = eval_rank(first_mask)
    largest = 0
    for normal in range(1, 16):
        for parity in (0, 1):
            inputs = [x for x in range(16) if (normal & x).bit_count() % 2 == parity]
            h_mask = sum(1 << x for x in inputs)
            if first_mask & ~h_mask:
                continue
            _, sizes = np.unique(family[:, inputs], axis=0, return_counts=True)
            largest = max(largest, 7 - r + 4 * int(sizes.max()))
    return largest


def controls():
    results = {}
    for omitted, name, target in [(2, "frame70", 12), (1, "frame75", 7)]:
        board = np.zeros((16,16), dtype=bool)
        board[[0,1,2,4,8], omitted:] = True
        checks = [decide(board, c) for c in [target-1, target, 14, 18]]
        assert [c["accepted"] for c in checks] == [False, True, True, True]
        assert all(c["worst_second"] == target for c in checks[1:])
        results[name] = dict(omitted_outputs=list(range(omitted)), inputs=[0,1,2,4,8],
                             checks=checks)
    regression = json.loads((PACKAGE / "results/board70.json").read_text())
    board = read_mask(regression)
    legacy, legacy_witness = old_filter(board)
    maps, hits, order, boundaries = groups(board)
    signature = regression["positive"].split()
    row = np.zeros(16, dtype=np.uint8)
    for v in signature:
        x, y = divmod(int(v,16), 16)
        row[x] = y+1
    ids = np.all(np.where(hits, maps+1, 0) == row, axis=1)
    r = eval_rank(mask_of(row != 0))
    family = maps[ids]
    branch_legacy = branch_hyperplane_lower(family, mask_of(row != 0))
    assert legacy == 27 and branch_legacy == 11 and len(family) == 4 and r == 4
    branch = [classify_large(family, row != 0, r, c) for c in [13, 14, 17, 18]]
    assert [a["accepted"] for a in branch] == [False, True, True, True]
    assert all(a["minimum"] == 14 for a in branch[1:])
    whole = decide(board, 18)
    assert not whole["accepted"]
    empty = maps[~hits.any(axis=1)]
    empty_bound = classify_large(empty, np.zeros(16,dtype=bool), 0, 18)
    assert len(empty) == 1033 and empty_bound["kind"] == "incidence bound"
    results["regression70"] = dict(whole_board_old_hyperplane_lower=legacy,
                                   old_hyperplane_witness=legacy_witness,
                                   specified_branch_old_hyperplane_lower=branch_legacy,
                                   positive=signature,
                                   size=len(family), first_rank=r, branch_caps=[13,14,17,18],
                                   branch_results=branch, complete_board_cap18=whole,
                                   empty_fiber_cap18=empty_bound)
    # Measure the common subspace completely, and outside it measure all
    # outputs except x and x xor 1. The identity transcript realizes a full
    # same-direction family with respectively two or three free affine forms.
    for common, target in [(4,14), (2,18)]:
        board = np.ones((16,16), dtype=bool)
        for x in range(common,16):
            board[x,x] = board[x,x^1] = False
        low, high = (decide(board, c) for c in (target-1,target))
        assert not low["accepted"] and high["accepted"] and high["worst_second"] == target
        results["shear" + str(target)] = dict(first_full_inputs=list(range(common)),
            omissions_elsewhere=["y=x","y=x xor 1"], checks=[low, high])
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("board", nargs="?", help="input JSON file")
    parser.add_argument("--cap", type=int, help="second budget, default 81 minus first size")
    parser.add_argument("--controls", action="store_true", help="run bundled regression cases")
    args = parser.parse_args()
    if args.controls:
        if args.board or args.cap is not None:
            parser.error("--controls takes no board or cap")
        answer = controls()
    else:
        if not args.board:
            parser.error("supply a board file or --controls")
        try:
            board = read_mask(json.loads(Path(args.board).read_text()))
            answer = decide(board, 81-int(board.sum()) if args.cap is None else args.cap)
        except (OSError, ValueError) as err:
            parser.error(str(err))
    print(json.dumps(answer, indent=2))
