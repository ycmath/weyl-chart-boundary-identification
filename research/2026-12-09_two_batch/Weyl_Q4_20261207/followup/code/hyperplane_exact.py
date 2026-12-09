"""Exact minimax and fixed-set verification for q=2, k=1."""
from functools import lru_cache
import json

def parity(z):
    return z.bit_count() % 2


def all_oracles():
    graphs = []
    for a in (1, 2, 3):
        ca = 1 if a != 1 else 2
        for b in (1, 2, 3):
            cb = 1 if b != 1 else 2
            for offset in (0, 1):
                phases = []
                for p in range(64):
                    pos, neg = 0, 0
                    for bit in range(16):
                        u, x = divmod(bit, 4)
                        t, v, w = parity(a & u), parity(ca & u), parity(cb & x)
                        if t != (parity(b & x) ^ offset):
                            continue
                        ev = 1 | t << 1 | v << 2 | w << 3 | (t*v) << 4 | (t*w) << 5
                        sign = parity(ev & p) ^ (v*w)
                        if sign:
                            neg |= 1 << bit
                        else:
                            pos |= 1 << bit
                    phases.append((pos, neg))
                assert len(set(phases)) == 64
                graphs.append(phases)
    assert len(set(p[0] | p[1] for g in graphs for p in g)) == 18
    return graphs


def one_batch(graphs):
    blockers = set()
    for g in graphs:
        origin = g[0][0]
        for pos,neg in g[1:]:
            blockers.add(origin ^ pos)
    blocks = sorted(blockers, key=int.bit_count)
    # Each difference of two phases on any same support must be hit.
    # Affine phase differences are included, so these hits span each support.
    counts, first = [0]*17, {}
    every_chart = [phase for group in graphs for phase in group]
    for mask in range(1 << 16):
        passes_blocks = all(mask & block for block in blocks)
        # Independent full signed-chart separation test, including cross-support pairs.
        signatures = set()
        for pos, neg in every_chart:
            key = (pos & mask, neg & mask)
            if key in signatures:
                break
            signatures.add(key)
        passes_direct = len(signatures) == len(every_chart)
        assert passes_blocks == passes_direct
        if passes_blocks:
            h = mask.bit_count()
            counts[h] += 1
            first.setdefault(h, mask)
    opt = next(i for i,c in enumerate(counts) if c)
    for h,mask in first.items():
        signatures = {(pos & mask, neg & mask) for g in graphs for pos,neg in g}
        assert len(signatures) == sum(map(len,graphs))
    return {"optimum":opt,"counts_by_size":counts,"witness_mask":hex(first[opt]),
            "distinct_phase_difference_masks":len(blockers),"masks_checked_by_two_methods":1 << 16}


def adaptive(graphs):
    oracles = [oracle for group in graphs for oracle in group]
    outcomes = []
    for point in range(16):
        triple = [0, 0, 0]
        for index, (pos, neg) in enumerate(oracles):
            response = 1 if (pos>>point)&1 else 2 if (neg>>point)&1 else 0
            triple[response] |= 1 << index
        outcomes.append(tuple(triple))
    group_masks = [((1<<64)-1) << (i*64) for i in range(18)]

    @lru_cache(None)
    def wins(mask, remaining):
        if mask.bit_count() <= 1: return True
        if mask.bit_count() > 3**remaining: return False
        if any((mask & group).bit_count() > 2**remaining for group in group_masks):
            return False
        opts = []
        for point, triple in enumerate(outcomes):
            parts = tuple(sorted((mask & bs for bs in triple), key=int.bit_count, reverse=True))
            largest = parts[0].bit_count()
            if parts[0] != mask and largest <= 3**(remaining-1):
                opts.append((largest,point,parts))
        for _,_,parts in sorted(opts):
            if all(wins(part, remaining-1) for part in parts):
                return True
        return False

    initial = (1<<len(oracles))-1
    records = {}
    for depth in range(7,17):
        yes = wins(initial,depth)
        records[depth] = yes
        if yes: break
    return {"optimum":depth,"depth_feasibility":records,"memo_states":wins.cache_info().currsize}


if __name__ == "__main__":
    graphs = all_oracles()
    print(json.dumps({"q":2,"k":1,"supports":len(graphs),"candidates":sum(map(len,graphs)),
                      "fixed":one_batch(graphs),"adaptive":adaptive(graphs)}, indent=2))
