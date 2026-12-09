"""four-bit signed affine graphs, exact decision for a terminal budget <=17.

classify expects ALL maps of a first-response fiber and its occupied inputs.
For accepted families it returns the minimum and an explicit second batch.
"""
from itertools import combinations


def rank(rows):
    pivots = {}
    for v in rows:
        while v:
            k = v.bit_length()
            if k not in pivots:
                pivots[k] = v
                break
            v ^= pivots[k]
    return len(pivots)


def feature(x):
    return 1 | (x << 1) | sum((((x >> i) & (x >> j) & 1) << (5 + k))
                               for k, (i,j) in enumerate(combinations(range(4),2)))


FEATURE = tuple(map(feature,range(16)))


def erank(xs):
    return rank(FEATURE[x] for x in xs)


def take(xs, start=()):
    """Greedily extend the evaluations at start without duplicate addresses."""
    chosen = list(start)
    r = erank(chosen)
    additional = []
    for x in xs:
        if erank(chosen + [x]) != r:
            chosen.append(x)
            additional.append(x)
            r += 1
    return additional


def weighted_policy(maps, hits):
    known = set(hits)
    outputs = [{g[x] for g in maps} for x in range(16)]
    order = sorted(range(16), key=lambda x: 0 if x in known else len(outputs[x]))
    return sorted((x,y) for x in take(order) if x not in known for y in outputs[x])


def pair_plane_data(f,g):
    common = tuple(x for x in range(16) if f[x] == g[x])
    if len(common) != 4:
        raise ValueError("expected a two-plane of agreement")
    direction = {x ^ common[0] for x in common}
    covered = set(common)
    cosets = []
    for x in range(16):
        if x in covered:
            continue
        coset = tuple(sorted(x ^ d for d in direction))
        covered.update(coset)
        cosets.append(coset)
    return common, cosets


def bridge_policy(maps,hits,ia,ib):
    a,b = maps[ia],maps[ib]
    common, cosets = pair_plane_data(a,b)
    policies = []
    for m,g in enumerate(maps):
        if m == ia or m == ib:
            continue
        if any(g[x]!=a[x] for x in common):
            return None
        origins = [i for i,C in enumerate(cosets) if all(g[x] == a[x] for x in C)]
        destinations = [j for j,C in enumerate(cosets) if all(g[x] == b[x] for x in C)]
        if len(origins) != 1 or len(destinations) != 1 or origins[0]==destinations[0]:
            return None
        policies.append((g,origins[0],destinations[0]))
    from_a = {i for g,i,j in policies}
    from_b = {j for g,i,j in policies}
    if len(from_a)>2 or len(from_b)>2:
        return None
    out = {(x,a[x]) for x in common if x not in hits}
    for pivot,indices in ((a,from_a),(b,from_b)):
        for i in range(3):
            if len(indices)<2:
                indices.add(i)
        for i,C in enumerate(cosets):
            for x in C[:3 if i in indices else 1]:
                out.add((x,pivot[x]))
    for g,i,j in policies:
        x = cosets[3-i-j][0]
        out.add((x,g[x]))
    return sorted(out)


def classify(maps,hits,budget=17):
    if not 0<=budget<=17:
        raise ValueError("terminal budget must be between zero and seventeen")
    if not maps:
        raise ValueError("empty first fiber")
    hits = set(hits)
    r = erank(hits)
    def result(reason, cost=None, policy=None):
        feasible = cost is not None and cost<=budget
        outcome = dict(accepted=feasible, kind=reason)
        if cost is not None:
            outcome["minimum"]=cost
        if feasible:
            if policy is None:
                policy = weighted_policy(maps,hits)
            if len(policy)!=cost:
                raise AssertionError((reason,cost,len(policy)))
            outcome["second"]=policy
        return outcome
    if len(maps)==1:
        return result("one",11-r)
    low_pair=None
    for i,j in combinations(range(len(maps)),2):
        common = [x for x in range(16) if maps[i][x]==maps[j][x]]
        lower = 22-erank(common)-r
        if len(maps)==2:
            return result("pair",lower)
        if lower>budget:
            return result("pair exceeds budget")
        if len(common)==4:
            low_pair=(i,j)
    if low_pair is not None:
        policy=bridge_policy(maps,hits,*low_pair)
        if policy is None:
            return result("nonbridge or incompatible bridge indices")
        return result("plane pair with bridges",16+len(maps)-r,policy)
    # All pairwise agreement sets are hyperplanes.
    f=maps[0]
    common=[x for x in range(16) if all(g[x]==f[x] for g in maps)]
    c=erank(common)
    if len(common)==8:
        return result("common hyperplane",7-r+4*len(maps))
    diffs = {g[x]^f[x] for g in maps for x in range(16)}-{0}
    if len(diffs)!=1 or any(len({g[x] for g in maps}) not in (1,2) for x in range(16)):
        raise ValueError("inconsistent rank-one family")
    # Closure follows from being a full fiber, but check it explicitly.
    masks=[sum((g[x]!=f[x])<<x for x in range(16)) for g in maps]
    if len(masks)!=1<<rank(masks):
        raise ValueError("common-output family is not a full first fiber")
    return result("common-output shear space",22-c-r)
