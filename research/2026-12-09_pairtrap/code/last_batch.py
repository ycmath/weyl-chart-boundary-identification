"""Safe last-batch certificates for quadratic signs on affine bijection graphs.

A prefix is represented by its nonzero input set. Every support is assumed to
allow every quadratic phase consistent with those observations. A lower bound
alone never produces an acceptance: accept includes a verified common mask.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations


def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot in pivots:
                row ^= pivots[pivot]
            else:
                pivots[pivot] = row
                break
    return len(pivots)


@lru_cache(None)
def features(q):
    rows = []
    for x in range(1 << q):
        values = [1] + [(x >> i) & 1 for i in range(q)]
        values += [((x >> i) & (x >> j)) & 1
                   for i, j in combinations(range(q), 2)]
        rows.append(sum(value << bit for bit, value in enumerate(values)))
    return tuple(rows)


def dimension(q):
    return 1 + q + q * (q - 1) // 2


def evaluation_rank(inputs, q=4):
    rows = features(q)
    return binary_rank(rows[x] for x in inputs)


def validate(graphs, known):
    graphs = tuple(dict.fromkeys(tuple(g) for g in graphs))
    if not graphs:
        raise ValueError('A nonempty candidate family is required.')
    size = len(graphs[0])
    q = size.bit_length() - 1
    if size != 1 << q or q < 2:
        raise ValueError('Graph domain must be F_2^q with q >= 2.')
    known = frozenset(known)
    if any(x < 0 or x >= size for x in known):
        raise ValueError('Invalid observed input.')
    for g in graphs:
        if len(g) != size or set(g) != set(range(size)):
            raise ValueError('Each graph must be a permutation of F_2^q.')
        offset = g[0]
        columns = [offset ^ g[1 << i] for i in range(q)]
        for x in range(size):
            expected = offset
            for i, column in enumerate(columns):
                if x >> i & 1:
                    expected ^= column
            if g[x] != expected:
                raise ValueError('Each candidate must be affine.')
        if any(g[x] != graphs[0][x] for x in known):
            raise ValueError('Candidates disagree at a known nonzero input.')
    return graphs, known, q


def complete_rank(known, allowed, q):
    observed = set(known)
    rank = evaluation_rank(observed, q)
    added = []
    for x in allowed:
        new_rank = evaluation_rank(observed | {x}, q)
        if new_rank > rank:
            observed.add(x)
            added.append(x)
            rank = new_rank
    return added


def final_ranks(graphs, known, query):
    graphs, known, q = validate(graphs, known)
    query = set(map(tuple, query))
    return [evaluation_rank(known | {x for x in range(1 << q)
                                    if (x, g[x]) in query}, q)
            for g in graphs]


def pair_completion(g, h, known):
    graphs, known, q = validate((g, h), known)
    if len(graphs) != 2:
        raise ValueError('Two distinct supports are required.')
    g, h = graphs
    common = [x for x in range(1 << q) if g[x] == h[x]]
    r = evaluation_rank(known, q)
    c = evaluation_rank(common, q)
    shared = complete_rank(known, common, q)
    read = known | set(shared)
    query = [(x, g[x]) for x in shared]
    for graph in graphs:
        query += [(x, graph[x]) for x in complete_rank(read, range(1 << q), q)]
    cost = 2 * dimension(q) - r - c
    assert len(query) == len(set(query)) == cost
    assert final_ranks(graphs, known, query) == [dimension(q)] * 2
    return cost, query


def hyperplane_clusters(graphs, known):
    """Enumerate same-restriction clusters, not just same image hyperplanes.

For q=4 this uses 30 hyperplanes and at most 240 entries per candidate.
Each returned cost is a lower bound for the entire candidate family.
"""
    graphs, known, q = validate(graphs, known)
    r = evaluation_rank(known, q)
    certificates = []
    for normal in range(1, 1 << q):
        for constant in (0, 1):
            hyperplane = tuple(x for x in range(1 << q)
                               if ((normal & x).bit_count() & 1) == constant)
            if not known <= set(hyperplane):
                continue
            groups = defaultdict(list)
            for i, graph in enumerate(graphs):
                groups[tuple(graph[x] for x in hyperplane)].append(i)
            for restriction, ids in groups.items():
                if len(ids) >= 2:
                    certificates.append(dict(normal=normal, constant=constant,
                        hyperplane=list(hyperplane), restriction=list(restriction),
                        candidate_ids=ids,
                        lower_bound=q * len(ids) + dimension(q - 1) - r))
    return certificates


def extension_completion(graphs, known, hyperplane):
    graphs, known, q = validate(graphs, known)
    hyperplane = frozenset(hyperplane)
    if len(hyperplane) != 1 << (q - 1) or not known <= hyperplane:
        raise ValueError('Invalid common hyperplane or prefix.')
    base = min(hyperplane)
    if binary_rank(x ^ base for x in hyperplane) != q - 1:
        raise ValueError('The common set must be an affine hyperplane.')
    if any(g[x] != graphs[0][x] for g in graphs for x in hyperplane):
        raise ValueError('Candidates do not have the same restriction.')
    shared = complete_rank(known, sorted(hyperplane), q)
    read = known | set(shared)
    outside = [x for x in range(1 << q) if x not in hyperplane]
    private = complete_rank(read, outside, q)
    assert len(private) == q
    query = [(x, graphs[0][x]) for x in shared]
    query += [(x, g[x]) for g in graphs for x in private]
    cost = q * len(graphs) + dimension(q - 1) - evaluation_rank(known, q)
    assert len(query) == len(set(query)) == cost
    assert final_ranks(graphs, known, query) == [dimension(q)] * len(graphs)
    return cost, query


def screen_family(graphs, known, budget):
    """Return reject, accept with a common mask, or undetermined.

The cluster theorem is exact when the whole family shares a restriction.
For a proper subcluster it is only a lower bound. Passing lower bounds does
not certify feasibility; a general family may require a separate search.
"""
    graphs, known, q = validate(graphs, known)
    if budget < 0:
        raise ValueError('Budget must be nonnegative.')
    r = evaluation_rank(known, q)
    lower = dimension(q) - r
    exact = None
    query = None
    clusters = []
    if len(graphs) == 1:
        query = [(x, graphs[0][x]) for x in complete_rank(known, range(1 << q), q)]
        exact = len(query)
    elif len(graphs) == 2:
        exact, query = pair_completion(*graphs, known)
    else:
        lower = max(lower, 3 * q)
        clusters = hyperplane_clusters(graphs, known)
        for cluster in clusters:
            lower = max(lower, cluster['lower_bound'])
            if len(cluster['candidate_ids']) == len(graphs):
                exact, query = extension_completion(graphs, known, cluster['hyperplane'])
                break
    if exact is not None:
        lower = exact
    decision = ('reject' if lower > budget else
                'accept' if exact is not None else 'undetermined')
    if decision == 'accept':
        assert query is not None and len(query) <= budget
        assert final_ranks(graphs, known, query) == [dimension(q)] * len(graphs)
    return dict(decision=decision, support_count=len(graphs), prefix_rank=r,
                budget=budget, lower_bound=lower, exact_cost=exact,
                optimal_mask=query, cluster_certificates=clusters)
