// Two images on the input circuit differ by the prescribed offset d.
// The input outside the entire first-batch hyperplane has an unrestricted image.
int unrestricted_pivot_bound(int hidden, Plane plane) {
    const int allowed = hidden & ~plane.points;
    const int t = weight(allowed);
    if (!t) return 0;

    // Four cells for every u, with 8 possible values of the unrestricted v.
    // Each of the three nontrivial cosets contributes four v labels at four
    // inputs, and the same distribution of u+v at four further inputs.
    vector<pair<int,int>> scores = {{8, 4*t}};
    int seen = plane.points;
    for (int x = 0; x < 16; ++x) {
        if ((seen >> x) & 1) continue;
        int coset = 0;
        for (int d = 0; d < 16; ++d)
            if ((plane.directions >> d) & 1) coset |= 1 << (x ^ d);
        seen |= coset;
        scores.push_back({t - weight(allowed & coset), 32});
    }
    sort(scores.rbegin(), scores.rend());
    int needed = 0, left = 7*8*t; // all four common signs were granted
    for (auto [incidence, available] : scores) {
        if (left <= 0) break;
        assert(incidence > 0);
        int take = min(available, (left + incidence - 1) / incidence);
        needed += take;
        left -= take * incidence;
    }
    assert(left <= 0);
    return max(32, needed); // eight lifts, each with four private dimensions
}

pair<int,int> circuit_pair_bound(int A, int B, Plane plane) {
    pair<int,int> best = {0, 0};
    for (int d = 1; d < 16; ++d) {
        if (!((plane.directions >> d) & 1)) continue;
        int hidden = 0;
        for (int x = 0; x < 16; ++x)
            if (((A >> x) & 1) && ((B >> (x ^ d)) & 1)) hidden |= 1 << x;
        int cost = unrestricted_pivot_bound(hidden, plane);
        if (cost > best.first) best = {cost, d};
    }
    return best;
}
