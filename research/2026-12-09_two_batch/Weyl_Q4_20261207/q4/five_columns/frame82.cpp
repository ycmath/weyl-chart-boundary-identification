// Integer certificate for all first batches contained in five affine-frame columns.
// Build: c++ -O2 -std=c++17 frame82.cpp -o frame82
// Run:   ./frame82 > frame82.tsv
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <numeric>
#include <vector>
using namespace std;

using Permutation = array<uint8_t, 16>;
int weight(int mask) { return __builtin_popcount((unsigned)mask); }

int image_mask(const Permutation& map, int mask) {
    int image = 0;
    for (; mask; mask &= mask - 1)
        image |= 1 << map[__builtin_ctz((unsigned)mask)];
    return image;
}

vector<Permutation> affine_group() {
    vector<Permutation> group;
    for (int a = 1; a < 16; ++a)
    for (int b = 1; b < 16; ++b) {
        if (b == a) continue;
        for (int c = 1; c < 16; ++c) {
            if (c == a || c == b || c == (a ^ b)) continue;
            const int span = 1 | (1 << a) | (1 << b) | (1 << c)
                | (1 << (a ^ b)) | (1 << (a ^ c)) | (1 << (b ^ c))
                | (1 << (a ^ b ^ c));
            for (int d = 1; d < 16; ++d) {
                if ((span >> d) & 1) continue;
                for (int offset = 0; offset < 16; ++offset) {
                    Permutation perm{};
                    for (int x = 0; x < 16; ++x)
                        perm[x] = offset ^ ((x & 1) ? a : 0) ^ ((x & 2) ? b : 0)
                            ^ ((x & 4) ? c : 0) ^ ((x & 8) ? d : 0);
                    group.push_back(perm);
                }
            }
        }
    }
    assert(group.size() == 322560);
    return group;
}

struct Plane { int points; int directions; };
vector<Plane> output_planes() {
    vector<Plane> planes;
    for (int W = 1; W < 65536; W += 2) {
        if (weight(W) != 4) continue;
        int sum = 0;
        for (int x = 0; x < 16; ++x) if ((W >> x) & 1) sum ^= x;
        if (sum != 0) continue;
        int seen = 0;
        for (int t = 0; t < 16; ++t) {
            if ((seen >> t) & 1) continue;
            int P = 0;
            for (int x = 0; x < 16; ++x) if ((W >> x) & 1) P |= 1 << (x ^ t);
            seen |= P;
            planes.push_back({P, W});
        }
    }
    assert(planes.size() == 140);
    return planes;
}

// In addition to the three granted signs, every graph needs eight hits. The
// fourth plane entry contributes n, and each marginal occurs at four inputs.
int incidence_bound(int A, int B, Plane plane) {
    array<int, 48> marginal{};
    int n = 0;
    for (int u = A & ~plane.points; u; u &= u - 1)
    for (int v = B & ~plane.points; v; v &= v - 1) {
        const int x = __builtin_ctz((unsigned)u), y = __builtin_ctz((unsigned)v);
        if ((plane.directions >> (x ^ y)) & 1) continue;
        ++n;
        ++marginal[x]; ++marginal[16 + y]; ++marginal[32 + (x ^ y)];
    }
    if (n == 0) return 0;
    sort(marginal.begin(), marginal.end(), greater<int>());
    int left = 7*n, needed = 1;
    for (int w : marginal) {
        if (left <= 0) break;
        assert(w > 0);
        const int used = min(4, (left + w - 1) / w);
        needed += used;
        left -= used*w;
    }
    assert(left <= 0);
    return needed;
}

#include "dependent_masks.hpp"

int main(int argc, char** argv) {
    const bool dependent = argc == 3 && string(argv[2]) == "dependent";
    ofstream witnesses;
    if (argc >= 2) {
        witnesses.open(argv[1]);
        assert(witnesses.good());
        witnesses << "A\tB\tplane\tneeded\tmass";
        if (dependent) witnesses << "\td";
        witnesses << "\n";
    }
    const auto group = affine_group();
    const auto planes = output_planes();
    array<vector<int>, 17> masks;
    for (int m = 0; m < 65536; ++m) masks[weight(m)].push_back(m);
    cout << "a\tb\tpair_bound\torbits\tlabelled_pairs\n";
    for (int a = 1; a <= 16; ++a) {
        vector<bool> seen_A(65536);
        vector<int> minimum(a+1, 256), orbit_count(a+1, 0);
        vector<uint64_t> mass(a+1, 0);
        for (int A : masks[a]) {
            if (seen_A[A]) continue;
            vector<int> stabilizer;
            for (int j = 0; j < int(group.size()); ++j) {
                const int image = image_mask(group[j], A);
                seen_A[image] = true;
                if (image == A) stabilizer.push_back(j);
            }
            for (int b = 1; b <= a; ++b) {
                vector<bool> seen_B(65536);
                for (int B : masks[b]) {
                    if (seen_B[B]) continue;
                    int common_stabilizer = 0;
                    for (int j : stabilizer) {
                        const int image = image_mask(group[j], B);
                        seen_B[image] = true;
                        common_stabilizer += (image == B);
                    }
                    mass[b] += group.size() / common_stabilizer;
                    ++orbit_count[b];
                    int highest = 0, maximizing_plane = 0, chosen_offset = 0;
                    for (auto plane : planes) {
                        auto bound = dependent ? circuit_pair_bound(A, B, plane)
                                               : make_pair(incidence_bound(A, B, plane), 0);
                        if (bound.first > highest) {
                            highest = bound.first;
                            maximizing_plane = plane.points;
                            chosen_offset = bound.second;
                        }
                        if (highest >= minimum[b]) break;
                    }
                    minimum[b] = min(minimum[b], highest);
                    if (argc >= 2) {
                        witnesses << A << '\t' << B << '\t' << maximizing_plane
                        << '\t' << highest << '\t' << group.size() / common_stabilizer;
                        if (dependent) witnesses << '\t' << chosen_offset;
                        witnesses << '\n';
                    }
                }
            }
        }
        for (int b = 1; b <= a; ++b) {
            assert(mass[b] == uint64_t(masks[a].size()) * masks[b].size());
            cout << a << '\t' << b << '\t' << minimum[b] << '\t' << orbit_count[b]
                 << '\t' << mass[b] << '\n';
        }
    }
}
