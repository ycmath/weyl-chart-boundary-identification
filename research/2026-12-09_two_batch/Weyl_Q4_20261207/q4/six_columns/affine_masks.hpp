#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = std::uint16_t;
using Relation = std::array<Mask, 16>;
constexpr Mask full = UINT16_MAX;
int weight(Mask m) { return std::popcount(m); }
int first(Mask m) { return std::countr_zero(m); }
Mask one(int i) { return Mask(1u << i); }
Mask translated[16][65536];

std::vector<Mask> affine_representatives() {
    // Translation by 1, adjacent coordinate permutations, and one elementary
    // column addition generate the full affine group.
    std::array<std::array<int, 16>, 5> gens;
    for (int x = 0; x < 16; ++x) {
        for (int j = 0; j < 3; ++j) {
            int swap = ((x >> j) ^ (x >> (j+1))) & 1;
            gens[j][x] = x ^ (swap << j) ^ (swap << (j+1));
        }
        gens[3][x] = x ^ ((x & 1) << 1);
        gens[4][x] = x ^ 1;
    }
    std::vector<bool> seen(65536, false);
    std::vector<Mask> reps;
    for (int s = 0; s < 65536; ++s) {
        if (seen[s]) continue;
        reps.push_back(s);
        std::vector<Mask> bfs{Mask(s)};
        seen[s] = true;
        for (std::size_t k = 0; k < bfs.size(); ++k) {
            for (const auto &g : gens) {
                Mask out = 0;
                for (Mask m = bfs[k]; m; m &= m-1) out |= one(g[first(m)]);
                if (!seen[out]) { seen[out] = true; bfs.push_back(out); }
            }
        }
    }
    return reps;
}

