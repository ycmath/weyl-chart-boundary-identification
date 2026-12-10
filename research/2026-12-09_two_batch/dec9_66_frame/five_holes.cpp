#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <vector>

using Triple = std::array<int, 3>;
using Masks = std::vector<Triple>;

// A forbidden triple of bitmasks gives the four possible outputs on each of
// the three other input positions. A tail transcript survives if, on each
// position, its chosen output is absent from that position's bitmask.
void add_translates(Masks& witnesses, const std::vector<int>& target,
                    const std::vector<int>& kernel, const Triple& differences) {
    for (int u : kernel) {
        for (int v : kernel) {
            if (!u || !v || u == v) continue;
            for (int w : kernel) {
                if (!w || w == u || w == v || w == (u ^ v)) continue;
                Triple forbidden{};
                for (int j = 0; j < 3; ++j) {
                    int d = differences[j];
                    int delta = ((d & 1) ? u : 0) ^ ((d & 2) ? v : 0)
                              ^ ((d & 4) ? w : 0);
                    for (int t : target) forbidden[j] |= 1 << (t ^ delta);
                }
                witnesses.push_back(forbidden);
            }
        }
    }
}

Masks make_witnesses(const std::vector<int>& holes, const Triple& differences) {
    Masks witnesses;
    for (unsigned normal = 1; normal < 16; ++normal) {
        std::vector<int> kernel;
        for (unsigned y = 0; y < 16; ++y) {
            if (std::popcount(normal & y) % 2 == 0) kernel.push_back(y);
        }
        for (int side = 0; side < 2; ++side) {
            std::vector<int> inside;
            for (unsigned y : holes) {
                if (std::popcount(normal & y) % 2 == side) inside.push_back(y);
            }
            for (unsigned mask = 0; mask < (1u << inside.size()); ++mask) {
                if (std::popcount(mask) != 4) continue;
                std::vector<int> target;
                for (unsigned i = 0; i < inside.size(); ++i) {
                    if ((mask >> i) & 1) target.push_back(inside[i]);
                }
                add_translates(witnesses, target, kernel, differences);
            }
        }
    }
    std::sort(witnesses.begin(), witnesses.end());
    witnesses.erase(std::unique(witnesses.begin(), witnesses.end()),
                    witnesses.end());
    return witnesses;
}

int count_failures(const Masks& witnesses) {
    int failures = 0;
    for (int a = 0; a < 16; ++a) {
        for (int b = 0; b < 16; ++b) {
            for (int c = 0; c < 16; ++c) {
                bool success = std::any_of(witnesses.begin(), witnesses.end(),
                    [=](const Triple& f) {
                        return ((f[0] >> a) & 1) == 0 && ((f[1] >> b) & 1) == 0
                            && ((f[2] >> c) & 1) == 0;
                    });
                if (!success) ++failures;
            }
        }
    }
    return failures;
}

int main() {
    for (const auto& holes : std::vector<std::vector<int>>{
             {0,1,2,3,4}, {0,1,2,4,8}}) {
        for (const auto& d : std::vector<Triple>{
                 {1,1,1}, {1,1,2}, {1,2,3}, {1,2,4}}) {
            const auto witnesses = make_witnesses(holes, d);
            int failures = count_failures(witnesses);
            std::cout << "holes " << holes.size() << " repr " << holes.back()
                      << " " << d[0] << d[1] << d[2] << " " << witnesses.size()
                      << " failed " << failures << '\n';
            if (failures) return 1;
        }
    }
}
