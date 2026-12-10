#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using Map = std::array<int,16>;
int quotient_rank(int mask, int direction) {
    int basis[5] = {};
    basis[31 - __builtin_clz(unsigned(direction))] = direction;
    int result = 0;
    for (int x = 0; x < 16; ++x) if (mask & (1 << x)) {
        int value = 16 | x;
        while (value) {
            int lead = 31 - __builtin_clz(unsigned(value));
            if (basis[lead]) value ^= basis[lead];
            else { basis[lead] = value; ++result; break; }
        }
    }
    return result;
}
int main() {
    int row[16];
    for (int &mask : row) if (!(std::cin >> mask) || mask < 0 || mask >= 65536) return 2;
    int p = 0;
    for (int m : row) p += __builtin_popcount(unsigned(m));
    std::vector<Map> maps(16);
    for (int b = 0; b < 16; ++b) maps[b][0] = b;
    for (int width = 1; width < 16; width *= 2) {
        std::vector<Map> next;
        for (const Map &g : maps) for (int y = 0; y < 16; ++y) {
            bool used = false;
            for (int x = 0; x < width; ++x) used |= g[x] == y;
            if (used) continue;
            Map f = g;
            for (int x = 0; x < width; ++x) f[width+x] = g[x] ^ g[0] ^ y;
            next.push_back(f);
        }
        maps.swap(next);
    }
    int minimum = 17;
    for (const Map &g : maps) {
        int hits = 0;
        for (int x = 0; x < 16; ++x) hits += (row[x] >> g[x]) & 1;
        minimum = std::min(minimum,hits);
    }
    // Every minimum-hit transcript is inclusion-minimal.
    // The adversarial final support is unknown, so each fiber uses its minimum excess.
    struct Fiber { int excess = 256; int size = 0; };
    std::map<std::array<int,16>,Fiber> fibers;
    std::array<int,16> witness {};
    for (const Map &g : maps) {
        std::array<int,16> sig {};
        int hits = 0;
        for (int x = 0; x < 16; ++x) if ((row[x] >> g[x]) & 1) { ++hits; sig[x] = g[x]+1; }
        if (hits != minimum) continue;
        int inverse[16], masks[16] = {};
        for (int x = 0; x < 16; ++x) inverse[g[x]] = x;
        for (int x = 0; x < 16; ++x) for (int y = 0; y < 16; ++y)
            if (y != g[x] && ((row[x] >> y) & 1)) masks[y^g[x]] |= 1 << x;
        int rank_sum = 0;
        for (int v = 1; v < 16; ++v) rank_sum += quotient_rank(masks[v],inverse[g[0]^v]);
        Fiber &fiber = fibers[sig];
        fiber.excess = std::min(fiber.excess,p-minimum-rank_sum);
        ++fiber.size;
    }
    int extra = -1, fiber_size = 0;
    std::map<int,int> histogram;
    for (const auto &[signature,fiber] : fibers) {
        ++histogram[fiber.excess];
        if (fiber.excess > extra) { extra=fiber.excess; witness=signature; fiber_size=fiber.size; }
    }
    std::cout << "{\"first\":" << p << ",\"min_first_hits\":" << minimum
              << ",\"minimum_hit_fibers\":" << fibers.size()
              << ",\"adaptive_lower\":" << 71+extra << ",\"witness_fiber_size\":" << fiber_size
              << ",\"witness_signature\":[";
    for (int i=0;i<16;++i) { if (i) std::cout << ","; std::cout << witness[i]; }
    std::cout << "],\"excess_histogram\":{";
    bool first=true;
    for (auto [e,n] : histogram) { if (!first) std::cout << ","; first=false; std::cout << "\""<<e<<"\":"<<n; }
    std::cout << "}}\n";
}
