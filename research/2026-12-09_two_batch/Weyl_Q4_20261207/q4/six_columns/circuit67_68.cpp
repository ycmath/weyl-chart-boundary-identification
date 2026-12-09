// Exact enumeration on the six-circuit at first-batch sizes 67 and 68.
// Uses libstdc++'s bitset set-bit iteration. Compile using g++ -O3 -std=c++20.
#include "affine_masks.hpp"
#include <bitset>
#include <memory>
#include <cstdlib>

using Subsets = std::bitset<65536>;
std::array<Subsets,17> masks_by_size;
std::array<std::unique_ptr<Subsets>,65536> neighbor_cache;
std::array<Mask,6> holes;
std::array<long long,6> calls;
int opening;
unsigned long long survivors, uncovered;
int quad_xor[65536];
Mask opposite_half[65536];

const Subsets &admissible_next(Mask a) {
    if (neighbor_cache[a]) return *neighbor_cache[a];
    auto valid = std::make_unique<Subsets>();
    for (int b = 0; b < 65536; ++b) {
        if (weight(b) > weight(a)) continue;
        bool ok = true;
        for (int w = 1; w < 16; ++w) {
            if (weight(Mask(a & translated[w][b])) >= 3) { ok = false; break; }
        }
        if (ok) valid->set(b);
    }
    neighbor_cache[a] = std::move(valid);
    return *neighbor_cache[a];
}

bool new_cycle(int last) {
    for (int i = 0; i < last; ++i) for (int j = i+1; j < last; ++j) {
        Mask a = holes[i] & holes[j], b = holes[i] & holes[last], c = holes[j] & holes[last];
        // Hall's test for distinct representatives of three intersections.
        if (a && b && c && weight(a|b) >= 2 && weight(a|c) >= 2 &&
            weight(b|c) >= 2 && weight(a|b|c) >= 3) return true;
    }
    return false;
}

void prepare_quadruples() {
    for (int m = 0; m < 65536; ++m) {
        if (weight(m) != 4) continue;
        int w = 0;
        for (Mask z = m; z; z &= z-1) w ^= first(z);
        if (w == 0) continue;
        // These four targets are an affine basis of a unique hyperplane.
        quad_xor[m] = w;
        for (int ell = 1; ell < 16; ++ell) {
            Mask side = 0;
            for (int y = 0; y < 16; ++y)
                if (std::popcount(unsigned(ell & (y ^ first(m)))) % 2) side |= one(y);
            if (!(m & side)) { opposite_half[m] = side; break; }
        }
    }
}

bool common_extension(const std::array<int,4> &other, int t, Mask targets,
                      int relaxed_slot, int i, int j) {
    if (t == 4) {
        Mask side = opposite_half[targets];
        int w = quad_xor[targets];
        return weight(Mask(side & holes[i] & translated[w][holes[j]])) >= 2;
    }
    Mask admitted = t == relaxed_slot ? full : holes[other[t]];
    for (Mask m = admitted & ~targets; m; m &= m-1)
        if (common_extension(other, t+1, targets | one(first(m)), relaxed_slot, i, j))
            return true;
    return false;
}

bool has_hyperplane_pair() {
    for (int i = 0; i < 6; ++i) for (int j = i+1; j < 6; ++j) {
        std::array<int,4> other;
        int pos = 0;
        for (int k = 0; k < 6; ++k) if (k != i && k != j) other[pos++] = k;
        if (opening == 67) {
            if (common_extension(other, 0, 0, -1, i, j)) return true;
        } else {
            for (int relaxed = 0; relaxed < 4; ++relaxed)
                if (common_extension(other, 0, 0, relaxed, i, j)) return true;
        }
    }
    return false;
}

void search(int index, int remaining, const Subsets &available) {
    ++calls[index];
    int count = 6-index;
    int low = (remaining+count-1)/count, high = std::min(remaining, weight(holes[index-1]));
    Subsets options;
    for (int n = low; n <= high; ++n) options |= masks_by_size[n];
    options &= available;
    for (std::size_t b = options._Find_first(); b < options.size(); b = options._Find_next(b)) {
        // The first mask was put in an affine orbit representative, so it must
        // not be used to break ties among masks of the same cardinality.
        if (index >= 2 && weight(b) == weight(holes[index-1]) && b > holes[index-1]) continue;
        holes[index] = Mask(b);
        if (new_cycle(index)) continue;
        if (index == 5) {
            ++survivors;
            if (!has_hyperplane_pair()) ++uncovered;
        } else {
            search(index+1, remaining-weight(b), available & admissible_next(b));
        }
    }
}

int main() {
    for (int w = 0; w < 16; ++w) for (int m = 1; m < 65536; ++m)
        translated[w][m] = translated[w][m & (m-1)] | one(first(Mask(m)) ^ w);
    for (int m = 0; m < 65536; ++m) masks_by_size[weight(m)].set(m);
    prepare_quadruples();
    auto reps = affine_representatives();
    bool passed = true;
    for (int p : {67,68}) {
        opening = p;
        calls.fill(0);
        survivors = uncovered = 0;
        for (Mask a : reps) {
            if (6*weight(a) < 96-p) continue;
            holes[0] = a;
            search(1, 96-p-weight(a), admissible_next(a));
        }
        std::cout << "opening " << p << " nodes_by_prefix";
        for (int i = 1; i < 6; ++i) std::cout << " " << calls[i];
        std::cout << " no_triple_or_cycle " << survivors << " uncovered " << uncovered << std::endl;
        if (uncovered) passed = false;
    }
    return passed ? 0 : 1;
}
