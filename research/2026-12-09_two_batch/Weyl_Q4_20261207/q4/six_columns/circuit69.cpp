// Exact top-two-column obstruction for six-column first batches at p=69.
// Build with g++ -O3 -std=c++20 circuit69.cpp -o circuit69 ; run ./circuit69
#include "affine_masks.hpp"

bool witnesses(Mask a, Mask b, Relation &ordinary, Relation &parallel) {
    ordinary.fill(full);
    parallel.fill(full);
    for (int w = 1; w < 16; ++w) {
        Mask overlap = a & translated[w][b];
        if (weight(overlap) >= 3) return true;
        if (weight(overlap) != 2) continue;
        Mask plane = overlap | translated[w][overlap];
        for (Mask m = Mask(~plane); m; m &= m-1) {
            int y = first(m);
            // y,z outside plane can both be common misses exactly when their
            // difference equals w for parallel input pairs, otherwise when it
            // is independent of w, i.e. is neither zero nor w.
            ordinary[y] &= Mask(plane | one(y) | one(y ^ w));
            parallel[y] &= Mask(~one(y ^ w));
        }
    }
    return false;
}

int residual_capacity(int circuit, int b, int needed, const Relation &ordinary,
                      const Relation &parallel) {
    std::array<int,4> cap;
    for (int j = 0; j < 4; ++j) cap[j] = j < circuit-2 ? b : 2;
    Mask pool = full, old;
    do {
        old = pool;
        for (Mask m = pool; m; m &= m-1) {
            int y = first(m);
            bool possible = false;
            for (int slot = 0; slot < 4; ++slot) {
                int room = std::min(cap[slot], weight(pool));
                for (int j = 0; j < 4; ++j) {
                    if (j == slot) continue;
                    bool same_difference = circuit == 4 && j < 2 && slot < 2;
                    Mask permitted = (same_difference ? parallel : ordinary)[y];
                    room += std::min(cap[j], weight(Mask(pool & permitted)));
                }
                if (room >= needed) { possible = true; break; }
            }
            if (!possible) pool &= ~one(y);
        }
    } while (old != pool);
    int total = 0;
    for (int c : cap) total += std::min(c, weight(pool));
    return total;
}

bool check(int circuit, const std::vector<Mask> &reps) {
    int considered = 0, no_triple = 0, survivors = 0;
    for (Mask a : reps) {
        for (int b = 0; b < 65536; ++b) {
            int x = weight(a), y = weight(b), needed = 27-x-y;
            if (y > x || needed < 0 || needed > (circuit-2)*y + (6-circuit)*2) continue;
            ++considered;
            Relation ordinary, parallel;
            if (witnesses(a, Mask(b), ordinary, parallel)) continue;
            ++no_triple;
            if(circuit==4)std::cout << "exceptional_masks_decimal " << a << " " << b << "\n";
            if (residual_capacity(circuit, y, needed, ordinary, parallel) >= needed)
                ++survivors;
        }
    }
    std::cout << "circuit " << circuit << " candidate_pairs " << considered
              << " without_three_aligned " << no_triple << " surviving_pairs " << survivors << '\n';
    return survivors == 0;
}

int main() {
    for (int w = 0; w < 16; ++w)
        for (int m = 1; m < 65536; ++m)
            translated[w][m] = translated[w][m & (m-1)] | one(first(Mask(m)) ^ w);
    auto reps = affine_representatives();
    std::cout << "output_subset_orbits " << reps.size() << '\n';
    bool ok4 = check(4, reps), ok6 = check(6, reps);
    return ok4 && ok6 ? 0 : 1;
}
