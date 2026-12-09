// Integer proof search on seven finite domains. Input is written by endpoint_lower32.py.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <tuple>
#include <vector>

using Mask = std::uint64_t;
using Domain = std::vector<Mask>;
using Domains = std::array<Domain, 7>;

int bit_count(Mask x) { return __builtin_popcountll(x); }

struct Requirement {
    Mask previous;
    Mask choices;
    bool operator==(const Requirement &other) const {
        return previous == other.previous && choices == other.choices;
    }
};

struct Receipt {
    std::array<std::uint64_t, 8> nodes{};
    std::uint64_t leaves = 0;
};

std::array<int, 7> choose_order(const Domains &domains) {
    std::array<int, 7> order{};
    int used = 0;
    for (int next = 0; next < 7; ++next) {
        int winner = -1;
        std::uint64_t winner_num = 0, winner_den = 1;
        for (int i = 0; i < 7; ++i) {
            if (used & (1 << i)) continue;
            int completed = 0;
            for (int j = 0; j < next; ++j) {
                const int sum = (order[j]+1) ^ (i+1);
                if (sum && (used & (1 << (sum-1)))) ++completed;
            }
            // Favor small domains and early completion of additive triples.
            const std::uint64_t num = std::uint64_t(1) << (2*completed);
            const std::uint64_t den = domains[i].size();
            if (winner == -1 || num*winner_den > winner_num*den) {
                winner = i;
                winner_num = num;
                winner_den = den;
            }
        }
        order[next] = winner;
        used |= 1 << winner;
    }
    return order;
}

struct Search {
    Domains domains;
    std::array<Mask, 7> all_choices{};
    std::array<std::vector<Requirement>, 7> conditions;
    bool satisfiable_prefix = true;

    Search(const Domains &original, const std::vector<Mask> &clauses) {
        const auto order = choose_order(original);
        std::array<Mask, 7> available_cells{};
        for (int i = 0; i < 7; ++i) {
            domains[i] = original[order[i]];
            const auto count = domains[i].size();
            if (count == 0 || count > 64) throw std::runtime_error("invalid domain");
            all_choices[i] = count == 64 ? ~Mask(0) : (Mask(1) << count)-1;
            for (Mask value : domains[i]) available_cells[i] |= value;
        }
        for (Mask clause : clauses) {
            int last = 6;
            while (last >= 0 && !(clause & available_cells[last])) --last;
            if (last < 0) {
                satisfiable_prefix = false;
                return;
            }
            Mask allowed = 0;
            for (unsigned i=0; i<domains[last].size(); ++i) {
                if (clause & domains[last][i]) allowed |= Mask(1) << i;
            }
            if (allowed != all_choices[last]) {
                conditions[last].push_back({clause & ~available_cells[last], allowed});
            }
        }
        for (auto &level : conditions) {
            auto key = [](const Requirement &r) {
                return std::make_tuple(bit_count(r.previous), bit_count(r.choices),
                                       r.previous, r.choices);
            };
            std::sort(level.begin(),level.end(),[&](auto a,auto b){return key(a)<key(b);});
            level.erase(std::unique(level.begin(),level.end()),level.end());
        }
    }

    void visit(int level, Mask selected, Receipt &receipt) const {
        ++receipt.nodes[level];
        if (level == 7) {
            ++receipt.leaves;
            return;
        }
        Mask remaining = all_choices[level];
        for (const auto &condition : conditions[level]) {
            if (!(selected & condition.previous)) remaining &= condition.choices;
            if (!remaining) return;
        }
        while (remaining) {
            const int i=__builtin_ctzll(remaining);
            remaining &= remaining-1;
            visit(level+1, selected | domains[level][i], receipt);
        }
    }
};

int main(int argc, char **argv) {
    if (argc != 2) throw std::runtime_error("one input file required");
    std::ifstream input(argv[1]);
    input.exceptions(std::ios_base::badbit | std::ios_base::failbit);
    std::size_t count;
    input >> count;
    std::vector<Mask> clauses(count);
    for (auto &clause : clauses) input >> clause;
    int profiles;
    input >> profiles;
    Receipt receipt;
    for (int k=0; k<profiles; ++k) {
        Domains domains;
        for (auto &component : domains) {
            std::size_t size;
            input >> size;
            component.resize(size);
            for (auto &candidate : component) input >> candidate;
        }
        Search search(domains,clauses);
        if (search.satisfiable_prefix) search.visit(0,0,receipt);
    }
    std::cout << "{\"surviving_leaves\":" << receipt.leaves << ",\"nodes_by_level\":[";
    for (int i=0; i<8; ++i) std::cout << (i ? "," : "") << receipt.nodes[i];
    std::cout << "]}\n";
}
