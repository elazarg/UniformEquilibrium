// Read the ordered cube edges and the previous sufficient-event masks from
// FIN4_PIVOT_SWEEP_CENSUS.py. Fix the distinguished pivot to player 3.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>

using Mask = std::uint32_t;
constexpr int leaf_edges = 12;
constexpr int leaf_orientations = 1 << leaf_edges;
struct Edge { int lo; int hi; int low_slice; int high_slice; };

std::array<Edge, leaf_edges> edges;
std::array<Mask, leaf_orientations> allowed{};
std::array<Mask, leaf_orientations> visited{};
Mask sequence = 0;

bool avoids_switch(Mask current, Mask remaining, Mask eligible) {
    if (remaining == 0) return true;
    if (visited[remaining] == sequence) return false;
    visited[remaining] = sequence;
    for (Mask todo = remaining; todo; todo &= todo - 1) {
        Mask bit = todo & -todo;
        if (allowed[current] & eligible & bit) continue;
        if (avoids_switch(current ^ bit, remaining ^ bit, eligible)) return true;
    }
    return false;
}

int main() {
    int lookup[16][16]{};
    for (int e = 0; e < 28; ++e) {
        int u, v;
        std::cin >> u >> v;
        lookup[u][v] = e;
    }
    std::vector<std::pair<Mask, Mask>> known;
    Mask mask, value;
    while (std::cin >> mask >> value) known.emplace_back(mask, value);
    int e = 0;
    for (int u = 0; u < 8; ++u) {
        for (int i : {1, 2, 4}) {
            if (u & i) continue;
            int v = u | i;
            int upper = lookup[u + 8][v + 8];
            edges[e++] = {u, v, u ? lookup[u][v] : upper, upper};
        }
    }
    for (Mask code = 0; code < leaf_orientations; ++code) {
        std::array<Mask, 8> departures{};
        for (int i = 0; i < leaf_edges; ++i) {
            auto edge = edges[i];
            Mask bit = 1u << i;
            departures[code & bit ? edge.lo : edge.hi] |= bit;
        }
        for (int i = 0; i < leaf_edges; ++i) {
            auto edge = edges[i];
            Mask bit = 1u << i;
            if (edge.lo && !((departures[edge.lo] | departures[edge.hi]) & ~bit))
                allowed[code] |= bit;
        }
    }
    std::uint64_t passed = 0, extra = 0;
    for (Mask word = 0; word < (1u << 28); ++word) {
        Mask lower = 0, upper = 0, eligible = 0;
        for (int i = 0; i < leaf_edges; ++i) {
            auto edge = edges[i];
            lower |= ((word >> edge.low_slice) & 1u) << i;
            upper |= ((word >> edge.high_slice) & 1u) << i;
            if (edge.lo) {
                auto signs = (word >> lookup[edge.lo][edge.lo + 8])
                           ^ (word >> lookup[edge.hi][edge.hi + 8]);
                eligible |= (signs & 1u) << i;
            }
        }
        ++sequence;
        if (avoids_switch(lower, lower ^ upper, eligible)) continue;
        ++passed;
        bool covered = false;
        for (auto [required, chosen] : known) {
            if ((word & required) != chosen) continue;
            covered = true;
            break;
        }
        if (!covered) ++extra;
    }
    std::cout << "pivot 3 passing " << passed << ", additional words " << extra << '\n';
    return (passed == 4212352 && extra == 0) ? 0 : 1;
}
