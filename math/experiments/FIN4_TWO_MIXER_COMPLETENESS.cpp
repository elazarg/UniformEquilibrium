// Integer certificate checker; see FIN4_TWO_MIXER_COMPLETENESS.py for invocation.
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <random>
#include <vector>

using Mask = std::uint32_t;
using Weight = std::int64_t;
using Weights = std::array<Weight, 28>;
struct Event {
    Mask mask, expected;
    bool matches(Mask word) const { return (word & mask) == expected; }
};
struct Term { int guard, x_weight, y_weight; };
struct Guard { bool fixed_quit; std::vector<Term> terms; };
struct Square {
    int x_lower, x_upper, y_lower, y_upper;
    std::array<Guard, 2> guards;

    bool has_mixed_response(Mask word) const {
        return ((word >> x_lower) ^ (word >> x_upper))
             & ((word >> y_lower) ^ (word >> y_upper)) & 1u;
    }
};
constexpr int square_count = 18;
using Table = std::array<Event, square_count>;

Table dominant_terms(Weights weights, const std::vector<Square>& squares) {
    // The secondary weight identifies the set of three distinct row edges.
    // It resolves ties without changing any strict primary comparison.
    for (int e = 0; e < 28; ++e)
        weights[e] = weights[e] * (Weight{1} << 29) + (Weight{1} << e);
    Table result{};
    for (int s = 0; s < square_count; ++s) {
        for (const auto& guard : squares[s].guards) {
            Weight largest = std::numeric_limits<Weight>::min();
            int winner = -1;
            for (auto t : guard.terms) {
                Weight score = weights[t.guard] + weights[t.x_weight] + weights[t.y_weight];
                if (score > largest) { largest = score; winner = t.guard; }
            }
            Mask bit = Mask{1} << winner;
            result[s].mask |= bit;
            if (guard.fixed_quit) result[s].expected |= bit;
        }
    }
    return result;
}

int main() {
    int lookup[16][16]{};
    for (int e = 0; e < 28; ++e) {
        int lo, hi;
        std::cin >> lo >> hi;
        lookup[lo][hi] = e;
    }
    int n;
    std::cin >> n;
    std::vector<Event> covered(n);
    for (auto& event : covered) std::cin >> event.mask >> event.expected;
    std::cin >> n;
    std::vector<Event> hexagons(n);
    for (auto& event : hexagons) std::cin >> event.mask >> event.expected;
    std::array<std::array<Mask, 3>, 4> rival_rows{};
    std::array<Mask, 4> owner_rows{};
    for (int i = 0; i < 4; ++i) {
        int slot = 0;
        for (int j = 0; j < 4; ++j) {
            if (i == j) continue;
            for (int v = 1; v < 16; ++v) if ((v & (1 << i)) && !(v & (1 << j)))
                rival_rows[i][slot] |= Mask{1} << lookup[v][v | (1 << j)];
            ++slot;
        }
        for (int v = 1; v < 16; ++v) if (!(v & (1 << i)))
            owner_rows[i] |= Mask{1} << lookup[v][v | (1 << i)];
    }
    std::vector<Square> squares;
    for (int base = 1; base < 16; ++base) {
        for (int x : {1, 2, 4, 8}) for (int y : {1, 2, 4, 8}) {
            if (x >= y || (base & (x | y))) continue;
            Square s{lookup[base][base+x], lookup[base+y][base+y+x],
                     lookup[base][base+y], lookup[base+x][base+x+y], {}};
            int guard_index = 0;
            for (int k : {1, 2, 4, 8}) {
                if (k == x || k == y) continue;
                auto& guard = s.guards[guard_index++];
                guard.fixed_quit = (base & k) != 0;
                for (int a : {0, 1}) for (int b : {0, 1}) {
                    int corner = base + a*x + b*y;
                    int lo = corner & ~k;
                    if (!lo) continue;
                    guard.terms.push_back({lookup[lo][lo+k], a ? s.y_lower : s.y_upper,
                                          b ? s.x_lower : s.x_upper});
                }
            }
            squares.push_back(s);
        }
    }
    if (squares.size() != square_count) return 2;
    std::vector<Table> tables;
    for (int batch = -1; batch < 100; ++batch) {
        std::mt19937 generator(batch < 0 ? 330 : batch);
        for (int t = 0; t < 160; ++t) {
            Weights weights;
            for (auto& w : weights) w = generator() % 100000;
            tables.push_back(dominant_terms(weights, squares));
        }
    }
    std::cin >> n;
    for (int i = 0; i < n; ++i) {
        Weights weights;
        for (auto& w : weights) std::cin >> w;
        tables.push_back(dominant_terms(weights, squares));
    }
    if (!std::cin) return 2;

    std::uint32_t residual = 0, need_extra = 0, missed = 0;
    std::uint32_t eliminated = 0, hex_eliminated = 0, no_owner = 0, hex_no_owner = 0;
    std::array<std::uint32_t, 5> face_counts{};
    const auto seeded = tables.size() - n;
    for (Mask word = 0; word < (Mask{1} << 28); ++word) {
        bool old = false;
        for (const auto& event : covered) if (event.matches(word)) { old = true; break; }
        if (old) continue;
        ++residual;
        int possible = 0, possible_with_owner = 0;
        for (int i = 0; i < 4; ++i) {
            bool crossed = true;
            for (Mask row : rival_rows[i])
                if (!(word & row) || (word & row) == row) crossed = false;
            if (crossed) {
                ++possible;
                if (word & owner_rows[i]) ++possible_with_owner;
            }
        }
        ++face_counts[possible];
        if (!possible_with_owner) {
            bool hex = false;
            for (auto event : hexagons) if (event.matches(word)) hex = true;
            if (!possible) { ++eliminated; hex_eliminated += hex; }
            ++no_owner; hex_no_owner += hex;
        }
        std::array<int, square_count> valid{};
        int count = 0;
        for (int i = 0; i < square_count; ++i)
            if (squares[i].has_mixed_response(word)) valid[count++] = i;
        bool excluded = false;
        for (std::size_t t = 0; t < tables.size(); ++t) {
            if (t == seeded) ++need_extra;
            bool some_square = false;
            for (int j = 0; j < count; ++j) {
                if (tables[t][valid[j]].matches(word)) { some_square = true; break; }
            }
            if (!some_square) { excluded = true; break; }
        }
        if (!excluded) ++missed;
    }
    std::cout << "residual " << residual << ", requiring additional weights " << need_extra
              << ", lacking a common defeating table " << missed << '\n';
    std::cout << "possible three-indifferent-rival faces (0 through 4):";
    for (auto c : face_counts) std::cout << ' ' << c;
    std::cout << "\nno three-indifferent-rival face " << eliminated
              << ", terminal hexagons among these " << hex_eliminated << '\n';
    std::cout << "also requiring positive owner increment " << no_owner
              << " excluded, terminal hexagons among these " << hex_no_owner << '\n';
    return residual == 55550032 && need_extra == 292 && missed == 0 ? 0 : 1;
}
