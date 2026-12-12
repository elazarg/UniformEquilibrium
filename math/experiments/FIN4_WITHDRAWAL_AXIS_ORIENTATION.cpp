// Input from FIN4_WITHDRAWAL_AXIS_ORIENTATION.py. Bits follow cube(4).
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = unsigned int;
using Bits = std::vector<uint64_t>;

struct Candidate {
    int sure, debtor;
    std::vector<Mask> needsNegative;
    std::array<std::array<Bits, 128>, 4> compatible;
};

int main() {
    unsigned count;
    std::cin >> count;
    std::vector<std::pair<Mask, Mask>> baseline(count);
    for (auto &[mask, value] : baseline) std::cin >> mask >> value;
    std::array<std::array<Mask, 4>, 16> sheets{};
    for (int sure = 1; sure < 16; ++sure)
        for (Mask &mask : sheets[sure]) std::cin >> mask;

    std::array<std::array<Mask, 128>, 4> expand{};
    std::array<std::array<Mask, 256>, 4> reorder{};
    std::array<int, 4> rowBit{};
    int edge = 0;
    for (int lower = 1; lower < 16; ++lower)
        for (int i = 0; i < 4; ++i) {
            if (lower & (1 << i)) continue;
            for (int v = 0; v < 128; ++v)
                if ((v >> rowBit[i]) & 1) expand[i][v] |= 1u << edge;
            for (int v = 0; v < 256; ++v)
                if ((v >> (edge % 8)) & 1)
                    reorder[edge / 8][v] |= 1u << (7*i + rowBit[i]);
            ++edge;
            ++rowBit[i];
        }
    assert(edge == 28);

    std::cin >> count;
    std::vector<Candidate> candidates(count);
    for (auto &r : candidates) {
        int n, numTerms;
        std::cin >> r.sure >> r.debtor >> n >> numTerms;
        r.needsNegative.resize(n);
        for (auto &mask : r.needsNegative) std::cin >> mask;
        for (auto &row : r.compatible)
            for (auto &bits : row) bits.resize((numTerms + 63) / 64);
        for (int term = 0; term < numTerms; ++term) {
            Mask positive, negative;
            std::cin >> positive >> negative;
            for (int i = 0; i < 4; ++i)
                for (int v = 0; v < 128; ++v)
                    if ((expand[i][v] & (positive | negative)) == (positive & expand[i][127]))
                        r.compatible[i][v][term / 64] |= uint64_t{1} << (term % 64);
        }
    }
    assert(std::cin);
    std::array<Mask, 16> neighbors{};
    for (int a = 1; a < 16; ++a)
        for (int b = 1; b < 16; ++b)
            if (!(a & ~b) || !(b & ~a)) neighbors[a] |= 1u << b;

    unsigned residual = 0;
    for (Mask word = 0; word < (1u << 28); ++word) {
        bool covered = false;
        for (auto [mask, value] : baseline)
            if ((word & mask) == value) { covered = true; break; }
        if (covered) continue;
        ++residual;
        Mask alive = 0;
        for (int b = 1; b < 16; ++b) {
            bool possible = true;
            for (auto mask : sheets[b]) possible &= bool(mask & ~word);
            if (possible) alive |= 1u << b;
        }
        Mask ordered = 0;
        for (int chunk = 0; chunk < 4; ++chunk)
            ordered |= reorder[chunk][(word >> (8*chunk)) & 255];
        int row[4];
        for (int i = 0; i < 4; ++i) row[i] = (ordered >> (7*i)) & 127;
        std::array<Mask, 4> axes{};
        for (const auto &r : candidates) {
            if (axes[r.sure] & (1u << r.debtor)) continue;
            bool possible = true;
            for (auto mask : r.needsNegative) possible &= bool(mask & ~word);
            if (!possible) continue;
            const auto &a = r.compatible[0][row[0]], &b = r.compatible[1][row[1]];
            const auto &c = r.compatible[2][row[2]], &d = r.compatible[3][row[3]];
            for (unsigned j = 0; j < a.size(); ++j)
                if (a[j] & b[j] & c[j] & d[j]) {
                    axes[r.sure] |= 1u << r.debtor;
                    break;
                }
        }
        bool allAxes = false;
        while (alive) {
            Mask todo = alive & -alive, found = 0;
            while (todo) {
                int sheet = __builtin_ctz(todo);
                Mask bit = 1u << sheet;
                todo ^= bit;
                alive ^= bit;
                todo |= alive & neighbors[sheet];
                if ((sheet & (sheet-1)) == 0) found |= axes[__builtin_ctz(sheet)];
            }
            if (found == 15) { allAxes = true; break; }
        }
        if (!allAxes) {
            std::cerr << "Rejected residual word " << word << "\n";
            return 1;
        }
    }
    std::cout << residual << " residual words each admit all four oriented axes.\n";
    return residual == 55534288 ? 0 : 1;
}
