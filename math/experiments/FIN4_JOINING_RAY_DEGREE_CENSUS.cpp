// The Python driver supplies the existing baseline masks, the singleton bit
// order and the 4096-way exact support classification.
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Word = std::uint32_t;

int main() {
    constexpr Word limit = Word{1} << 28;
    int count;
    std::cin >> count;
    std::vector<bool> covered(limit, false);
    for (int index = 0; index < count; ++index) {
        Word mask, values;
        std::cin >> mask >> values;
        Word free = (limit-1) ^ mask;
        for (Word assignment = free;; assignment = (assignment-1) & free) {
            covered[assignment | values] = true;
            if (!assignment) break;
        }
    }
    std::array<std::array<unsigned, 128>, 4> chunks{};
    for (unsigned slot = 0; slot < 12; ++slot) {
        unsigned edge;
        std::cin >> edge;
        for (unsigned value = 0; value < 128; ++value) {
            if (value >> (edge % 7) & 1)
                chunks[edge/7][value] |= 1u << slot;
        }
    }
    std::array<unsigned, 4096> classes{};
    for (auto& value : classes) std::cin >> value;
    if (!std::cin) return 2;
    std::array<unsigned, 4> residual{};
    std::array<unsigned, 4096> histogram{};
    for (Word word = 0; word < limit; ++word) {
        if (covered[word]) continue;
        unsigned mask = chunks[0][word & 127] | chunks[1][(word >> 7) & 127]
                      | chunks[2][(word >> 14) & 127] | chunks[3][word >> 21];
        ++residual[classes[mask]];
        ++histogram[mask];
    }
    for (auto count_words : residual) std::cout << count_words << '\n';
    for (auto count_words : histogram) std::cout << count_words << '\n';
}
