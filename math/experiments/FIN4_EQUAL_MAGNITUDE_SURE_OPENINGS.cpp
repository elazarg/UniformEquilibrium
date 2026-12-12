// Exact census for FIN4_EQUAL_MAGNITUDE_SURE_OPENINGS.py.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Word = std::uint32_t;
struct Event { Word mask, value; };
using Events = std::vector<Event>;

Events read_events() {
    int count;
    std::cin >> count;
    Events events(count);
    for (auto& e : events) std::cin >> e.mask >> e.value;
    return events;
}
bool matches(Word word, const Events& events) {
    for (auto e : events) if ((word & e.mask) == e.value) return true;
    return false;
}
struct Square {
    Word first, second;
    std::array<Word, 2> guard_masks{};
    std::array<int, 2> guard_sizes{};
    std::array<bool, 2> quit{};
    bool survives(Word w) const {
        if (__builtin_popcount(w & first) != 1 || __builtin_popcount(w & second) != 1)
            return false;
        for (int i=0; i<2; ++i) {
            int margin = 2 * __builtin_popcount(w & guard_masks[i]) - guard_sizes[i];
            if (quit[i] ? margin < 0 : margin > 0) return false;
        }
        return true;
    }
};
struct Face {
    std::array<int, 19> edges{};
    std::array<std::array<unsigned, 128>, 4> chunks{};
    // 12 rival increment signs, followed by the seven physical owner signs.
    unsigned index(Word w) const {
        return chunks[0][w & 127] | chunks[1][(w >> 7) & 127]
             | chunks[2][(w >> 14) & 127] | chunks[3][w >> 21];
    }
    void prepare() {
        for (int j=0; j<19; ++j) {
            int e = edges[j];
            for (unsigned k=0; k<128; ++k)
                if (k >> (e % 7) & 1) chunks[e/7][k] |= 1u << j;
        }
    }
};
int subset(int small, const std::vector<int>& players) {
    int result = 0;
    for (unsigned j=0; j<players.size(); ++j)
        if (small >> j & 1) result |= 1 << players[j];
    return result;
}
int main() {
    int lookup[16][16]{};
    for (int e=0; e<28; ++e) {
        int s,t;
        std::cin >> s >> t;
        lookup[s][t] = e;
    }
    auto baseline = read_events(), switches = read_events(), hexagons = read_events();
    std::vector<unsigned char> table(1u << 19);
    for (int rivals=0; rivals<4096; ++rivals) {
        std::string row;
        std::cin >> row;
        if (row.size() != 128) return 2;
        for (int owner=0; owner<128; ++owner)
            table[rivals | (owner<<12)] = row[owner]-'0';
    }
    std::array<Face, 4> faces;
    for (int h=0; h<4; ++h) {
        auto& face = faces[h];
        std::vector<int> rivals;
        for (int i=0; i<4; ++i) if (i != h) rivals.push_back(i);
        int next = 0;
        for (int i : rivals) {
            std::vector<int> other;
            for (int k : rivals) if (i != k) other.push_back(k);
            for (int v=0; v<4; ++v) {
                int s = (1<<h) | subset(v, other);
                face.edges[next++] = lookup[s][s|(1<<i)];
            }
        }
        for (int v=1; v<8; ++v) {
            int s = subset(v, rivals);
            face.edges[next++] = lookup[s][s|(1<<h)];
        }
        face.prepare();
    }
    std::vector<Square> squares;
    auto bit = [&](int s,int i) { return Word{1} << lookup[s][s|i]; };
    for (int s=1; s<16; ++s) for (int i : {1,2,4,8}) for (int j : {1,2,4,8}) {
        if (i>=j || (s&(i|j))) continue;
        Square sq{};
        sq.first=bit(s,i)|bit(s|j,i); sq.second=bit(s,j)|bit(s|i,j);
        int n=0;
        for (int k : {1,2,4,8}) if (k!=i && k!=j) {
            sq.quit[n]=(s&k)!=0;
            for (int t : {0,i,j,i|j}) {
                int rivals=(s&~k)|t;
                if (!rivals) continue;
                sq.guard_masks[n] |= bit(rivals,k);
                ++sq.guard_sizes[n];
            }
            ++n;
        }
        squares.push_back(sq);
    }
    if (squares.size()!=18) return 2;
    unsigned residual=0, previous=0, total=0, bias_only=0, added=0, bias_added=0;
    unsigned box_total=0, box_added=0, switch_overlap=0, sample=0;
    for (Word w=0; w<(1u<<28); ++w) {
        if (matches(w,baseline)) continue;
        ++residual;
        bool old_possible=false;
        int full=0;
        for (auto& face : faces) {
            unsigned x=face.index(w);
            bool mixed=x>>12;
            for (int k=0;k<3;++k) {
                auto row=(x>>(4*k))&15;
                if (!row || row==15) mixed=false;
            }
            old_possible |= mixed;
            full=std::max(full, int(table[x]));
        }
        bool old=!old_possible || matches(w,hexagons);
        previous+=old;
        if (full==3 || std::any_of(squares.begin(), squares.end(),
                                   [w](const auto& s) {return s.survives(w);})) continue;
        ++total;
        box_total += full<=1;
        box_added += full<=1 && !old;
        bias_only += full==0;
        added += !old;
        bias_added += full==0 && !old;
        switch_overlap += matches(w,switches);
        sample += w==78949026 && !old && full==0;
    }
    std::cout << "Pre-switch residual " << residual << ", previous no-sure union " << previous
              << "\nRival bias exclusion " << bias_only << ", newly outside old union " << bias_added
              << "\nIncluding sure-owner box bound " << box_total << ", newly outside old union " << box_added
              << "\nExact equal-magnitude no-sure count " << total << ", newly outside old union " << added
              << "\nCombined no-sure union " << previous+added << ", switch overlap " << switch_overlap
              << ", sample word verified " << sample << '\n';
    const bool counts_match = residual == 55550032 && previous == 783018 &&
        bias_only == 2292504 && bias_added == 2109846 &&
        box_total == 2899660 && box_added == 2693490 &&
        total == 3003553 && added == 2797327;
    return counts_match && switch_overlap == 0 && sample == 1 ? 0 : 1;
}
