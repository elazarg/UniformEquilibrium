// Replay with FIN4_ALL_SURE_COMPLETENESS.py. All valuation tests are integer
// arithmetic.
#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <vector>
using namespace std;
using I = long long;
using M = unsigned;
struct Root {
  int n = 0, p[3], q[3];
  M guard = 0, pos = 0;
  bool passed(M w) const {
    if ((w & guard) != pos)
      return false;
    for (int j = 0; j < n; j++)
      if (!(((w >> p[j]) ^ (w >> q[j])) & 1))
        return false;
    return true;
  }
};
using Row = array<I, 3>;
using Mat = array<Row, 3>;
using Edges = array<I, 28>;
struct Nongeneric {};
int edge[4][16];
I det(const Mat &a) {
  return a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1]) -
         a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0]) +
         a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0]);
}
void setDominantFixedGuards(Root &r, int base, const vector<int> &mixed,
                            const Row &z, I den, const Edges &w) {
  int mult = 0;
  for (auto j : mixed)
    mult |= 1 << j;
  for (int i = 0; i < 4; i++)
    if (!(mult & (1 << i))) {
      I top = LLONG_MIN;
      int topEdge = -1;
      for (int b = 0; b < (1 << (int)mixed.size()); b++) {
        int u = base & ~(1 << i);
        I score = 0;
        for (unsigned k = 0; k < mixed.size(); k++)
          if (b >> k & 1) {
            u |= 1 << mixed[k];
            score += z[k];
          }
        if (!u)
          continue;
        int e = edge[i][u];
        score += den * w[e];
        if (score > top) {
          top = score;
          topEdge = e;
        } else if (score == top)
          topEdge = -1;
      }
      if (topEdge < 0)
        throw Nongeneric{};
      r.guard |= 1u << topEdge;
      if (base >> i & 1)
        r.pos |= 1u << topEdge;
    }
}
vector<Root> supportCandidates(const Edges &w) {
  vector<Root> result;
  // B is the set of sure owners, S is the set of proper owners.
  for (int B = 1; B < 16; B++)
    for (int S = 0; S < 16; S++)
      if (!(B & S)) {
        vector<int> m;
        for (int i = 0; i < 4; i++)
          if (S >> i & 1)
            m.push_back(i);
        if (m.size() == 2) {
          Root r;
          r.n = 2;
          Row z{};
          for (int i = 0; i < 2; i++) {
            r.p[i] = edge[m[i]][B];
            r.q[i] = edge[m[i]][B | (1 << m[1 - i])];
            z[1 - i] = w[r.p[i]] - w[r.q[i]];
          }
          setDominantFixedGuards(r, B, m, z, 1, w);
          result.push_back(r);
        }
        if (m.size() != 3)
          continue;
        int e[3][4];
        Row v[3][4]{};
        for (int i = 0; i < 3; i++) {
          int n = 0;
          for (int mask = 0; mask < 8; mask++)
            if (!(mask & (1 << i))) {
              int u = B;
              for (int j = 0; j < 3; j++)
                if (mask >> j & 1) {
                  u |= 1 << m[j];
                  v[i][n][j] = 1;
                }
              e[i][n++] = edge[m[i]][u];
            }
        }
        // Opposite leading terms must select one of these unordered pairs in
        // each row.
        const int pairs[6][2] = {{0, 1}, {0, 2}, {0, 3},
                                 {1, 2}, {1, 3}, {2, 3}};
        for (auto &x : pairs)
          for (auto &y : pairs)
            for (auto &z : pairs) {
              const int *pick[] = {x, y, z};
              Mat a;
              Row b, sol;
              for (int i = 0; i < 3; i++) {
                int l = pick[i][0], u = pick[i][1];
                for (int j = 0; j < 3; j++)
                  a[i][j] = v[i][l][j] - v[i][u][j];
                b[i] = w[e[i][u]] - w[e[i][l]];
              }
              // Cramer numerators for the three odds exponents at the proposed
              // common crossing.
              I den = det(a);
              for (int j = 0; j < 3; j++) {
                Mat t = a;
                for (int i = 0; i < 3; i++)
                  t[i][j] = b[i];
                sol[j] = det(t);
              }
              if (!den) {
                if (sol == Row{0, 0, 0})
                  throw Nongeneric{}; // Each row has own entry zero, hence rank
                                      // one impossible unless some row is zero.
                continue;
              }
              if (den < 0) {
                den = -den;
                for (auto &t : sol)
                  t = -t;
              }
              bool leading = true;
              bool triple = false;
              for (int i = 0; i < 3; i++) {
                I best = LLONG_MIN;
                int tied = 0;
                I score[4];
                for (int t = 0; t < 4; t++) {
                  score[t] = den * w[e[i][t]] +
                             inner_product(v[i][t].begin(), v[i][t].end(),
                                           sol.begin(), I(0));
                  best = max(best, score[t]);
                }
                for (auto val : score)
                  tied += (val == best);
                if (score[pick[i][0]] != best)
                  leading = false;
                if (tied > 2)
                  triple = true;
              }
              if (!leading)
                continue;
              if (triple)
                throw Nongeneric{};
              Root r;
              r.n = 3;
              for (int i = 0; i < 3; i++) {
                r.p[i] = e[i][pick[i][0]];
                r.q[i] = e[i][pick[i][1]];
              }
              setDominantFixedGuards(r, B, m, sol, den, w);
              result.push_back(r);
            }
      }
  return result;
}
using PermutationTable = array<array<array<M, 256>, 4>, 24>;

PermutationTable relabelTables() {
  PermutationTable maps{};
  array<int, 4> p{0, 1, 2, 3};
  int index = 0;
  do {
    for (int u = 1; u < 16; ++u)
      for (int i = 0; i < 4; ++i) {
        if (u & (1 << i))
          continue;
        int dst = 0;
        for (int j = 0; j < 4; ++j)
          if (u & (1 << j))
            dst |= 1 << p[j];
        int slot = edge[i][u];
        for (int v = 0; v < 256; ++v)
          if (v & (1 << (slot % 8)))
            maps[index][slot / 8][v] |= 1u << edge[p[i]][dst];
      }
    ++index;
  } while (next_permutation(p.begin(), p.end()));
  return maps;
}

M relabel(M word, const array<array<M, 256>, 4> &map) {
  M result = 0;
  for (int j = 0; j < 4; ++j)
    result |= map[j][(word >> (8 * j)) & 255];
  return result;
}

bool possible(M word, const vector<Root> &candidates) {
  for (const auto &r : candidates)
    if (r.passed(word))
      return true;
  return false;
}

int main() {
  int index = 0;
  for (int u = 1; u < 16; ++u)
    for (int i = 0; i < 4; ++i)
      if (!(u & (1 << i)))
        edge[i][u] = index++;
  assert(index == 28);
  unsigned count;
  cin >> count;
  vector<pair<M, M>> baseline(count);
  for (auto &[mask, value] : baseline)
    cin >> mask >> value;
  cin >> count;
  vector<Edges> extra(count);
  for (auto &weights : extra)
    for (auto &w : weights) {
      cin >> w;
      assert(-1000000000000LL < w && w < 1000000000000LL);
    }
  assert(cin && count == 82);

  vector<M> survivors;
  survivors.reserve(55534288);
  for (M word = 0; word < (1u << 28); ++word) {
    bool alreadyCovered = false;
    for (auto [mask, value] : baseline)
      if ((word & mask) == value) {
        alreadyCovered = true;
        break;
      }
    if (!alreadyCovered)
      survivors.push_back(word);
  }
  assert(survivors.size() == 55534288);
  mt19937 rng(117310499);
  unsigned accepted = 0;
  while (accepted < 512) {
    Edges weights;
    for (auto &w : weights)
      w = rng() % 100000000;
    vector<Root> candidates;
    try {
      candidates = supportCandidates(weights);
    } catch (const Nongeneric &) {
      continue;
    }
    ++accepted;
    survivors.erase(
        remove_if(survivors.begin(), survivors.end(),
                  [&](M word) { return !possible(word, candidates); }),
        survivors.end());
  }
  cout << "After 512 common vectors: " << survivors.size()
       << " of 55534288 words remain.\n";
  assert(survivors.size() == 1385216);

  const auto maps = relabelTables();
  vector<uint64_t> membership(1u << 22), visited(1u << 22);
  for (M word : survivors)
    membership[word / 64] |= uint64_t{1} << (word % 64);
  vector<M> orbitRepresentatives;
  unsigned wholeOrbits = 0;
  for (M word : survivors) {
    if ((visited[word / 64] >> (word % 64)) & 1)
      continue;
    bool all = true;
    set<M> orbit;
    for (const auto &map : maps) {
      M v = relabel(word, map);
      orbit.insert(v);
      visited[v / 64] |= uint64_t{1} << (v % 64);
      all &= bool((membership[v / 64] >> (v % 64)) & 1);
    }
    if (all) {
      wholeOrbits += orbit.size();
      orbitRepresentatives.push_back(*orbit.begin());
    }
  }
  cout << "After relabeling: " << wholeOrbits << " words in "
       << orbitRepresentatives.size() << " orbits.\n";
  assert(wholeOrbits == 24548 && orbitRepresentatives.size() == 1056);
  for (const Edges &weights : extra) {
    const auto candidates = supportCandidates(weights);
    orbitRepresentatives.erase(
        remove_if(orbitRepresentatives.begin(), orbitRepresentatives.end(),
                  [&](M w) {
                    for (const auto &map : maps)
                      if (!possible(relabel(w, map), candidates))
                        return true;
                    return false;
                  }),
        orbitRepresentatives.end());
  }
  cout << "After 82 additional checked vectors: " << orbitRepresentatives.size()
       << " residual orbits without an all-sure obstruction.\n";
  return orbitRepresentatives.empty() ? 0 : 1;
}
