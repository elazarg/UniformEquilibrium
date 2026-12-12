// Reuse the exact common-exponent sure-face and relabeling interfaces.
#define main originalSureCensusMain
#include "FIN4_ALL_SURE_COMPLETENESS.cpp"
#undef main
// Signs of leading determinant terms, with a final target column optional.
struct Dominant {
  unsigned signmask;
  int fixed;
};
struct DegFace {
  Dominant det, x[4], wait[4];
  int mask;
};
Dominant dominant(const Edges &w, vector<int> rows, vector<int> cols) {
  vector<int> p(rows.size());
  iota(p.begin(), p.end(), 0);
  I best = LLONG_MIN;
  Dominant result{0, 0};
  bool tied = false;
  do {
    I score = 0;
    unsigned signmask = 0;
    int minus = 0;
    bool valid = true;
    for (int i = 0; i < (int)p.size(); ++i) {
      int r = rows[i], c = cols[p[i]];
      if (c == 4)
        score += I(r) * 20000000000000LL;
      else if (r == c) {
        valid = false;
        break;
      } else {
        int slot = edge[r][1 << c];
        score += w[slot];
        signmask |= 1u << slot;
      }
      for (int j = 0; j < i; ++j)
        minus += p[j] > p[i];
    }
    if (valid && score >= best) {
      if (score == best)
        tied = true;
      else {
        tied = false;
        best = score;
        result = {signmask, (minus % 2) ? -1 : 1};
      }
    }
  } while (next_permutation(p.begin(), p.end()));
  if (tied || !result.fixed)
    throw Nongeneric{};
  return result;
}
// Active columns use Cramer numerators. For an inactive row the bordered
// determinant equals det(A_SS) times (v_i - A_iS x_S).
vector<DegFace> degreeFaces(const Edges &w) {
  vector<DegFace> result;
  for (int s = 1; s < 16; ++s)
    if (__builtin_popcount((unsigned)s) >= 2) {
      vector<int> rows;
      for (int i = 0; i < 4; ++i)
        if (s >> i & 1)
          rows.push_back(i);
      DegFace f{};
      f.mask = s;
      f.det = dominant(w, rows, rows);
      for (int j = 0; j < 4; ++j) {
        auto cs = rows;
        if (s >> j & 1) {
          replace(cs.begin(), cs.end(), j, 4);
          f.x[j] = dominant(w, rows, cs);
        } else {
          auto rs = rows;
          rs.push_back(j);
          cs.push_back(4);
          f.wait[j] = dominant(w, rs, cs);
        }
      }
      result.push_back(f);
    }
  return result;
}
int leading(Dominant d, unsigned word) {
  return d.fixed * (1 - 2 * __builtin_parity(d.signmask & word));
}
// Each strictly feasible support contributes its active principal sign.
int degree(const vector<DegFace> &fs, unsigned word) {
  int out = 0;
  for (auto &f : fs) {
    int delta = leading(f.det, word);
    bool ok = true;
    for (int i = 0; i < 4 && ok; ++i)
      ok = f.mask >> i & 1 ? leading(f.x[i], word) == delta
                           : leading(f.wait[i], word) == -delta;
    if (ok)
      out += delta;
  }
  return out;
}
struct Orbit {
  M rep;
  int size;
};
int main(int argc, char **argv) {
  bool emit = argc == 2 && string(argv[1]) == "--witnesses";
  assert(argc == 1 || emit);
  int ix = 0;
  for (int u = 1; u < 16; ++u)
    for (int i = 0; i < 4; ++i)
      if (!(u & (1 << i)))
        edge[i][u] = ix++;
  int n;
  cin >> n;
  vector<bool> covered(1u << 28);
  for (int i = 0; i < n; i++) {
    M m, v;
    cin >> m >> v;
    M f = ((1u << 28) - 1) ^ m;
    for (M a = f;; a = (a - 1) & f) {
      covered[a | v] = true;
      if (!a)
        break;
    }
  }
  cin >> n;
  vector<Edges> extra(n);
  for (auto &w : extra)
    for (auto &v : w)
      cin >> v;
  array<int, 4096> type;
  for (auto &t : type)
    cin >> t;
  assert(cin);
  array<unsigned, 4096> signword{};
  array<array<unsigned, 256>, 4> chunks{};
  ix = 0;
  for (int i = 0; i < 4; ++i)
    for (int j = 0; j < 4; ++j)
      if (i != j) {
        int e = edge[i][1 << j];
        for (int a = 0; a < 4096; ++a)
          if (a >> ix & 1)
            signword[a] |= 1u << e;
        for (int a = 0; a < 256; ++a)
          if (a >> (e % 8) & 1)
            chunks[e / 8][a] |= 1u << ix;
        ++ix;
      }
  auto mask = [&](M w) {
    return chunks[0][w & 255] | chunks[1][(w >> 8) & 255] |
           chunks[2][(w >> 16) & 255] | chunks[3][w >> 24];
  };
  auto maps = relabelTables();
  vector<Orbit> remaining;
  long total = 0;
  for (M w = 0; w < (1u << 28); ++w)
    if (!covered[w] && type[mask(w)] == 3) {
      int cnt = 0;
      for (auto &p : maps) {
        M k = relabel(w, p);
        if (!covered[k]) {
          covered[k] = true;
          cnt++;
        }
      }
      remaining.push_back({w, cnt});
      total += cnt;
    }
  cerr << "Initial " << total << " in " << remaining.size() << " orbits\n";
  assert(total == 21650542 && remaining.size() == 903240);
  mt19937 rng(117310499);
  unsigned generic = 0, attempt = 0, prior = 0;
  while (attempt < 512 + extra.size()) {
    Edges w;
    if (attempt < 512) {
      for (auto &v : w)
        v = rng() % 100000000;
    } else
      w = extra[attempt - 512];
    vector<Root> cand;
    try {
      cand = supportCandidates(w);
    } catch (Nongeneric &) {
      assert(attempt < 512);
      continue;
    }
    ++attempt;
    vector<DegFace> fs;
    try {
      fs = degreeFaces(w);
    } catch (Nongeneric &) {
      continue;
    }
    ++generic;
    array<bool, 4096> good;
    for (int i = 0; i < 4096; ++i)
      good[i] = type[i] == 3 && degree(fs, signword[i]) != 1;
    remaining.erase(remove_if(remaining.begin(), remaining.end(),
                              [&](Orbit o) {
                                for (auto &p : maps) {
                                  M k = relabel(o.rep, p);
                                  if (good[mask(k)] && !possible(k, cand)) {
                                    if (emit)
                                      cout << o.rep << " " << o.size << " " << k
                                           << " " << attempt << " "
                                           << degree(fs, k) << "\n";
                                    total -= o.size;
                                    return true;
                                  }
                                }
                                return false;
                              }),
                    remaining.end());
    if (attempt == 594)
      assert(total == 120 && remaining.size() == 5);
    if (attempt < 9 || attempt % 64 == 0 || attempt == 512 + extra.size())
      cerr << attempt << " remain " << total << " orbits " << remaining.size()
           << " generic " << generic << "\n";
  }
  assert(remaining.empty() && generic == 599);
}
