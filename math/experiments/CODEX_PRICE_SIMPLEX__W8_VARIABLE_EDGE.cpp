// Finite interval cover for the residual three-price W8 region.
// c++ -std=c++17 -O2 math/experiments/CODEX_PRICE_SIMPLEX__W8_VARIABLE_EDGE.cpp -o /tmp/w8edge
// /tmp/w8edge
// See CODEX_PRICE_SIMPLEX__THREE_JOINING_REWARDS_ON_WITNESS_EIGHT.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using I64 = int64_t;
using Wide = __int128_t;
constexpr I64 scale = 1000000000;
struct I {
  I64 l, h;
  I(int x = 0) : l(scale * x), h(l) {}
  I(I64 l, I64 h) : l(l), h(h) {}
};
I point(I64 n) { return {n, n}; }
I64 floorq(Wide a, Wide b) {
  assert(b > 0);
  Wide n = a / b - (a % b < 0);
  assert(n > INT64_MIN && n < INT64_MAX);
  return I64(n);
}
I64 ceilq(Wide a, Wide b) { return -floorq(-a, b); }
I rat(int a, int b) { return {floorq(Wide(a) * scale, b), ceilq(Wide(a) * scale, b)}; }
I operator+(I a, I b) { return {a.l + b.l, a.h + b.h}; }
I operator-(I a, I b) { return {a.l - b.h, a.h - b.l}; }
I operator*(I a, I b) {
  auto q = {Wide(a.l) * b.l, Wide(a.l) * b.h, Wide(a.h) * b.l, Wide(a.h) * b.h};
  return {floorq(std::min(q), scale), ceilq(std::max(q), scale)};
}
I operator/(I a, I b) {
  assert(b.l > 0);
  return a * I(floorq(Wide(scale) * scale, b.h), ceilq(Wide(scale) * scale, b.l));
}
I mx(I a, I b) { return {std::max(a.l, b.l), std::max(a.h, b.h)}; }
I sqroot(I a) {
  auto isqrt = [](Wide q) {
    assert(q >= 0);
    I64 n = I64(std::sqrt((long double)q));
    while (Wide(n) * n > q) --n;
    while (Wide(n + 1) * (n + 1) <= q) ++n;
    return n;
  };
  return {isqrt(Wide(scale) * a.l), isqrt(Wide(scale) * a.h) + 1};
}
struct Params {
  I A, h, k;
};
struct Bounds {
  I W, d, U;
};
struct Hazards {
  I w, x, r;
};
Hazards single(I W, I e) {
  I c = 2 + W * (2 * e + rat(1, 6));
  I w = (2 * W) / (c + sqroot(4 + 4 * W * (2 * e + rat(1, 6)) + W * W * rat(1, 36)));
  return {w, (e + rat(1, 6)) * w, e * w};
}
Hazards range(I W, I e) {
  auto lo = single(point(W.l), point(e.l)), hi = single(point(W.h), point(e.h));
  return {{single(point(W.l), point(e.h)).w.l, single(point(W.h), point(e.l)).w.h},
          {lo.x.l, hi.x.h},
          {lo.r.l, hi.r.h}};
}
I field(Params p, I W, I e, I d0) {
  auto q = range(W, e);
  return (1 - q.r) / (1 - 2 * q.r) * (d0 + (p.h + rat(7, 5) + 2 * p.k * q.x) * e * rat(1, 2));
}
bool step(Params p, Bounds& s, bool need_payoff = false) {
  I d0 = (p.A - 3) * rat(1, 12);
  if (d0.l <= 0)
    return false;
  auto valid = [&](I e) {
    auto q = range(s.W, e);
    return q.r.h < scale / 2 &&
           (p.h + rat(7, 5) + 2 * I(std::min<I64>(0, p.k.l), 0) * (q.x + q.r)).l > 0;
  };
  I64 E = scale / 32;
  for (;;) {
    if (E > 8 * scale || !valid(point(E)))
      return false;
    if (field(p, s.W, point(E), d0).l >= s.d.h)
      break;
    E = E + std::max(scale / 32, E / 6);
  }
  I64 l = 0, h = E;
  for (int i = 0; i < 16; i++) {
    I64 m = (l + h) / 2;
    if (field(p, s.W, point(m), d0).l >= s.d.h)
      h = m;
    else
      l = m;
  }
  I64 upper = h;
  l = 0;
  h = upper;
  for (int i = 0; i < 16; i++) {
    I64 m = (l + h) / 2;
    if (field(p, s.W, point(m), d0).h < s.d.l)
      l = m;
    else
      h = m;
  }
  I e(l, upper);
  auto q = range(s.W, e);
  I raw = (p.A - 2) * rat(1, 6) + (p.h + 2 * p.k * q.x) * e;
  if (raw.l < 0)
    return false;
  I diff = mx(0, d0 - raw);
  I pulse = q.w * diff / (1 + 6 * d0 + q.w * diff);
  if (pulse.h >= scale)
    return false;
  if (need_payoff) {
    I before = 2 * q.r + q.w * rat(1, 6) + (1 - q.x) * (1 - 2 * q.r) * (1 - q.r) * s.U;
    s.U = pulse + (1 - pulse) * before;
  }
  I W = (1 - pulse) * q.w - 6 * pulse;
  // The zero-core solo adjustment is nonnegative and can only reduce w.
  s.W = {std::max<I64>(0, W.l), std::min(q.w.h, W.h)};
  s.d = mx(d0, raw);
  return true;
}
bool tail(Params p, const Bounds& s) {
  I d0 = (p.A - 3) * rat(1, 12);
  for (int n = 0; n <= 16; n++) {
    I64 hi = s.d.h + n * scale / 16;
    Bounds b{{0, s.W.h}, {d0.l, hi}, 0};
    if (step(p, b) && b.d.h <= hi)
      return true;
  }
  return false;
}
bool certify(Params p, int denom) {
  I t = rat(1, denom);
  if (denom != 72) {
    Bounds b{14 * t, rat(8, 7), 0};
    bool crossed = false;
    for (int j = 0; j < 10; j++) {
      if (!step(p, b, true))
        return false;
      if ((b.U + (rat(10, 7) * b.d + rat(17, 42)) * b.W - 25 * t / (1 - 9 * t)).h < 0) {
        crossed = true;
        break;
      }
    }
    if (!crossed)
      return false;
  }
  for (int j = 0; j < 4; j++) {
    Bounds b{{(14 * t * rat(j, 4)).l, (14 * t * rat(j + 1, 4)).h}, rat(8, 7), 0};
    bool covered = false;
    for (int n = 0; n < 8; n++) {
      if (tail(p, b)) {
        covered = true;
        break;
      }
      if (!step(p, b))
        return false;
    }
    if (!covered)
      return false;
  }
  return true;
}
size_t simple(Params p) {
  auto [A, h, k] = p;
  auto B = (h - rat(14, 5) - A) * rat(1, 2), C = k + A + B;
  if (B.l >= 0)
    return 1;
  if (C.l >= 3 * scale || C.h <= rat(-3, 5).l || (B + C).h <= rat(-21, 5).l)
    return 1;
  if ((h + k + rat(7, 5)).h <= 0)
    return 1;
  if ((h + mx(0, k) * rat(1, 8)).h <= 0)
    return 2;
  if (h.l >= rat(2, 5).h || (h.l >= 0 && (h + k * rat(2, 9)).l >= 0))
    return 3;
  if ((A - 1 + (B - rat(6, 5)) * rat(4, 5) + mx(0, k - rat(42, 25)) * rat(1, 200)).h <= 0 &&
      B.h <= rat(6, 5).l)
    return 4;
  // Test both stationary rays at exact rational parameters. Near blank the
  // residuals have opposite signs. A zero between blank and the sample works.
  for (bool full : {false, true})
    for (int j = 1; j <= 16; j++) {
      I t = rat(j, 16) * (full ? rat(49, 68) : rat(1, 2));
      I x = t * (full ? rat(41, 49) : I(1)), y = t * (full ? rat(68, 49) : I(2)),
        z = t * (full ? rat(12, 49) : I(0));
      I absorb = 1 - (1 - x) * (1 - y) * (1 - z);
      I D = absorb * (A * x + B * y + k * x * y) * (1 - z) -
            t * (full ? rat(37, 245) : rat(-7, 5)) * (1 + 2 * absorb);
      if ((full && D.l >= 0) || (!full && D.h <= 0))
        return 1;
    }
  return 0;
}
std::array<int64_t, 7> counts{};
void cover(Params p, int depth) {
  size_t j = simple(p);
  if (j) {
    counts[j]++;
    return;
  }
  if (p.A.h - p.A.l <= scale && p.h.h - p.h.l <= scale / 4 && p.k.h - p.k.l <= scale / 2) {
    if (certify(p, 72)) {
      counts[5]++;
      return;
    }
    if (certify(p, 144)) {
      counts[6]++;
      return;
    }
  }
  if (depth > 54) {
    std::fprintf(stderr, "uncovered %lld %lld %lld\n", (long long)p.A.l, (long long)p.h.l,
                 (long long)p.k.l);
    std::exit(1);
  }
  Params q = p;
  int dim = 0;
  auto axis = [](Params& p, int d) -> I& { return d == 0 ? p.A : (d == 1 ? p.h : p.k); };
  const int weight[3] = {1, 4, 2};
  for (int j = 1; j < 3; j++)
    if ((axis(p, j).h - axis(p, j).l) * weight[j] > (axis(p, dim).h - axis(p, dim).l) * weight[dim])
      dim = j;
  I &a = axis(p, dim), &b = axis(q, dim);
  I64 mid = (a.l + a.h) / 2;
  a.h = mid;
  b.l = mid;
  cover(p, depth + 1);
  cover(q, depth + 1);
}
int main() {
  cover({{0, 16 * scale}, {-3 * scale / 5, 2 * scale / 5}, {-9 * scale / 5, 47 * scale / 10}}, 0);
  for (size_t i = 1; i < counts.size(); i++) std::printf("%zu %lld\n", i, (long long)counts[i]);
}
