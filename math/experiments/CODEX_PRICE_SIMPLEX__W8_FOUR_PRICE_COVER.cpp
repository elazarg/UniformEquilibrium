// Exact cover for the W8 joining cube at arbitrary passive price.
// See CODEX_PRICE_SIMPLEX__A_BOUNDED_JOINING_CUBE_AT_EVERY_PASSIVE_PRICE.md.
// The outward fixed-point interval kernel and corrected-race step are adapted
// from CODEX_PRICE_SIMPLEX__W8_VARIABLE_EDGE.cpp. No input files are needed.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string_view>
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
I rat(int a, int b) {
  return {floorq(Wide(a) * scale, b), ceilq(Wide(a) * scale, b)};
}
I operator+(I a, I b) { return {a.l + b.l, a.h + b.h}; }
I operator-(I a, I b) { return {a.l - b.h, a.h - b.l}; }
I operator*(I a, I b) {
  auto q = {Wide(a.l) * b.l, Wide(a.l) * b.h, Wide(a.h) * b.l, Wide(a.h) * b.h};
  return {floorq(std::min(q), scale), ceilq(std::max(q), scale)};
}
I operator/(I a, I b) {
  assert(b.l > 0);
  return a *
         I(floorq(Wide(scale) * scale, b.h), ceilq(Wide(scale) * scale, b.l));
}
I mx(I a, I b) { return {std::max(a.l, b.l), std::max(a.h, b.h)}; }
I sqroot(I a) {
  auto isqrt = [](Wide q) {
    assert(q >= 0);
    I64 n = I64(std::sqrt((long double)q));
    while (Wide(n) * n > q)
      --n;
    while (Wide(n + 1) * (n + 1) <= q)
      ++n;
    return n;
  };
  return {isqrt(Wide(scale) * a.l), isqrt(Wide(scale) * a.h) + 1};
}
struct Params {
  I u, alpha, C, delta;
  bool negative_tail = false;
};
struct Bounds {
  I W, d, U;
};
struct Hazards {
  I w, x, r;
};
Hazards single(I W, I e) {
  I c = 2 + W * (2 * e + rat(1, 6));
  I w = (2 * W) /
        (c + sqroot(4 + 4 * W * (2 * e + rat(1, 6)) + W * W * rat(1, 36)));
  return {w, (e + rat(1, 6)) * w, e * w};
}
Hazards range(I W, I e) {
  auto lo = single(point(W.l), point(e.l)), hi = single(point(W.h), point(e.h));
  return {
      {single(point(W.l), point(e.h)).w.l, single(point(W.h), point(e.l)).w.h},
      {lo.x.l, hi.x.h},
      {lo.r.l, hi.r.h}};
}
I field(Params p, I W, I e, I d0) {
  auto q = range(W, e);
  return (1 - q.r) / (1 - 2 * q.r) *
         (d0 + (p.alpha + rat(7, 5) +
                2 * mx(p.C - p.delta, 0 - rat(7, 5) - p.alpha) * q.x) *
                   e * rat(1, 2));
}
bool step(Params p, Bounds &s, bool need_payoff = false) {
  I d0 = (p.u - 1) * rat(1, 12);
  if (d0.l <= 0)
    return false;
  auto valid = [&](I e) {
    auto q = range(s.W, e);
    return q.r.h < scale / 2 &&
           (p.alpha + rat(7, 5) +
            2 *
                I(std::min<I64>(0,
                                mx(p.C - p.delta, 0 - rat(7, 5) - p.alpha).l),
                  0) *
                (q.x + q.r))
                   .l > 0;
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
  for (int i = 0; i < 16 && !p.negative_tail; i++) {
    I64 m = (l + h) / 2;
    if (field(p, s.W, point(m), d0).h < s.d.l)
      l = m;
    else
      h = m;
  }
  I e(l, upper);
  auto q = range(s.W, e);
  I raw = (p.u) * rat(1, 6) + (p.alpha + 2 * p.C * q.x) * e;
  if (raw.l < 0)
    return false;
  I diff = mx(0, d0 - raw);
  I pulse = q.w * diff / (1 + 6 * d0 + q.w * diff);
  if (pulse.h >= scale)
    return false;
  if (need_payoff) {
    I before =
        2 * q.r + q.w * rat(1, 6) + (1 - q.x) * (1 - 2 * q.r) * (1 - q.r) * s.U;
    s.U = pulse + (1 - pulse) * before;
  }
  I W = (1 - pulse) * q.w - 6 * pulse;
  // The zero-core solo adjustment is nonnegative and can only reduce w.
  s.W = {std::max<I64>(0, W.l), std::min(q.w.h, W.h)};
  s.d = mx(d0, raw);
  return true;
}
bool tail(Params p, const Bounds &s) {
  I d0 = (p.u - 1) * rat(1, 12);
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
  if (!p.negative_tail) {
    Bounds b{14 * t, rat(8, 7), 0};
    bool crossed = false;
    for (int j = 0; j < 10; j++) {
      if (!step(p, b, true))
        return false;
      // Tail x is at most (8+1/6)W/2 because every bracket has e<=8.
      I coeff = rat(7, 5) - mx(0, p.delta) * b.W * (8 + rat(1, 6));
      if (coeff.l > 0 && (b.U + 2 * (b.d + rat(1, 6)) * b.W / coeff +
                          b.W * rat(1, 6) - 25 * t / (1 - 9 * t))
                                 .h < 0) {
        crossed = true;
        break;
      }
    }
    if (!crossed)
      return false;
  }
  for (int j = 0; j < 4; j++) {
    Bounds b{
        {(14 * t * rat(j, 4)).l, (14 * t * rat(j + 1, 4)).h}, rat(8, 7), 0};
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

struct First {
  I gap, sur;
};
bool first_pulse(Params p, I r, First &o, bool interval) {
  I u = p.u, h = p.alpha, C = p.C, delta = p.delta;
  if (u.l <= 0)
    return false;
  I B = (0 - h - 2 * C * r) / (u + 2 * C * r);
  if (B.l < 0)
    return false;
  I b = B * r, x = r + b;
  if (x.h >= scale || 2 * r.h >= scale)
    return false;
  I U = 1 - x, J = U * (1 - 2 * r) * (1 - r);
  I I1 = 12 * B / (U * (1 - r)),
    D1 = (rat(7, 5) - 2 * delta * r - (1 + 2 * delta * r) * B) /
         (U * (1 - 2 * r));
  if (D1.l < 0)
    return false;
  I I0 = r * I1, D = r * D1, den = 110 + 16 * I0 - 54 * b - (14 - 54 * b) * D;
  if (den.l <= 0)
    return false;
  I t1 = (6 * (1 + b) * D1 - 6 * B + I1) / den, t = r * t1;
  if (t1.l <= 0 || 9 * t.h >= scale)
    return false;
  I W1 = 14 * t1 + 6 * B * (1 - 9 * t), W = r * W1;
  o.gap = W1 - I1;
  if (!interval) {
    I l1 = o.gap / (6 + W);
    o.sur = 2 + B + J * l1 - 25 * t1 / (1 - 9 * t);
  }
  return true;
}
bool pathcheck(Params p, I r, int depth) {
  First v;
  bool ok = first_pulse(p, r, v, true);
  if (ok && v.gap.l >= 0)
    return true;
  if (depth >= 10 || (ok && v.gap.h < 0))
    return false;
  auto mid = (r.l + r.h) / 2;
  return pathcheck(p, {r.l, mid}, depth + 1) &&
         pathcheck(p, {mid, r.h}, depth + 1);
}
bool floating_word(Params p) {
  if (p.u.l < scale || p.alpha.h > 0 ||
      (0 - p.alpha - rat(49, 275) * p.u).h >= 0)
    return false;
  for (int j = 1; j <= 24; j++) {
    I r = rat(j, 100);
    if ((p.alpha + 2 * p.C * r).h > 0)
      break;
    First end;
    if (!first_pulse(p, r, end, false) || end.sur.h >= 0 || end.gap.l < 0)
      continue;
    if (pathcheck(p, {0, r.h}, 0))
      return true;
  }
  return false;
}
I seam_difference(I Y, I K) {
  I X = 275 * Y / (162 - 35 * K * Y), s = 6 * (2 * Y - X) / 7,
    p = (Y + 2 * s * rat(1, 3)) / (1 - s);
  return (Y + 3 * X + rat(14, 5) * X * Y) / ((1 + X) * (1 + Y)) -
         5 * p / (1 - p);
}
bool quiet_arm(Params p) {
  I K = (p.delta - rat(14, 5)) * rat(1, 5), v = (p.alpha - p.u) * rat(1, 2);
  if (v.h >= rat(18, 5).l)
    return false;
  I64 bounds[2];
  for (int i = 0; i < 2; i++) {
    I64 lo = 9 * scale / 1000, hi = 13 * scale / 1000;
    I k = point(i ? K.h : K.l);
    for (int j = 0; j < 12; j++) {
      I64 m = (lo + hi) / 2;
      I s = seam_difference(point(m), k);
      if (s.l > 0)
        lo = m;
      else if (s.h < 0)
        hi = m;
      else
        break;
    }
    bounds[i] = i ? hi : lo;
  }
  if (bounds[1] < bounds[0])
    return false;
  I Y(bounds[0], bounds[1]), X = 275 * Y / (162 - 35 * K * Y), y = X / (4 + X),
                             x = Y / (2 + Y);
  I g = 275 * (2 + Y) / (648 + (275 - 140 * K) * Y), cross = p.C + 3 * K;
  if ((1 + p.u * (1 - g * rat(1, 2)) + p.alpha * g * rat(1, 2) -
       rat(18, 5) * g + cross * y)
          .h > 0)
    return false;
  I g2 = g * 3 * (2 + x) / (4 + 3 * y);
  return (1 + p.u * (1 - g2 * rat(1, 2)) + p.alpha * g2 * rat(1, 2) -
          rat(18, 5) * g2 + mx(0, cross) * y)
             .h <= 0;
}
#include "CODEX_PRICE_SIMPLEX__W8_FINITE_CALENDAR.hpp"

std::array<long, 8> counts{};
int elementary_case(Params p, bool radius_four) {
  I u = p.u, h = p.alpha, C = p.C, delta = p.delta, k = delta - rat(1, 5),
    v = (h - u) * rat(1, 2), z = C + (u + h) * rat(1, 2);
  if (z.l > (radius_four ? I(4) : rat(15, 4)).h || h.l >= 0 || (h + C).h <= 0 ||
      z.h <= k.l)
    return 1;
  I g = rat(211, 250);
  if (v.h <= rat(18, 5).l &&
      (u * (1 - g * rat(1, 2)) + h * g * rat(1, 2) + 1 - rat(18, 5) * g +
       mx(0, C + 3 * (delta - rat(14, 5)) * rat(1, 5)) * rat(3, 500))
              .h <= 0)
    return 2;
  for (int j = 1; j <= 14; j++) {
    I r = rat(j, 28), H = (1 - r) * (1 - 2 * r);
    if (((1 - H) * (h + 2 * C * r) + rat(7, 5) - 2 * delta * r).h <= 0)
      return 3;
  }
  if (delta.h <= rat(7, 5).l && (h + rat(1, 4) * C).h <= 0)
    return 4;
  if (delta.h <= rat(7, 5).l && C.l > 0) {
    I r = (0 - h) / (2 * C);
    if (r.l > 0 && r.h < scale / 2) {
      I H = (1 - r) * (1 - 2 * r), d = (rat(7, 5) - 2 * delta * r) * r / H;
      if (d.l >= rat(2035, 10183).h || (delta.h <= 0 && d.l >= rat(55, 619).h))
        return 4;
      if (d.h < scale &&
          (2 * r + rat(7, 55) * (1 - r) * H * d - 75 * d / (55 - 34 * d)).h <=
              0)
        return 4;
    }
  }
  return 0;
}
void cover(Params p, int depth, bool radius_four = false) {
  int s = elementary_case(p, radius_four);
  if (s) {
    counts[s]++;
    return;
  }
  if (p.u.h - p.u.l <= scale && p.alpha.h - p.alpha.l <= scale / 2 &&
      quiet_arm(p)) {
    counts[2]++;
    return;
  }
  if (p.u.h - p.u.l <= scale && p.alpha.h - p.alpha.l <= scale / 2 &&
      floating_word(p)) {
    counts[6]++;
    return;
  }
  if (radius_four && depth >= 17 &&
      finite_calendar_certificate::finite_calendar(p)) {
    counts[7]++;
    return;
  }
  if (p.u.h - p.u.l <= scale / 2 && p.alpha.h - p.alpha.l <= scale / 4 &&
      p.C.h - p.C.l <= scale / 2 && p.delta.h - p.delta.l <= scale / 2) {
    for (int denom : {72, 144, 48, 36, 96, 54})
      if (certify(p, denom)) {
        counts[5]++;
        return;
      }
  }
  if (depth > 78) {
    printf("uncovered u %g h %g C %g delta %g\n", double(p.u.l) / scale,
           double(p.alpha.l) / scale, double(p.C.l) / scale,
           double(p.delta.l) / scale);
    exit(2);
  }
  Params q = p;
  auto axis = [](Params &p, int d) -> I & {
    return d == 0 ? p.u : d == 1 ? p.alpha : d == 2 ? p.C : p.delta;
  };
  int dim = 0;
  const int weight[] = {1, 4, 1, 1};
  for (int j = 1; j < 4; j++)
    if ((axis(p, j).h - axis(p, j).l) * weight[j] >
        (axis(p, dim).h - axis(p, dim).l) * weight[dim])
      dim = j;
  I &a = axis(p, dim), &b = axis(q, dim);
  auto mid = (a.l + a.h) / 2;
  a.h = mid;
  b.l = mid;
  cover(p, depth + 1, radius_four);
  cover(q, depth + 1, radius_four);
}
int main(int argc, char **argv) {
  bool radius_four = argc == 2 && std::string_view(argv[1]) == "4";
  if (argc != 1 && !radius_four) {
    std::fputs("Use no argument for 15/4, or 4 for the larger cover.\n",
               stderr);
    return 2;
  }
  Params negative{{338 * scale / 100, 4 * scale},
                  {-285 * scale / 1000, 0},
                  {0, 285 * scale / 100},
                  rat(-355, 100),
                  true};
  if (!certify(negative, 72)) {
    std::fputs("Uncovered negative-price tail.\n", stderr);
    return 2;
  }
  if (radius_four) {
    cover({{339 * scale / 100, 4 * scale},
           {-85 * scale / 100, 0},
           {0, 275 * scale / 100},
           {-38 * scale / 10, 42 * scale / 10}},
          0, true);
  } else
    cover({{337 * scale / 100, 375 * scale / 100},
           {-46 * scale / 100, 0},
           {0, 24 * scale / 10},
           {-355 * scale / 100, 395 * scale / 100}},
          0);
  for (std::size_t n = 1; n < (radius_four ? counts.size() : counts.size() - 1);
       n++)
    std::printf("%zu %ld\n", n, counts[n]);
  std::puts("Negative-price tail: one closed box.");
}
