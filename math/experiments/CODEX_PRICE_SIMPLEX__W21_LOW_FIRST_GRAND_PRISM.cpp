// Build and run as described in the W21 six-price nonstationary game note.
#include "CODEX_PRICE_SIMPLEX__W21_FIXED_INTERVAL.hpp"
#include <iostream>

using Box = std::array<Interval, 5>;
struct Fields {
  Interval entrant, outsider, pair_entrant, pair_outsider, solo_entrant;
};
Fields evaluate(const Box &box) {
  const auto [y, S, r, v, p_scaled] = box;
  const Interval p = p_scaled / 1000, s = S / 10000, delta = 8 * s + 3 * p;
  const Interval H = 3 + 33 * y - r * y * S / 10;
  const Interval t = (8 * y - delta) / H;
  const Interval D = 5 + 100 * v * S * t, x = (4 * t - s + 4 * p) / D;
  if (t.lo <= 0 || x.lo <= 0)
    throw std::domain_error("nonpositive main odds");

  const Interval P = 20 * v * x * S * t / ((1 + x) * (1 + s) * (1 + t));
  const Interval Q = r * y * S * t / (80 * (1 + y) * (1 + s) * (1 + t));
  const Interval A = 8800 * x * y / ((1 + x) * (1 + y) * (1 + t));
  const Interval pair_blank_inverse = (1 + P) * (1 + Q);
  const Interval pair_a = (9 * (P + Q) + A) / pair_blank_inverse;

  // Expand B - 4P before interval evaluation. Its two terms nearly agree.
  const Interval b_difference =
      (y * (fraction(2634, 5) - 640 * v + (fraction(35998, 5) - 640 * v) * y -
            fraction(439, 25) * r * y * S) +
       delta * (80 * v * (1 + y) - fraction(878, 5) * y)) /
      ((1 + y) * (H + 8 * y - delta));
  const Interval pair_b =
      (Q + x * S * b_difference / ((1 + x) * (1 + s))) / pair_blank_inverse;
  // D * (1 - 175.6 x S) gives the following cancellation in the main b field.
  const Interval b_singletons = 5 + (100 * v - fraction(3512, 5)) * S * t +
                                fraction(878, 5) * S * (s - 4 * p);
  const Interval solo_a = (1 - p) * pair_a - p;
  return {9 * (x + y) - t + 17400 * x * y * t + solo_a - 8800 * x * y,
          5 * s - 4 * x + y * b_singletons / D + (1 - p) * pair_b,
          pair_a - 8800 * P * Q / pair_blank_inverse, pair_b, solo_a};
}

enum Test {
  LowEntrant,
  HighEntrant,
  LowOutsider,
  HighOutsider,
  Guards,
  SoloUpper
};
Wide margin(const Fields &v, Test test) {
  switch (test) {
  case LowEntrant:
    return -Wide(v.entrant.hi);
  case HighEntrant:
    return v.entrant.lo;
  case LowOutsider:
    return -Wide(v.outsider.hi);
  case HighOutsider:
    return v.outsider.lo;
  case SoloUpper:
    // A strict inequality in either direction excludes a simultaneous zero.
    return std::max({Wide(v.pair_outsider.lo), -Wide(v.entrant.hi) / 100,
                     Wide(v.entrant.lo) / 100, -Wide(v.outsider.hi),
                     Wide(v.outsider.lo)});
  case Guards:
    return std::max({Wide(std::min(v.pair_entrant.lo, v.solo_entrant.lo)),
                     -Wide(v.entrant.hi), Wide(v.entrant.lo),
                     -Wide(v.outsider.hi) * 100, Wide(v.outsider.lo) * 100});
  }
  throw std::logic_error("unknown test");
}
std::pair<Box, Box> halves(const Box &b, int i, Integer middle) {
  Box left = b, right = b;
  left[i].hi = middle;
  right[i].lo = middle;
  return {left, right};
}
std::uint64_t verify(const Box &box, Test test, int depth = 0) {
  if (margin(evaluate(box), test) > 0)
    return 1;
  if (depth > 75)
    throw std::runtime_error("subdivision depth");
  // Choose the bisection with the best aggregate bound. This choice cannot
  // certify a cell; both closed children are independently checked.
  int best_axis = -1;
  Wide best_score = 0;
  Integer best_mid = 0;
  for (int i = 0; i < 5; i++) {
    const Integer middle = box[i].lo + (box[i].hi - box[i].lo) / 2;
    if (middle == box[i].lo)
      continue;
    auto [left, right] = halves(box, i, middle);
    const Wide score =
        margin(evaluate(left), test) + margin(evaluate(right), test);
    if (best_axis < 0 || score > best_score) {
      best_axis = i;
      best_mid = middle;
      best_score = score;
    }
  }
  if (best_axis < 0)
    throw std::runtime_error("unresolved singleton");
  auto [left, right] = halves(box, best_axis, best_mid);
  return verify(left, test, depth + 1) + verify(right, test, depth + 1);
}
int main() {
  const Box all = {Interval{fraction(13, 10).lo, fraction(215, 100).hi},
                   Interval{fraction(114, 100).lo, fraction(19, 10).hi},
                   Interval{0, 5 * scale},
                   Interval{fraction(6675, 1000).lo, fraction(6953, 1000).hi},
                   Interval{0, fraction(8, 10).hi}};
  for (Test test : {LowEntrant, HighEntrant, LowOutsider, HighOutsider, Guards,
                    SoloUpper}) {
    Box box = all;
    if (test == LowEntrant)
      box[1].hi = box[1].lo;
    if (test == HighEntrant)
      box[1].lo = box[1].hi;
    if (test == LowOutsider)
      box[0].hi = box[0].lo;
    if (test == HighOutsider)
      box[0].lo = box[0].hi;
    if (test == SoloUpper)
      box[4].lo = box[4].hi;
    std::cout << verify(box, test) << " rational leaves passed\n";
  }
}
