// Outward-rounded fixed-denominator intervals for the W21 price certificates.
#pragma once

#include <algorithm>
#include <array>
#include <cstdint>
#include <limits>
#include <stdexcept>

using Integer = std::int64_t;
using Wide = __int128_t;
constexpr Integer scale = 10000000000LL;
Integer narrow(Wide n) {
  if (n < std::numeric_limits<Integer>::min() ||
      n > std::numeric_limits<Integer>::max())
    throw std::overflow_error("interval limit");
  return static_cast<Integer>(n);
}
Integer floor_ratio(Wide numerator, Wide denominator) {
  return narrow(numerator / denominator - (numerator % denominator < 0));
}
Integer ceil_ratio(Wide numerator, Wide denominator) {
  return narrow(numerator / denominator + (numerator % denominator > 0));
}
struct Interval {
  Integer lo, hi;
  Interval(int value = 0) : lo(value * scale), hi(value * scale) {}
  Interval(Integer lower, Integer upper) : lo(lower), hi(upper) {}
};
Interval operator+(Interval a, Interval b) {
  return {narrow(Wide(a.lo) + b.lo), narrow(Wide(a.hi) + b.hi)};
}
Interval operator-(Interval a, Interval b) {
  return {narrow(Wide(a.lo) - b.hi), narrow(Wide(a.hi) - b.lo)};
}
Interval operator*(Interval a, Interval b) {
  const std::array<Wide, 4> products{Wide(a.lo) * b.lo, Wide(a.lo) * b.hi,
                                     Wide(a.hi) * b.lo, Wide(a.hi) * b.hi};
  auto [lower, upper] = std::minmax_element(products.begin(), products.end());
  return {floor_ratio(*lower, scale), ceil_ratio(*upper, scale)};
}
Interval operator/(Interval a, Interval b) {
  if (b.lo <= 0)
    throw std::domain_error("nonpositive denominator");
  return {floor_ratio(Wide(a.lo) * scale, a.lo < 0 ? b.lo : b.hi),
          ceil_ratio(Wide(a.hi) * scale, a.hi < 0 ? b.hi : b.lo)};
}
Interval fraction(int a, int b) { return Interval(a) / Interval(b); }
