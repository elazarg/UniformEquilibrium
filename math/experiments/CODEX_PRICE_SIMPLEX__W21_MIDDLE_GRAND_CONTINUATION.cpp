// A uniform interval continuation across the middle part of the W21 price lens.
// The W21 six-price nonstationary game note gives the equations and proof.
#include "CODEX_PRICE_SIMPLEX__W21_FIXED_INTERVAL.hpp"
#include <cmath>
#include <iostream>
#include <vector>

using RealVector = std::array<double, 4>;
using IntervalVector = std::array<Interval, 4>;
using Matrix = std::array<RealVector, 4>;

template <class T> struct Result {
  std::array<T, 4> field;
  T price, second_b_odds, second_u_odds, pair_a_margin, pair_b_margin;
};
template <class T> Result<T> fields(const std::array<T, 4> &z, T r, T th) {
  auto [S, X, Y, S1] = z;
  T s = S / T(10000), x = X / T(10000), t1 = Y / T(100), s1 = S1 / T(10000);
  // Main date. Its v odds are 1/th, with th=0 interpreted as sure v.
  T t = (T(8) - T(8) * s * th) / (T(33) - r * S / T(10) + T(3) * th);
  T v = T(100) * (T(4) * t - s - T(5) * x) / (X * S * t);
  T U = r * S * t / (T(10) * (T(1) + th) * (T(1) + s) * (T(1) + t));
  T V = (T(4) * t - s - T(5) * x) / ((T(1) + x) * (T(1) + s) * (T(1) + t));
  T A = T(88) * X / (T(100) * (T(1) + x) * (T(1) + th) * (T(1) + t));
  T B = T(439) * X * S / (T(25000) * (T(1) + x) * (T(1) + th) * (T(1) + s));
  // Other full date. Its next date is the main date.
  T y = (T(8) * s1 + T(3) * t1 + U) / (T(8) - T(33) * t1 + r * S1 * t1 / T(10));
  T x1 = (V + T(4) * t1 - s1) / (T(5) + T(100) * v * S1 * t1);
  // Pair date and its two original quiet-player margins.
  T P = T(20) * v * x1 * S1 * t1 / ((T(1) + x1) * (T(1) + s1) * (T(1) + t1));
  T Q = r * y * S1 * t1 / (T(80) * (T(1) + y) * (T(1) + s1) * (T(1) + t1));
  T A1 = T(8800) * x1 * y / ((T(1) + x1) * (T(1) + y) * (T(1) + t1));
  T B1 = T(878) * x1 * y * S1 / (T(5) * (T(1) + x1) * (T(1) + y) * (T(1) + s1));
  T D = (T(1) + P) * (T(1) + Q), Ap = (T(9) * (P + Q) + A1) / D,
    Bp = (-T(4) * P + Q + B1) / D;
  return {
      {{T(9) * (th * x + T(1)) - th * t + T(17400) * x * t + th * Ap -
            T(8800) * x,
        T(1) + th * (T(5) * s - T(4) * x + Bp) - T(439) * X * S / T(25000),
        T(9) * (x1 + y) - t1 + T(17400) * x1 * y * t1 + A - T(8800) * x1 * y,
        -T(4) * x1 + y + T(5) * s1 + B - T(878) * x1 * y * S1 / T(5)}},
      v,
      t1,
      x1,
      Ap - T(8800) * P * Q / D,
      Bp};
}
Interval operator-(Interval a) { return {-a.hi, -a.lo}; }
template <class T, int K> struct Jet {
  T v;
  std::array<T, K> d{};
  Jet(int a = 0) : v(T(a)) {}
  Jet(T a) : v(a) {}
};
template <class T, int K> Jet<T, K> operator+(Jet<T, K> a, Jet<T, K> b) {
  a.v = a.v + b.v;
  for (int k = 0; k < K; k++)
    a.d[k] = a.d[k] + b.d[k];
  return a;
}
template <class T, int K> Jet<T, K> operator-(Jet<T, K> a, Jet<T, K> b) {
  a.v = a.v - b.v;
  for (int k = 0; k < K; k++)
    a.d[k] = a.d[k] - b.d[k];
  return a;
}
template <class T, int K> Jet<T, K> operator-(Jet<T, K> a) {
  return Jet<T, K>(0) - a;
}
template <class T, int K> Jet<T, K> operator*(Jet<T, K> a, Jet<T, K> b) {
  for (int k = 0; k < K; k++)
    a.d[k] = a.d[k] * b.v + a.v * b.d[k];
  a.v = a.v * b.v;
  return a;
}
template <class T, int K> Jet<T, K> operator/(Jet<T, K> a, Jet<T, K> b) {
  a.v = a.v / b.v;
  for (int k = 0; k < K; k++)
    a.d[k] = (a.d[k] - a.v * b.d[k]) / b.v;
  return a;
}
template <class T> using J4 = Jet<T, 4>;
template <class T> auto derivatives(const std::array<T, 4> &z, T r, T theta) {
  std::array<J4<T>, 4> a;
  for (int i = 0; i < 4; i++) {
    a[i] = J4<T>(z[i]);
    a[i].d[i] = T(1);
  }
  return fields(a, J4<T>(r), J4<T>(theta));
}
Matrix inverse(Matrix a) {
  Matrix b{};
  for (int i = 0; i < 4; i++)
    b[i][i] = 1;
  for (int i = 0; i < 4; i++) {
    int j = i;
    for (int h = i + 1; h < 4; h++)
      if (std::abs(a[h][i]) > std::abs(a[j][i]))
        j = h;
    std::swap(a[i], a[j]);
    std::swap(b[i], b[j]);
    double c = a[i][i];
    for (int k = 0; k < 4; k++) {
      a[i][k] /= c;
      b[i][k] /= c;
    }
    for (int h = 0; h < 4; h++)
      if (h != i) {
        c = a[h][i];
        for (int k = 0; k < 4; k++) {
          a[h][k] -= c * a[i][k];
          b[h][k] -= c * b[i][k];
        }
      }
  }
  return b;
}
RealVector newton(RealVector z, double r, double t) {
  for (int k = 0; k < 12; k++) {
    auto res = derivatives(z, r, t);
    Matrix M{};
    for (int i = 0; i < 4; i++)
      M[i] = res.field[i].d;
    auto inv = inverse(M);
    for (int i = 0; i < 4; i++)
      for (int j = 0; j < 4; j++)
        z[i] -= inv[i][j] * res.field[j].v;
  }
  return z;
}
Interval rounded_point(double z) {
  if (!std::isfinite(z) || std::abs(z) > 1e5)
    throw std::runtime_error("bad numerical guide");
  Integer j = llround(scale * z);
  return {j, j};
}
double midpoint(Interval x) { return (x.lo + x.hi) / (2. * scale); }
Interval hull(Interval a, Interval b) {
  return {std::min(a.lo, b.lo), std::max(a.hi, b.hi)};
}
Integer absmax(Interval x) { return narrow(std::max(-Wide(x.lo), Wide(x.hi))); }
using Cell = std::array<IntervalVector, 4>;
// Enclose the residual along the bilinear guide in the two parameter
// directions. Enclose the Newton derivative separately on the full tube.
bool prove(const Cell &corners, Interval r, Interval th, IntervalVector radius,
           bool endpoint) {
  Interval rp{floor_ratio(r.lo + r.hi, 2), ceil_ratio(r.lo + r.hi, 2)},
      tp{floor_ratio(th.lo + th.hi, 2), ceil_ratio(th.lo + th.hi, 2)};
  Interval r_width =
      r.hi == r.lo ? Interval(1) : Interval{r.hi - r.lo, r.hi - r.lo};
  Interval theta_width =
      th.hi == th.lo ? Interval(1) : Interval{th.hi - th.lo, th.hi - th.lo};
  IntervalVector c, guide_center, x;
  std::array<Jet<Interval, 2>, 4> guide_jet;
  for (int i = 0; i < 4; i++) {
    c[i] = hull(hull(corners[0][i], corners[1][i]),
                hull(corners[2][i], corners[3][i]));
    guide_center[i] =
        (corners[0][i] + corners[1][i] + corners[2][i] + corners[3][i]) / 4;
    x[i] = c[i] + Interval{-radius[i].hi, radius[i].hi};
    if (x[i].lo <= 0)
      return false;
    guide_jet[i].v = c[i];
    guide_jet[i].d[0] =
        hull(corners[1][i] - corners[0][i], corners[3][i] - corners[2][i]) /
        r_width;
    guide_jet[i].d[1] =
        hull(corners[2][i] - corners[0][i], corners[3][i] - corners[1][i]) /
        theta_width;
  }
  if ((Interval(1) - th * x[0] / 10000).lo <= 0)
    return false;
  auto j = derivatives(x, r, th);
  if (j.second_b_odds.v.lo <= 0 || j.second_u_odds.v.lo <= 0 ||
      j.price.v.lo <= 0 || j.pair_b_margin.v.lo <= 0 ||
      j.pair_a_margin.v.lo <= 0)
    return false;
  RealVector z{};
  for (int i = 0; i < 4; i++)
    z[i] = midpoint(guide_center[i]);
  // The floating-point inverse only proposes a rational preconditioner.
  auto jm = derivatives(z, midpoint(r), midpoint(th));
  Matrix M{};
  for (int i = 0; i < 4; i++)
    M[i] = jm.field[i].d;
  M = inverse(M);
  auto center_fields = fields(guide_center, rp, tp);
  Jet<Interval, 2> rj(r), tj(th);
  rj.d[0] = 1;
  tj.d[1] = 1;
  auto p = fields(guide_jet, rj, tj);
  for (int i = 0; i < 4; i++) {
    Interval co = 0, rr = 0, tt = 0;
    for (int h = 0; h < 4; h++) {
      auto mh = rounded_point(M[i][h]);
      co = co + mh * center_fields.field[h];
      rr = rr + mh * p.field[h].d[0];
      tt = tt + mh * p.field[h].d[1];
    }
    Interval guide_error = co + rr * (r - rp) + tt * (th - tp);
    Integer derivative_bound = 0;
    for (int k = 0; k < 4; k++) {
      Interval L = i == k ? 1 : 0;
      for (int h = 0; h < 4; h++)
        L = L - rounded_point(M[i][h]) * j.field[h].d[k];
      derivative_bound += ceil_ratio(Wide(absmax(L)) * radius[k].hi, scale);
    }
    if (derivative_bound * 10 > 8 * radius[i].lo ||
        absmax(guide_error) + derivative_bound >= radius[i].lo)
      return false;
  }
  if (endpoint) {
    Interval v = center_fields.price + p.price.d[0] * (r - rp) +
                 p.price.d[1] * (th - tp);
    for (int k = 0; k < 4; k++)
      v = v + j.price.d[k] * Interval{-radius[k].hi, radius[k].hi};
    if (v.hi >=
        (r.lo >= 10 * scale ? fraction(6685, 1000) : fraction(6678, 1000)).lo)
      return false;
  }
  return true;
}
IntervalVector average_nodes(const IntervalVector &a, const IntervalVector &b) {
  IntervalVector z;
  for (int i = 0; i < 4; i++)
    z[i] = (a[i] + b[i]) / 2;
  return z;
}
int certify(const Cell &c, Interval r, Interval t, IntervalVector radius,
            bool endpoint, int depth = 0) {
  if (prove(c, r, t, radius, endpoint))
    return 1;
  if (depth >= 20) {
    std::cout << "bad " << midpoint(r) << " " << midpoint(t)
              << " endpoint=" << endpoint << std::endl;
    return -1;
  }
  // Check the parameter midpoint is represented exactly. Rounded node
  // intervals enclose the original bilinear guide at that exact midpoint.
  if (endpoint || depth % 2 == 0) {
    auto m = (r.lo + r.hi) / 2;
    if (2 * m != r.lo + r.hi)
      throw std::runtime_error("grid split");
    IntervalVector a = average_nodes(c[0], c[1]), b = average_nodes(c[2], c[3]);
    int k =
        certify({c[0], a, c[2], b}, {r.lo, m}, t, radius, endpoint, depth + 1);
    if (k < 0)
      return k;
    int l =
        certify({a, c[1], b, c[3]}, {m, r.hi}, t, radius, endpoint, depth + 1);
    return l < 0 ? l : k + l;
  } else {
    auto m = (t.lo + t.hi) / 2;
    if (2 * m != t.lo + t.hi)
      throw std::runtime_error("theta split");
    IntervalVector a = average_nodes(c[0], c[2]), b = average_nodes(c[1], c[3]);
    int k =
        certify({c[0], c[1], a, b}, r, {t.lo, m}, radius, endpoint, depth + 1);
    if (k < 0)
      return k;
    int l =
        certify({a, b, c[2], c[3]}, r, {m, t.hi}, radius, endpoint, depth + 1);
    return l < 0 ? l : k + l;
  }
}
Interval r_node(int i) { return 5 + fraction(i, 10); }
Interval theta_node(int j) { return fraction(j, 250); }
int main() {
  constexpr int nr = 60, nt = 80;
  std::vector<std::vector<IntervalVector>> grid(
      nr + 1, std::vector<IntervalVector>(nt + 1));
  RealVector base = {2.66, 21.37, 1.5, 3.04};
  for (int i = 0; i <= nr; i++) {
    double r = midpoint(r_node(i));
    if (i == 0)
      for (double g = 10.; g >= 5; g -= .05)
        base = newton(base, g, 0);
    base = newton(base, r, 0);
    auto v = base;
    for (int j = 0; j <= nt; j++) {
      double t = midpoint(theta_node(j));
      v = newton(v, r, t);
      for (int k = 0; k < 4; k++)
        grid[i][j][k] = rounded_point(v[k]);
    }
  }
  int good = 0, ends = 0;
  IntervalVector radius = {fraction(2, 1000), fraction(2, 100),
                           fraction(1, 1000), fraction(2, 1000)};
  IntervalVector fine = {fraction(1, 10000), fraction(8, 10000),
                         fraction(2, 10000), fraction(2, 10000)};
  for (int i = 0; i < nr; i++)
    for (int j = 0; j < nt; j++) {
      Cell c = {grid[i][j], grid[i + 1][j], grid[i][j + 1], grid[i + 1][j + 1]};
      Interval r = {r_node(i).lo, r_node(i + 1).hi},
               t = {theta_node(j).lo, theta_node(j + 1).hi};
      int n = certify(c, r, t, radius, false);
      if (n < 0)
        return 2;
      good += n;
      if (j + 1 == nt) {
        c = {c[2], c[3], c[2], c[3]};
        int b = certify(c, r, {t.hi, t.hi}, fine, true);
        if (b < 0)
          return 3;
        ends += b;
      }
    }
  std::cout << "main=" << good << " ends=" << ends << std::endl;
}
