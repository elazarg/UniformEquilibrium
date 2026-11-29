// Finite W8 calendar proposals and parameterized Brouwer certificates.
// Included by CODEX_PRICE_SIMPLEX__W8_FOUR_PRICE_COVER.cpp after its interval
// kernel.
#pragma once
namespace finite_calendar_certificate {
// Floating-point Newton iteration proposes a point in the two core coordinates.
struct Prices {
  double A, B, C, pass;
  double a() const { return A; }
  double b() const { return B; }
  double h() const { return A + 2 * B; }
  double k() const { return C - A - B; }
  double delta() const { return pass + .2; }
};
struct Residual {
  double first, second;
};

// The first two values are the current values of players 0 and 1.
bool word(const Prices &p, int dates, double f, double g, bool guards,
          Residual &residual) {
  double f0 = f, g0 = g;
  double z = 0;
  double survival = 1, passive2 = 0;
  for (int j = 0; j < dates; ++j) {
    double c = (p.a() * g + p.b() * f) / 6 + p.k() * g * f / 36 - z;
    double linear = p.h() + p.k() * (g / 3 + f / 6);
    if (linear < 0 && c < 0)
      c = 0;
    double discriminant = linear * linear - 8 * p.k() * c;
    if (discriminant < 0)
      return false;
    double divisor = linear + std::copysign(std::sqrt(discriminant), linear);
    if (std::abs(divisor) < 1e-13)
      return false;
    double r = -2 * c / divisor, x = r + g / 6, y = 2 * r + f / 6;
    if (guards &&
        (r < 0 || std::min(x, y) < 1e-8 || std::max({r, x, y}) > 1 - 1e-8))
      return false;
    passive2 += survival * (x + 3 * y - 5 * r);
    survival *= (1 - x) * (1 - y) * (1 - r);
    f = (4. / 3.) * f / ((1 - y) * (1 - r));
    g = 2 * g / ((1 - x) * (1 - r));
    z = (z - x + 1.2 * y - p.delta() * x * y) / ((1 - x) * (1 - y));
    if (std::max({std::abs(f), std::abs(g), std::abs(z)}) > 100)
      return false;
  }
  double s, pulse;
  s = z / 4;
  pulse = passive2 / (5 + passive2);
  double both_wait = (1 - pulse) * (1 - s);
  residual = {f - both_wait * f0 - 4 * pulse * (1 - s) + 5 * s,
              g - both_wait * g0 - 6 * pulse * (1 - s) + 4 * s};
  return (!guards ||
          (std::min(s, pulse) > 1e-8 && std::max(s, pulse) < 1 - 1e-8)) &&
         std::isfinite(residual.first) && std::isfinite(residual.second);
}

double norm(Residual value) {
  return std::abs(value.first) + std::abs(value.second);
}

bool solve_word(const Prices &p, int dates, double &f_out, double &g_out,
                double f, double g) {
  constexpr double step = 1e-7;
  Residual old, first, second, next;
  for (int j = 0; j < 36; ++j) {
    if (!word(p, dates, f, g, false, old))
      return false;
    if (norm(old) < 1e-12) {
      bool ok = std::min(f, g) > 1e-6 && word(p, dates, f, g, true, old);
      f_out = f;
      g_out = g;
      return ok;
    }
    if (!word(p, dates, f + step, g, false, first) ||
        !word(p, dates, f, g + step, false, second))
      return false;
    double a = first.first - old.first, b = second.first - old.first;
    double c = first.second - old.second, d = second.second - old.second;
    double determinant = a * d - b * c;
    if (std::abs(determinant) < 1e-32)
      return false;
    double df = step * (d * old.first - b * old.second) / determinant;
    double dg = step * (a * old.second - c * old.first) / determinant;
    bool decreased = false;
    for (double scale = 1; scale > 1e-6; scale *= .5) {
      double ff = f - scale * df, gg = g - scale * dg;
      if (std::min(ff, gg) <= 0 || std::max(ff, gg) > 1)
        continue;
      if (word(p, dates, ff, gg, false, next) && norm(next) < norm(old)) {
        f = ff;
        g = gg;
        decreased = true;
        break;
      }
    }
    if (!decreased)
      return false;
  }
  return false;
}

// Only the integer interval verification below can accept a price box.
struct Failed {};
void reject() { throw Failed{}; }
I divs(I a, I b) {
  if (b.h < 0)
    return (0 - a) / (0 - b);
  if (b.l <= 0)
    reject();
  return a / b;
}
// Values and derivatives in two chosen coordinate directions.
struct DualInterval {
  I v, x, y;
  DualInterval(int n = 0) : v(n), x(0), y(0) {}
  DualInterval(I z) : v(z), x(0), y(0) {}
  DualInterval(I z, I xx, I yy) : v(z), x(xx), y(yy) {};
};
DualInterval operator+(DualInterval a, DualInterval b) {
  return {a.v + b.v, a.x + b.x, a.y + b.y};
}
DualInterval operator-(DualInterval a, DualInterval b) {
  return {a.v - b.v, a.x - b.x, a.y - b.y};
}
DualInterval operator*(DualInterval a, DualInterval b) {
  return {a.v * b.v, a.x * b.v + a.v * b.x, a.y * b.v + a.v * b.y};
}
DualInterval operator/(DualInterval a, DualInterval b) {
  if (b.v.l <= scale / 200 && b.v.h >= -scale / 200)
    reject();
  I v = divs(a.v, b.v);
  return {v, divs(a.x - v * b.x, b.v), divs(a.y - v * b.y, b.v)};
}
DualInterval positive_root(DualInterval a) {
  if (a.v.l <= scale / 100000)
    reject();
  I v = sqroot(a.v);
  return {v, a.x / (2 * v), a.y / (2 * v)};
}
struct SeamPair {
  DualInterval a, b;
};
SeamPair finite_seams(Params t, I f0, I g0, int n, int mode = 0) {
  DualInterval f = {f0, mode == 0, 0}, g = {g0, 0, mode == 0}, finit = f,
               ginit = g, z = 0, surv = 1, U = 0, u = {t.u, mode == 1, 0},
               h = {t.alpha, 0, mode == 1}, C = {t.C, mode == 2, 0},
               delta = {t.delta, 0, mode == 2},
               v = (h - u) * DualInterval(rat(1, 2)), six = rat(1, 6);
  if (f.v.l <= 0 || g.v.l <= 0)
    reject();
  for (int j = 0; j < n; j++) {
    DualInterval const0 = (u * g + v * f) * six +
                          C * g * f * DualInterval(rat(1, 36)) - z,
                 lin = h + C * (g * DualInterval(rat(1, 3)) + f * six);
    if (lin.v.l <= 0 && lin.v.h >= 0)
      reject(); // On a negative-slope branch the positive part selects a true
                // Wait date
    // exactly when the forced erased offer at zero is already below its value.
    if (lin.v.h < 0 && const0.v.h <= 0)
      const0 = DualInterval(0);
    else if (lin.v.h < 0 && const0.v.l < 0) {
      const0.v.l = 0;
      const0.x = {std::min<I64>(0, const0.x.l), std::max<I64>(0, const0.x.h)};
      const0.y = {std::min<I64>(0, const0.y.l), std::max<I64>(0, const0.y.h)};
    }
    DualInterval disc = positive_root(lin * lin - 8 * C * const0),
                 r = (DualInterval(0) - 2 * const0) /
                     (lin + (lin.v.h < 0 ? DualInterval(0) - disc : disc)),
                 x = r + g * six, y = 2 * r + f * six;
    if (r.v.l < 0 || x.v.h >= scale || y.v.h >= scale || r.v.h >= scale)
      reject();
    U = U + surv * (2 * r + g * six + f * DualInterval(rat(1, 2)));
    DualInterval H = (1 - x) * (1 - y);
    surv = surv * H * (1 - r);
    f = DualInterval(rat(4, 3)) * f / ((1 - y) * (1 - r));
    g = 2 * g / ((1 - x) * (1 - r));
    z = (z - x + DualInterval(rat(6, 5)) * y - delta * x * y) / H;
  }
  DualInterval s = z * DualInterval(rat(1, 4)), p = U / (5 + U);
  if (s.v.l <= 0 || s.v.h >= scale || p.v.l <= 0 || p.v.h >= scale)
    reject();
  DualInterval keep = (1 - p) * (1 - s);
  return {f - keep * finit - 4 * p * (1 - s) + 5 * s,
          g - keep * ginit - 6 * p * (1 - s) + 4 * s};
}
I rounded_point(double v) {
  if (!std::isfinite(v) || std::abs(v) > 1e3)
    reject();
  return point((I64)std::llround(v * scale));
}
double real(I v) { return double(v.l + v.h) / (2 * scale); }
bool verify_finite_box(Params p, I f, I g, int n) {
  try {
    Params c{point((p.u.l + p.u.h) / 2), point((p.alpha.l + p.alpha.h) / 2),
             point((p.C.l + p.C.h) / 2), point((p.delta.l + p.delta.h) / 2)};
    auto J = finite_seams(c, f, g, n);
    double a = real(J.a.x), b = real(J.a.y), cc = real(J.b.x), d = real(J.b.y),
           det = a * d - b * cc;
    if (std::abs(det) < 1e-6)
      return false;
    I m00 = rounded_point(d / det), m01 = rounded_point(-b / det),
      m10 = rounded_point(-cc / det), m11 = rounded_point(a / det);
    I mdet = m00 * m11 - m01 * m10;
    if (mdet.l <= 0 && mdet.h >= 0)
      return false;
    I radius[4] = {p.u - c.u, p.alpha - c.alpha, p.C - c.C, p.delta - c.delta};
    // The nominal core point is affine in the four prices.
    I f0 = f, g0 = g;
    I pf[4], pg[4];
    for (int mode = 1; mode <= 2; mode++) {
      auto dP = finite_seams(c, f, g, n, mode);
      int i = 2 * (mode - 1);
      for (int j = 0; j < 2; j++) {
        I dx = j ? dP.a.y : dP.a.x, dy = j ? dP.b.y : dP.b.x;
        pf[i + j] = rounded_point(-real(m00 * dx + m01 * dy));
        pg[i + j] = rounded_point(-real(m10 * dx + m11 * dy));
        f0 = f0 + pf[i + j] * radius[i + j];
        g0 = g0 + pg[i + j] * radius[i + j];
      }
    }
    // Bound the preconditioned residual at every nominal point by its total
    // derivative along the center-to-price segment.
    I errF = m00 * J.a.v + m01 * J.b.v, errG = m10 * J.a.v + m11 * J.b.v;
    auto z = finite_seams(p, f0, g0, n);
    for (int mode = 1; mode <= 2; mode++) {
      auto zz = finite_seams(p, f0, g0, n, mode);
      int i = 2 * (mode - 1);
      for (int j = 0; j < 2; j++) {
        I dx = (j ? zz.a.y : zz.a.x) + z.a.x * pf[i + j] + z.a.y * pg[i + j],
          dy = (j ? zz.b.y : zz.b.x) + z.b.x * pf[i + j] + z.b.y * pg[i + j];
        errF = errF + (m00 * dx + m01 * dy) * radius[i + j];
        errG = errG + (m10 * dx + m11 * dy) * radius[i + j];
      }
    }
    // Brouwer self-map on the two residual core coordinates.
    for (int rt : {2, 4, 8}) {
      I64 wf = std::max<I64>(100, rt * std::max(-errF.l, errF.h)),
          wg = std::max<I64>(100, rt * std::max(-errG.l, errG.h));
      if (wf >= f0.l || wg >= g0.l)
        break;
      I rf(-wf, wf), rg(-wg, wg);
      auto v = finite_seams(p, f0 + rf, g0 + rg, n);
      I tf = 0 - errF + (1 - m00 * v.a.x - m01 * v.b.x) * rf +
             (0 - m00 * v.a.y - m01 * v.b.y) * rg,
        tg = 0 - errG + (0 - m10 * v.a.x - m11 * v.b.x) * rf +
             (1 - m10 * v.a.y - m11 * v.b.y) * rg;
      if (tf.l >= -wf && tf.h <= wf && tg.l >= -wg && tg.h <= wg)
        return true;
    }
  } catch (Failed) {
  }
  return false;
}
bool finite_calendar(Params p) {
  double u = real(p.u), h = real(p.alpha), C = real(p.C), delta = real(p.delta);
  Prices c{u, (h - u) / 2, C + (u + h) / 2, delta - .2};
  for (int n : {2, 1, 3, 4}) {
    double a, b;
    for (double w : {.04, .09, .015})
      for (double ratio : {1., 1.5, .65}) {
        if (solve_word(c, n, a, b, w * std::pow(.75, n),
                       w * ratio * std::pow(.5, n))) {
          if (verify_finite_box(p, rounded_point(a), rounded_point(b), n))
            return true;
          break;
        }
      }
  }
  return false;
}

} // namespace finite_calendar_certificate
