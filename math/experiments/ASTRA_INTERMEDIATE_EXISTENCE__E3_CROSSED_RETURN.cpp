// Exact dyadic interval checker for the four-date part of the E3 crossed plane.
// g++ -std=c++20 -O3 -ftrapv -ffp-contract=off
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <type_traits>
using namespace std;
constexpr int N = 13, K = N + 2;
using L = int64_t;
using W = __int128;
constexpr L U = L(1) << 40;
constexpr L limit = L(1) << 60;
void require(bool ok) {
  if (!ok)
    abort();
}
struct I {
  L l, h;
  I(L a, L b) : l(a), h(b) { require(l >= -limit && h <= limit && l <= h); }
  I(int x = 0) : I(x * U, x * U) {}
  L mag() const { return max(h, -l); }
};
I pt(double x) {
  require(abs(x) < 10000);
  L a = llround(x * U);
  return I(a, a);
}
I operator+(I a, I b) { return I(a.l + b.l, a.h + b.h); }
I operator-(I a, I b) { return I(a.l - b.h, a.h - b.l); }
I operator*(I a, I b) {
  if (!a.mag() || !b.mag())
    return I();
  W ll = W(a.l) * b.l, lh = W(a.l) * b.h, hl = W(a.h) * b.l, hh = W(a.h) * b.h;
  W l = min(min(ll, lh), min(hl, hh)) >> 40,
    h = (max(max(ll, lh), max(hl, hh)) + (U - 1)) >> 40;
  require(l >= -limit && h <= limit);
  return I(l, h);
}
template <class T> struct D {
  T v, d[K];
  D(T a = T()) : v(a), d{} {}
  D operator+(const D &b) const {
    D c(v + b.v);
    for (int i = 0; i < K; i++)
      c.d[i] = d[i] + b.d[i];
    return c;
  }
  D operator-(const D &b) const {
    D c(v - b.v);
    for (int i = 0; i < K; i++)
      c.d[i] = d[i] - b.d[i];
    return c;
  }
  D operator*(const D &b) const {
    D c(v * b.v);
    for (int i = 0; i < K; i++)
      c.d[i] = d[i] * b.v + v * b.d[i];
    return c;
  }
};
constexpr int R[16][4] = {
    {0},          {1, 5, 0, 0}, {4, 1, 0, 0},  {1, 1, 1, 1},
    {0, 0, 1, 4}, {1, 0, 1, 2}, {0, 1, 1, 1},  {8, -4, 0, 0},
    {0, 0, 4, 1}, {1, 0, 1, 1}, {2, 1, 16, 1}, {0, 7, 0, 0},
    {1, 1, 1, 1}, {0, 0, 0, 4}, {0, 0, 17, 0}, {0, -1, 0, -1}};
constexpr int masks[4] = {15, 13, 7, 14};
template <class T> void system_eq(T *x, D<T> *f) {
  using E = D<T>;
  E z[K], q[4][4], Q[4][4], P[4][4], H[4][4], w[4][4];
  E one(1), half(T(1)); // specialize half below
  if constexpr (is_same_v<T, double>)
    half = E(.5);
  else
    half = E(I(U / 2, U / 2));
  for (int i = 0; i < K; i++) {
    z[i].v = x[i];
    z[i].d[i] = 1;
  }
  int n = 0;
  for (int t = 0; t < 4; t++)
    for (int i = 0; i < 4; i++)
      if (masks[t] >> i & 1)
        q[t][i] = z[n++];
  // a=89/R2; b=R2/(-R0), 0<b<=5/7. q1=aY, q2=bZ in first row.
  q[0][1] = z[N] * z[1];
  q[0][2] = z[N + 1] * z[2];
  for (int t = 0; t < 4; t++)
    for (int i = 0; i < 4; i++) {
      for (int m = 0; m < 16; m++)
        if (!(m >> i & 1)) {
          E prob = one;
          for (int j = 0; j < 4; j++)
            if (i != j)
              prob = prob * ((m >> j & 1) ? q[t][j] : one - q[t][j]);
          if (m == 0)
            H[t][i] = prob;
          E pay = (m == 5 && i == 1) ? E(-5) * half : E(R[m][i]);
          P[t][i] = P[t][i] + prob * pay;
          Q[t][i] = Q[t][i] + prob * E(R[m | (1 << i)][i]);
        }
    }
  Q[0][0] = Q[0][0] - E(89) * z[1] * z[2] * z[3];
  Q[0][2] = Q[0][2] + E(89) * z[1] * z[0] * z[3];
  // on quiet date for 0 check its offer at R0=0, an upper bound
  for (int t = 0; t < 4; t++)
    for (int i = 0; i < 4; i++)
      w[t][i] =
          (masks[t] >> i & 1) ? Q[t][i] : P[t][i] + H[t][i] * Q[(t + 1) % 4][i];
  n = 0;
  int k = N;
  for (int t = 0; t < 4; t++)
    for (int i = 0; i < 4; i++)
      f[(masks[t] >> i & 1) ? n++ : k++] =
          P[t][i] + H[t][i] * w[(t + 1) % 4][i] - Q[t][i];
}
int countleaf = 0;
bool check(I a, I b, bool bridge) {
  // The entire floating-point solve only suggests candidates for dyadic
  // verification.
  double x[K] = {.1482, .13229, 0,      .37494, .48858, .204618, .197577,
                 .1135, .1636,  .38434, .56885, .2366,  .0328};
  x[N] = (a.l + a.h) * .5 / U;
  x[N + 1] = (b.l + b.h) * .5 / U;
  double inv[N][N];
  D<double> f[16];
  for (int it = 0; it < 12; it++) {
    double mat[N][N];
    system_eq(x, f);
    for (int i = 0; i < N; i++)
      for (int j = 0; j < N; j++) {
        mat[i][j] = f[i].d[j];
        inv[i][j] = (i == j);
      }
    for (int i = 0; i < N; i++) {
      int p = i;
      for (int j = i + 1; j < N; j++)
        if (abs(mat[j][i]) > abs(mat[p][i]))
          p = j;
      swap(mat[p], mat[i]);
      swap(inv[p], inv[i]);
      double z = mat[i][i];
      if (abs(z) < 1e-12)
        return false;
      for (int j = 0; j < N; j++) {
        mat[i][j] /= z;
        inv[i][j] /= z;
      }
      for (int k = 0; k < N; k++)
        if (k != i) {
          z = mat[k][i];
          for (int j = 0; j < N; j++) {
            mat[k][j] -= z * mat[i][j];
            inv[k][j] -= z * inv[i][j];
          }
        }
    }
    if (it < 11)
      for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++)
          x[i] -= inv[i][j] * f[j].v;
  }
  // From here on all witness coefficients are dyadics, tested by integer
  // bounds.
  I c[K], p[N][2], M[N][N], y[K];
  for (int i = 0; i < K; i++)
    c[i] = pt(x[i]);
  I d[2] = {a - c[N], b - c[N + 1]};
  for (int i = 0; i < N; i++) {
    for (int k = 0; k < 2; k++) {
      double s = 0;
      for (int j = 0; j < N; j++)
        s -= inv[i][j] * f[j].d[N + k];
      p[i][k] = pt(s);
    }
    for (int j = 0; j < N; j++)
      M[i][j] = pt(inv[i][j]);
    y[i] = c[i] + p[i][0] * d[0] + p[i][1] * d[1];
  }
  y[N] = a;
  y[N + 1] = b;
  // Tube around the affine predictor y. Enclose M times all residuals and
  // derivatives.
  D<I> center[16], tube[16];
  system_eq(c, center);
  I e[N];
  for (int attempt = 0; attempt < 8; attempt++) {
    I box[K];
    for (int i = 0; i < K; i++)
      box[i] = i < N ? y[i] + e[i] : y[i];
    system_eq(box, tube);
    bool fine = true;
    I next[N];
    for (int i = 0; i < N; i++) {
      I val, jac[K];
      for (int j = 0; j < N; j++) {
        val = val - M[i][j] * center[j].v;
        for (int k = 0; k < K; k++)
          jac[k] = jac[k] - M[i][j] * tube[j].d[k];
      }
      I delta = val;
      // Both enclosure and strict derivative bound in the radius-weighted norm.
      I width;
      for (int j = 0; j < N; j++)
        width = width + (jac[j] + I(i == j)) * e[j];
      if (width.mag() >= e[i].h)
        fine = false;
      for (int k = 0; k < 2; k++) {
        I slope = jac[N + k];
        for (int j = 0; j < N; j++)
          slope = slope + jac[j] * p[j][k];
        delta = delta + slope * d[k];
      }
      delta = delta + width;
      if (delta.mag() >= e[i].h)
        fine = false;
      L r = delta.mag() + delta.mag() / 2 + 10;
      if (r > U / 10)
        return false;
      next[i] = I(-r, r);
    }
    if (fine) {
      if ((a * box[1]).h >= U || (b * box[2]).h >= U)
        return false;
      for (int i = 0; i < N; i++)
        if (box[i].h >= U || (!(i == 2 && bridge) && box[i].l <= 0))
          return false;
      for (int i = N; i < 16; i++)
        if (tube[i].v.l <= 0)
          return false;
      if (bridge) {
        I z = c[2] + p[2][1] * d[1] + e[2];
        if ((z + p[2][0] * (I(a.l, a.l) - c[N])).l <= 0 ||
            (z + p[2][0] * (I(a.h, a.h) - c[N])).h >= 0)
          return false;
      }
      return true;
    }
    copy(next, next + N, e);
  }
  return false;
}
void certify(I a, I b, bool bridge) {
  if (check(a, b, bridge)) {
    countleaf++;
    return;
  }
  L mid;
  if (!bridge && (a.h - a.l) * 2 >= b.h - b.l) {
    mid = (a.l + a.h) / 2;
    require(mid > a.l);
    certify(I(a.l, mid), b, bridge);
    certify(I(mid, a.h), b, bridge);
  } else {
    mid = (b.l + b.h) / 2;
    if (mid - b.l < 10000) {
      printf("fail %.9g %.9g %.9g %.9g\n", a.l * 1. / U, a.h * 1. / U,
             b.l * 1. / U, b.h * 1. / U);
      exit(1);
    }
    certify(a, I(b.l, mid), bridge);
    certify(a, I(mid, b.h), bridge);
  }
}
int main() {
  L r = U / 2048;
  I b(0, (5 * U + 6) / 7);
  certify(I(U - r, U + r), b, true);
  printf("bridge %d\n", countleaf);
  fflush(stdout);
  certify(I(0, U - r), b, false);
  printf("total %d\n", countleaf);
}
