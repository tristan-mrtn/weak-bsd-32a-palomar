"""Numerical checks for the theta kernels of y^2 = x^3 - x (LMFDB 32.a3).

Mathlib conventions (HurwitzZetaOdd/Even):
  oddKernel a x  = sum_{n in Z} (n+a) exp(-pi (n+a)^2 x)
  evenKernel a x = sum_{n in Z} exp(-pi (n+a)^2 x)
  sinKernel a x  = sum_{n >= 1} 2 n sin(2 pi a n) exp(-pi n^2 x)
  cosKernel a x  = sum_{n in Z} cos(2 pi a n) exp(-pi n^2 x)
F(t) = oddKernel(1/4, 16t) * evenKernel(1/2, 4t),  G(t) = sinKernel(1/4, t/16) * cosKernel(1/2, t/4).
"""
import math

N = 60


def odd(a, x):
    return sum((n + a) * math.exp(-math.pi * (n + a) ** 2 * x) for n in range(-N, N))


def even(a, x):
    return sum(math.exp(-math.pi * (n + a) ** 2 * x) for n in range(-N, N))


def sin_k(a, x):
    return sum(2 * n * math.sin(2 * math.pi * a * n) * math.exp(-math.pi * n * n * x) for n in range(1, N))


def cos_k(a, x):
    return sum(math.cos(2 * math.pi * a * n) * math.exp(-math.pi * n * n * x) for n in range(-N, N))


def F(t):
    return odd(0.25, 16 * t) * even(0.5, 4 * t)


def G(t):
    return sin_k(0.25, t / 16) * cos_k(0.5, t / 4)


def a_coeffs(M):
    """a_n = (1/2) * sum of a over a = 1 mod 4, b odd, a^2 + b^2 = 2n."""
    c = [0.0] * (M + 1)
    r = int(math.isqrt(2 * M)) + 2
    for a in range(-r, r + 1):
        if a % 4 != 1:
            continue
        for b in range(-r, r + 1, 1):
            if b % 2 == 0:
                continue
            s = a * a + b * b
            if s <= 2 * M:
                c[s // 2] += a / 2
    return c


def point_count_ap(p):
    sq = {}
    for y in range(p):
        sq[y * y % p] = sq.get(y * y % p, 0) + 1
    return p - sum(sq.get((x ** 3 - x) % p, 0) for x in range(p))  # p + 1 - #E(F_p)


ts = [0.03, 0.1, 0.3, 0.7, 1.0, 1.7, 3.0]
for t in ts:
    lhs, rhs = F(1 / t), t * t / 128 * G(t)
    assert abs(lhs - rhs) < 1e-12 * max(1, abs(lhs)), ("feq", t, lhs, rhs)
    assert abs(G(t) - 4 * F(t / 32)) < 1e-12, ("self-dual", t)
    assert F(t) > 0, ("positivity", t)
print("F(1/t) = t^2/128 G(t), G(t) = 4 F(t/32) and F(t) > 0: ok on", ts)

c = a_coeffs(400)
for t in [0.05, 0.2, 1.0]:
    s = 0.5 * sum(c[n] * math.exp(-2 * math.pi * n * t) for n in range(1, 401))
    assert abs(s - F(t)) < 1e-12, ("series", t, s, F(t))
print("F(t) = 1/2 sum a_n exp(-2 pi n t): ok")

for p in [3, 5, 7, 11, 13, 17, 29, 37, 41, 97, 101, 389]:
    assert round(c[p]) == point_count_ap(p), (p, c[p], point_count_ap(p))
print("a_p = p + 1 - #E(F_p) for p <= 389 sampled: ok")

# shortcut: crude Riemann sum on [1e-3, 12], tails are negligible at this precision
h = 1e-3
L1 = 4 * math.pi * sum(F(h * k) * h for k in range(1, 12000))
varpi = 2.622057554292119810464839589891119413682754951431623162816821703
print("4 pi int F =", L1, " varpi/4 =", varpi / 4)
assert abs(L1 - varpi / 4) < 1e-6
