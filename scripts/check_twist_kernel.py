"""Numerical checks for the theta kernel of E_p: y^2 = x^3 - p^2 x (WeakBSD32a/TwistContinuation.lean).

Kernels follow Mathlib's conventions (see check_kernels.py). With w(i, j) = (((4i+1)^2 + (2j+1)^2)/2 / p),
  theta p t = sum_{i, j < p} w(i, j) oddKernel((4i+1)/4p, 16 p^2 t) evenKernel((2j+1)/2p, 4 p^2 t),
  dual p t  = sum_{i, j < p} w(i, j) sinKernel((4i+1)/4p, t/16p^2) cosKernel((2j+1)/2p, t/4p^2).
Checks: 2p theta p t = sum (p/n) a_n exp(-2 pi n t), and theta p (1/t) = t^2/(128 p^4) dual p t.
"""
import math

N = 700  # terms of each theta series; t/(16 p^2) is small in the functional equation


def jacobi(a, n):
    """Jacobi symbol (a/n), n odd and positive."""
    a %= n
    r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            r = -r
        a %= n
    return r if n == 1 else 0


def odd(a, x):
    return sum((n + a) * math.exp(-math.pi * (n + a) ** 2 * x) for n in range(-N, N))


def even(a, x):
    return sum(math.exp(-math.pi * (n + a) ** 2 * x) for n in range(-N, N))


def sin_k(a, x):
    return sum(2 * n * math.sin(2 * math.pi * a * n) * math.exp(-math.pi * n * n * x) for n in range(1, N))


def cos_k(a, x):
    return sum(math.cos(2 * math.pi * a * n) * math.exp(-math.pi * n * n * x) for n in range(-N, N))


def w(p, i, j):
    return jacobi(((4 * i + 1) ** 2 + (2 * j + 1) ** 2) // 2, p)


def theta(p, t):
    return sum(w(p, i, j) * odd((4 * i + 1) / (4 * p), 16 * p * p * t) * even((2 * j + 1) / (2 * p), 4 * p * p * t)
               for i in range(p) for j in range(p))


def dual(p, t):
    return sum(w(p, i, j) * sin_k((4 * i + 1) / (4 * p), t / (16 * p * p)) * cos_k((2 * j + 1) / (2 * p), t / (4 * p * p))
               for i in range(p) for j in range(p))


def coeff(n):
    """a_n = (1/2) * sum of a over a = 1 mod 4, b odd, a^2 + b^2 = 2n."""
    s, r = 0, math.isqrt(2 * n)
    for a in range(-r, r + 1):
        b2 = 2 * n - a * a
        b = math.isqrt(b2)
        if a % 4 == 1 and b * b == b2 and b % 2 == 1:
            s += 2 * a  # (a, b) and (a, -b)
    return s // 2


for p in (3, 7, 11):
    for t in (0.05, 0.2):
        lhs = 2 * p * theta(p, t)
        rhs = sum(jacobi(p, n) * coeff(n) * math.exp(-2 * math.pi * n * t) for n in range(1, 400))
        assert abs(lhs - rhs) < 1e-12, ("series", p, t, lhs, rhs)
    for t in (0.7, 1.3):
        lhs, rhs = theta(p, 1 / t), t * t / (128 * p ** 4) * dual(p, t)
        assert abs(lhs - rhs) < 1e-12 * max(1, abs(lhs)), ("feq", p, t, lhs, rhs)
    print(f"p = {p}: 2p theta = sum (p/n) a_n e^(-2 pi n t) and theta(1/t) = t^2/(128 p^4) dual(t): ok")
