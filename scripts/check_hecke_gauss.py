"""Numerical checks for Hecke and Gauss (WeakBSD32a/Hecke.lean, WeakBSD32a/Gauss.lean).

coeff n = (1/2) sum of a over a = 1 mod 4, b odd, a^2 + b^2 = 2n. Checks:
* coeff n = sum of re(alpha) over the primary alpha in Z[i] of norm n (alpha = 1 mod 2 + 2i);
* coeff is multiplicative, and coeff(l^(k+2)) = coeff(l) coeff(l^(k+1)) - l coeff(l^k) for odd primes l;
* Gauss: l - #{y^2 = x^3 - x} = coeff l for odd primes l;
* for l = 1 mod 4 and chi a quartic character: J = sum chi(u) rho(1 - u) has norm l,
  J = l - 2 mod (2 + 2i), and sum rho(x^3 - x) = 2 re J.
"""
import math


def coeff(n):
    s, r = 0, math.isqrt(2 * n)
    for a in range(-r, r + 1):
        b2 = 2 * n - a * a
        b = math.isqrt(b2)
        if a % 4 == 1 and b * b == b2 and b % 2 == 1:
            s += 2 * a  # (a, b) and (a, -b)
    return s // 2


def primary(x, y):
    return (x % 4, y % 4) in ((1, 0), (3, 2))


def coeff_prim(n):
    r = math.isqrt(n)
    return sum(x for x in range(-r, r + 1) for y in range(-r, r + 1) if x * x + y * y == n and primary(x, y))


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, math.isqrt(n) + 1))


def legendre(a, l):
    a %= l
    return 0 if a == 0 else (1 if pow(a, (l - 1) // 2, l) == 1 else -1)


for n in range(0, 2000):
    assert coeff(n) == coeff_prim(n), ("prim", n)
for m in range(1, 120):
    for n in range(1, 120):
        if math.gcd(m, n) == 1:
            assert coeff(m * n) == coeff(m) * coeff(n), ("mul", m, n)
for l in [p for p in range(3, 60) if is_prime(p)]:
    for k in range(0, 4):
        if l ** (k + 2) <= 10 ** 6:
            assert coeff(l ** (k + 2)) == coeff(l) * coeff(l ** (k + 1)) - l * coeff(l ** k), ("hecke", l, k)
print("coeff = sum over primary alpha, multiplicative, Hecke recursion: ok")

GI = lambda x, y: (x, y)
mul = lambda u, v: (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])
for l in [p for p in range(3, 800) if is_prime(p)]:
    count = sum(1 for x in range(l) for y in range(l) if (y * y - (x ** 3 - x)) % l == 0)
    assert l - count == coeff(l), ("gauss", l)
    if l % 4 == 1:
        g = next(g for g in range(2, l) if all(pow(g, (l - 1) // q, l) != 1 for q in range(2, l) if (l - 1) % q == 0 and is_prime(q)))
        log = {pow(g, k, l): k for k in range(l - 1)}
        units = [(1, 0), (0, 1), (-1, 0), (0, -1)]
        chi = lambda u: (0, 0) if u % l == 0 else units[log[u % l] % 4]
        J = (0, 0)
        for u in range(l):
            t = chi(u)
            r = legendre(1 - u, l)
            J = (J[0] + r * t[0], J[1] + r * t[1])
        assert J[0] ** 2 + J[1] ** 2 == l, ("norm", l, J)
        d = (J[0] - (l - 2), J[1])  # divisible by 2 + 2i  <=>  d * (2 - 2i) / 8 integral
        q = mul(d, (2, -2))
        assert q[0] % 8 == 0 and q[1] % 8 == 0, ("cong", l, J)
        s = sum(legendre(x ** 3 - x, l) for x in range(l))
        assert s == 2 * J[0] and coeff(l) == -2 * J[0], ("sum", l, s, J)
print("Gauss: l - #E_aff(F_l) = coeff l; J(chi4, rho) has norm l, J = l - 2 mod (2+2i), sum = 2 re J: ok")
