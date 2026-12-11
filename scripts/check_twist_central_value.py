"""Numerical check: √p L(E_p,1)/ϖ is an integer ≡ (p+1)/4 mod 2 (docs/twist-central-value.md).

For primes p = 3 (mod 4), E_p : y^2 = x^3 - p^2 x, S_p = sqrt(p) L(E_p, 1) / varpi.
Claim: S_p is an integer and S_p = (p+1)/4 (mod 2).

Method 1 (all p < PMAX): rapidly converging series. With N = 32 p^2 and root number w,
  L(E_p, 1) = sum_n b_n / n (exp(-2 pi n t / sqrt N) + w exp(-2 pi n / (t sqrt N)))  for all t > 0,
where b_n = (p/n) a_n (Jacobi symbol) and a_n are the coefficients of E (32.a3).
w is not assumed: it is the sign that makes the right side independent of t.
Method 2 (small p): the finite sum (K) of division values of the Weierstrass function.

Usage: python3 scripts/check_twist_central_value.py [PMAX | --quick]   (--quick: p < 1000)
"""
import cmath
import math
import sys

PMAX = 1000 if "--quick" in sys.argv else int(sys.argv[1]) if len(sys.argv) > 1 else 10000
T2 = 1.15  # second value of t, to determine w
VARPI = 2.622057554292119810464839589891119413682754951431623162816821703


def primes_3_mod_4(n):
    sieve = bytearray([1]) * n
    sieve[:2] = b"\0\0"
    for k in range(2, math.isqrt(n) + 1):
        if sieve[k]:
            sieve[k * k :: k] = bytearray(len(sieve[k * k :: k]))
    return [p for p in range(3, n) if sieve[p] and p % 4 == 3]


def hecke_coeffs(M):
    """a_n = sum of Re(alpha) over alpha = 1 mod (2+2i) with N(alpha) = n (odd n only)."""
    a = [0] * (M + 1)
    r = math.isqrt(M)
    for x in range(-r, r + 1, 1):
        if x % 2 == 0:
            continue
        for y in range(-(r - r % 2), r + 1, 2):  # y even
            n = x * x + y * y
            if n <= M and (x + y) % 4 == 1:
                a[n] += x
    return a


def point_count_ap(p, ell):
    """ell + 1 - #E_p(F_ell)."""
    sq = [0] * ell
    for y in range(ell):
        sq[y * y % ell] += 1
    return ell - sum(sq[(x ** 3 - p * p * x) % ell] for x in range(ell))


def L_value(p, nz):
    """(L(E_p,1), w, mismatch of the other sign) by method 1."""
    sqN = math.sqrt(32) * p
    qr = [0] * p
    for k in range(1, p):
        qr[k * k % p] = 1
    # (p/n) = (n/p) (-1)^((n-1)/2) for odd n, since p = 3 (mod 4)
    c1, c2 = 2 * math.pi / sqN, 2 * math.pi / sqN
    nmax = int(45 * sqN / (2 * math.pi)) + 1  # exp(-2 pi n / (T2 sqN)) < 1e-17 beyond
    s = {(1.0, 0): [], (1.0, 1): [], (T2, 0): [], (T2, 1): []}
    for n, an, sgn in nz:
        if n > nmax:
            break
        r = n % p
        if r == 0:
            continue
        b = an * sgn / n if qr[r] else -an * sgn / n
        for t in (1.0, T2):
            s[(t, 0)].append(b * math.exp(-c1 * n * t))
            s[(t, 1)].append(b * math.exp(-c2 * n / t))
    f = {k: math.fsum(v) for k, v in s.items()}
    best = None
    for w in (1, -1):
        l1, l2 = f[(1.0, 0)] + w * f[(1.0, 1)], f[(T2, 0)] + w * f[(T2, 1)]
        cand = (abs(l1 - l2), w, l1)
        best = cand if best is None or cand < best else best
    other = [abs((f[(1.0, 0)] + w * f[(1.0, 1)]) - (f[(T2, 0)] + w * f[(T2, 1)]))
             for w in (1, -1) if w != best[1]][0]
    return best[2], best[1], best[0], other


# --- Method 2: the identity (K), A = i (p(p+1)/4 + eps sqrt(p) S_p) -------------------
Q = math.exp(-math.pi)  # nome for tau = i


def _theta(k, v):
    if k == 1:
        return 2 * sum((-1) ** n * Q ** ((n + .5) ** 2) * cmath.sin((2 * n + 1) * v) for n in range(12))
    if k == 2:
        return 2 * sum(Q ** ((n + .5) ** 2) * cmath.cos((2 * n + 1) * v) for n in range(12))
    if k == 3:
        return 1 + 2 * sum(Q ** (n * n) * cmath.cos(2 * n * v) for n in range(1, 12))
    return 1 + 2 * sum((-1) ** n * Q ** (n * n) * cmath.cos(2 * n * v) for n in range(1, 12))


_T2, _T3 = _theta(2, 0).real, _theta(3, 0).real


def wp(z):
    """Weierstrass p for the lattice varpi Z[i] (g2 = 4, g3 = 0)."""
    v = math.pi * z / VARPI
    return (math.pi / VARPI) ** 2 * ((_T2 * _T3 * _theta(4, v) / _theta(1, v)) ** 2 - (_T2 ** 4 + _T3 ** 4) / 3)


def S_from_K(p):
    A = 0
    for a in range(p):
        for b in range(p):
            if (a, b) != (0, 0) and pow((a * a + b * b) % p, (p - 1) // 2, p) == 1:
                A += 1 / (wp((a + b * 1j) * VARPI / p) - 1j)
    eps = (-1) ** ((p + 1) // 4)
    return (A.imag - p * (p + 1) / 4) / (eps * math.sqrt(p)), abs(A.real)


def check_intermediate(p, L):
    """Check (R 2.16) and (R 2.18) and A = S_0 + S_2, with S_nu grouped by quartic symbol.

    (beta/p)_4 = beta^((p^2-1)/4) in F_p[i] is i^nu; S_nu = sum over beta of 1/(x_beta - i).
    Returns the three absolute errors (R 2.16, R 2.18, A == S_0 + S_2).
    """
    def mul(x, y):
        return ((x[0] * y[0] - x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p)

    def power(x, e):
        r, b = (1, 0), x
        while e:
            if e & 1:
                r = mul(r, b)
            b = mul(b, b)
            e >>= 1
        return r

    roots = [(1, 0), (0, 1), (p - 1, 0), (0, p - 1)]  # 1, i, -1, -i
    S = [0j] * 4
    A = 0j
    for a in range(p):
        for b in range(p):
            if (a, b) == (0, 0):
                continue
            q = power((a, b), (p * p - 1) // 4)
            assert q in roots, (p, a, b, q)
            term = 1 / (wp((a + b * 1j) * VARPI / p) - 1j)
            S[roots.index(q)] += term
            if pow((a * a + b * b) % p, (p - 1) // 2, p) == 1:
                A += term
    eps = (-1) ** ((p + 1) // 4)
    e216 = abs(S[0] - S[1] + S[2] - S[3] - 2j * p * eps * L / VARPI)
    e218 = abs(S[0] + S[1] + S[2] + S[3] - 1j * p * (p + 1) / 2)
    eA = abs(A - (S[0] + S[2]))
    return e216, e218, eA


def main():
    # self-checks
    assert abs(wp(VARPI / 2) - 1) < 1e-12 and abs(wp(VARPI / (2 + 2j)) - 1j) < 1e-12
    ps = primes_3_mod_4(PMAX)
    M = int(45 * math.sqrt(32) * ps[-1] / (2 * math.pi)) + 2
    a = hecke_coeffs(M)
    assert (a[1], a[5], a[9], a[13], a[17], a[29]) == (1, -2, -3, 6, 2, -10)
    for p in (3, 7, 11):
        for ell in (5, 13, 17, 29, 37, 41):
            jac = 1 if pow(p, (ell - 1) // 2, ell) == 1 else -1
            assert jac * a[ell] == point_count_ap(p, ell), (p, ell)
    nz = [(n, a[n], -1 if n % 4 == 3 else 1) for n in range(1, M + 1) if a[n]]

    worst_int, worst_w, bad = 0.0, float("inf"), []
    rows = []
    for p in ps:
        L, w, mis, other = L_value(p, nz)
        S = math.sqrt(p) * L / VARPI
        k = round(S)
        worst_int = max(worst_int, abs(S - k))
        worst_w = min(worst_w, other)
        if abs(S - k) > 1e-8 or abs(mis) > 1e-8 or (k - (p + 1) // 4) % 2:
            bad.append((p, S, w, mis))
        rows.append((p, k, w))

    print(f"primes p = 3 (mod 4), p < {PMAX}: {len(ps)}")
    print(f"max |S_p - round(S_p)|          = {worst_int:.2e}")
    print(f"min mismatch of the wrong sign w = {worst_w:.2e}  (must be far from 0)")
    print("w = +1 exactly when p = 3 (mod 8):", all((w == 1) == (p % 8 == 3) for p, _, w in rows))
    print("S_p = 0 for every p = 7 (mod 8):", all(k == 0 for p, k, _ in rows if p % 8 == 7))
    print("first values (p, S_p):", [(p, k) for p, k, _ in rows if p % 8 == 3][:15])
    print("failures:", bad if bad else "none")

    # intermediate identities (R 2.16), (R 2.18), A = S_0 + S_2 for small p
    worst_im = [0.0, 0.0, 0.0]
    for p in [p for p in ps if p in (3, 7, 11, 19, 23, 31, 43)]:
        L = L_value(p, nz)[0]
        errs = check_intermediate(p, L)
        worst_im = [max(x, y) for x, y in zip(worst_im, errs)]
    print(f"(R 2.16) S0-S1+S2-S3 = 2ip*eps*L/varpi, max error = {worst_im[0]:.2e}")
    print(f"(R 2.18) S0+S1+S2+S3 = ip(p+1)/2,        max error = {worst_im[1]:.2e}")
    print(f"A == S0+S2,                              max error = {worst_im[2]:.2e}")
    assert max(worst_im) < 1e-8

    err = 0.0
    for p in [p for p in ps if p < 60]:
        S2, re = S_from_K(p)
        err = max(err, abs(S2 - dict((q, k) for q, k, _ in rows)[p]), re)
    print(f"method 2 (identity (K)) agrees for p < 60, max error {err:.2e}")
    assert not bad and err < 1e-8
    print("integrality and parity hold numerically for all", len(ps), "primes.")


if __name__ == "__main__":
    main()
