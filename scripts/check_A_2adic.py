"""Numerical check of (K) and of the 2-adic estimate of A (docs/twist-central-value.md, 3.3 and 5bis).

For a prime p = 3 (mod 8), A := sum over squares beta in (Z[i]/p)^x of 1/(x_beta - i), where
x_beta = wp(beta varpi / p) is the Weierstrass function of the lattice varpi Z[i]. A is computed
DIRECTLY from division values (mpmath, 40 digits), independently of L-values. (K) predicts
A = i (a + b sqrt(p)) with a = p(p+1)/4 and b = eps_p S_p, S_p = sqrt(p) L(E_p,1)/varpi.

Checked for each p:
1. Re(A) ~ 0 and b := (Im(A) - a)/sqrt(p) is within 1e-8 of an integer.
2. b = eps_p S_p, where S_p is computed independently from the L-value (method 1 of
   check_twist_central_value.py) and eps_p = (-1)^((p+1)/4) = -1 here. The sign found is reported.
3. 2-adic valuation: with N = a^2 - p b^2 (so that A(-i) = a + b sqrt(p) has norm N), v(A) = v_2(N)/2
   with v normalised by v(2) = 1. Must be > 0 for PASS.

Usage: python3 scripts/check_A_2adic.py
"""
import math
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import mpmath
from mpmath import mp, mpf, mpc

from check_twist_central_value import L_value, hecke_coeffs, primes_3_mod_4

mp.dps = 40
VARPI = mpf("2.622057554292119810464839589891119413682754951431623162816821703")
VARPI_F = float(VARPI)
Q = mp.exp(-mp.pi)  # nome for tau = i, as in check_twist_central_value.py
T2 = mpmath.jtheta(2, 0, Q)
T3 = mpmath.jtheta(3, 0, Q)
PS = [p for p in primes_3_mod_4(200) if p % 8 == 3]  # 3, 11, 19, 43, 59, 67, 83, 107, 131, 139, 163, 179


def wp_v(v):
    """wp(z) with v = pi z / varpi, for the lattice varpi Z[i] (g2 = 4, g3 = 0)."""
    th = mpmath.jtheta(4, v, Q) * T2 * T3 / mpmath.jtheta(1, v, Q)
    return (mp.pi / VARPI) ** 2 * (th ** 2 - (T2 ** 4 + T3 ** 4) / 3)


def gmul(x, y, p):
    return ((x[0] * y[0] - x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p)


def gpow(x, e, p):
    r, b = (1, 0), x
    while e:
        if e & 1:
            r = gmul(r, b, p)
        b = gmul(b, b, p)
        e >>= 1
    return r


def self_check():
    assert abs(wp_v(mp.pi / 2) - 1) < mpf(10) ** -30          # wp(varpi/2) = 1
    assert abs(wp_v(mp.pi * (1 - 1j) / 4) - 1j) < mpf(10) ** -30  # wp(varpi/(2+2i)) = i


def A_direct(p):
    A = mpc(0)
    e = (p * p - 1) // 2
    for a in range(p):
        for b in range(p):
            if (a, b) != (0, 0) and gpow((a, b), e, p) == (1, 0):
                A += 1 / (wp_v(mp.pi * mpc(a, b) / p) - 1j)
    return A


def v2(n):
    if n == 0:
        return None
    k = 0
    while n % 2 == 0:
        n //= 2
        k += 1
    return k


def main():
    t0 = time.perf_counter()
    self_check()
    pmax = max(PS)
    M = int(45 * math.sqrt(32) * pmax / (2 * math.pi)) + 2
    an = hecke_coeffs(M)
    nz = [(n, an[n], -1 if n % 4 == 3 else 1) for n in range(1, M + 1) if an[n]]

    print(f"{'p':>4} {'a':>6} {'b':>8} {'|Re A|':>10} {'|b-round b|':>12} {'|b-eps S|':>11} "
          f"{'sign':>5} {'v2(N)':>6} {'v(A)':>5}  result")
    failures = []
    for p in PS:
        A = A_direct(p)
        a = p * (p + 1) // 4
        b_real = (A.imag - a) / mp.sqrt(p)
        b = int(mpmath.nint(b_real))
        res_re = abs(A.real)
        res_b = abs(b_real - b)

        L, w, mis, other = L_value(p, nz)
        S = math.sqrt(p) * L / VARPI_F
        eps = (-1) ** ((p + 1) // 4)
        res_S = abs(b - eps * S)
        sign = "-" if abs(b + S) < abs(b - S) else "+"

        N = a * a - p * b * b
        k = v2(N)
        vA = "inf" if k is None else f"{k / 2:g}"
        ok = res_re < 1e-8 and res_b < 1e-8 and res_S < 1e-8 and (k is None or k > 0)
        if not ok:
            failures.append(p)
        print(f"{p:>4} {a:>6} {b:>8} {float(res_re):>10.2e} {float(res_b):>12.2e} {res_S:>11.2e} "
              f"{sign:>5} {'inf' if k is None else k:>6} {vA:>5}  {'PASS' if ok else 'FAIL'}")

    print(f"run time: {time.perf_counter() - t0:.1f} s")
    print("ALL PASS" if not failures else f"failures: {failures}")


if __name__ == "__main__":
    main()
