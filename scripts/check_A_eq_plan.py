"""Numerical checks for the plan of `A_eq` (identity (K)), docs/twist-central-value.md §3bis.

Every identity used by the plan K1-K15 is checked here, with the normalisations of the Lean
files and of Mathlib (`oddKernel`, `evenKernel`, `sinKernel`, `cosKernel`, `theta`, `weight`):

  K1   Z(u) = pi cot(pi u) + sum_{n>=1} [pi cot(pi(u+ni)) + pi cot(pi(u-ni))]  (cot series):
       Z(u+1) = Z(u), Z(-u) = -Z(u), Z(conj u) = conj Z(u).
  K2   Z(u+i) = Z(u) - 2 pi i.
  K3   R(x, y) := Re Z(x+iy) = sum_{m in Z} sum_{n>=1} 2 pi sin(2 pi n x) exp(-2 pi n |y+m|)  (y not in Z).
  K4   Z(u) - 1/u -> 0 at 0 (simple pole, residue 1).
  K5   wp'(varpi/(2+2i)) = 2(1-i)  (sign).
  K6   f(z) = 1/(wp(z) - i) = c1 H(z) + C,  H(z) = Z(z/varpi - u1) - Z(z/varpi + u1),
       u1 = 1/(2+2i), c1 = 1/(varpi wp'(z1)) = (1+i)/(4 varpi).
  K7   Re(C/c1) = varpi, R(u1) = varpi/2  (from f(varpi/2) and f(z1 + varpi/2)).
  K8   A = -conj(A).
  K9   sum_{a,b<p} R(x + a/p, y + b/p) = p R(px, py);  sum_{beta != 0} R(beta/p - u1) = (p+1) varpi/2.
  K10  L(1) = 4 pi p int_0^oo theta_p(t) dt.
  K11  int_0^oo t^{-3/2} exp(-B/t - A t) dt = sqrt(pi/B) exp(-2 sqrt(AB)).
  K12  int_0^oo oddKernel(a, X t) evenKernel(b, Y t) dt
         = (2/X) sum_{n>=1} sum_m sin(2 pi n a) exp(-2 pi n |m+b| sqrt(Y/X)).
  K13  L(1) = (1/(4p)) sum_{i,j<p} w_ij [R(a_i, b_j/2) + R(a_i, (b_j+1)/2)],
       a_i = (4i+1)/(4p), b_j = (2j+1)/(2p).
  K14  sum_{i,j} w_ij [...] = 2 eps sum_beta psi(beta) R(beta/p - u1), w(gamma_beta) = eps psi(beta)
       exactly (gamma_beta = 4 beta - p(1-i)); hence sum_beta psi(beta) R(beta/p - u1) = 2 p eps L(1).
  K15  A = i(p^2-1)/4 + (i/varpi) sum_{squares} R(beta/p - u1) = i (p(p+1)/4 + eps p L(1)/varpi).

L(1) is computed independently by method 1 of check_twist_central_value.py (rapidly converging
series with the root number). Usage: python3 scripts/check_A_eq_plan.py   (about 2 minutes)
"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from mpmath import mp, mpf, mpc, pi, exp, sin, cos, cot, sqrt, quad, inf, jtheta, conj, re, im, diff

from check_twist_central_value import L_value, hecke_coeffs

mp.dps = 30
VARPI = mpf("2.622057554292119810464839589891119413682754951431623162816821703")
I = mpc(0, 1)
U1 = 1 / (2 + 2 * I)  # u1 = (1 - i)/4
Z1 = VARPI * U1
TOL = mpf(10) ** -12
worst = {}


def check(name, err, tol=TOL):
    err = abs(err)
    worst[name] = max(worst.get(name, 0), err)
    assert err < tol, (name, err)


# ---------------------------------------------------------------- wp for varpi Z[i] (g2 = 4, g3 = 0)
Q = exp(-pi)
T2, T3 = jtheta(2, 0, Q), jtheta(3, 0, Q)


def wp(z):
    v = pi * z / VARPI
    return (pi / VARPI) ** 2 * ((T2 * T3 * jtheta(4, v, Q) / jtheta(1, v, Q)) ** 2 - (T2 ** 4 + T3 ** 4) / 3)


def dwp(z):
    return diff(wp, z)


# ---------------------------------------------------------------- K1-K3: cot series Z and R = Re Z
def Z(u, N=40):
    s = pi * cot(pi * u)
    for n in range(1, N):
        s += pi * cot(pi * (u + n * I)) + pi * cot(pi * (u - n * I))
    return s


def R(x, y, M=12, Nn=5000):
    """Mixed expansion sum_m sum_{n>=1} 2 pi sin(2 pi n x) exp(-2 pi n |y+m|), y not an integer."""
    x, y = mpf(x), mpf(y)
    s = mpf(0)
    m0 = -int(mp.floor(y))
    for m in range(m0 - M, m0 + M + 1):
        Y = abs(y + m)
        for n in range(1, Nn):
            t = exp(-2 * pi * n * Y)
            if t < mpf(10) ** -35:
                break
            s += 2 * pi * sin(2 * pi * n * x) * t
    return s


def Rc(u):
    return R(re(u), im(u))


def checks_Z():
    for u in (mpc("0.13", "0.27"), mpc("-0.41", "0.77"), mpc("0.3", "-0.55"), U1, mpc("0.6", "1.3")):
        check("K1 Z(u+1)=Z(u)", Z(u + 1) - Z(u))
        check("K2 Z(u+i)=Z(u)-2 pi i", Z(u + I) - Z(u) + 2 * pi * I)
        check("K1 Z odd", Z(-u) + Z(u))
        check("K1 Z conj", Z(conj(u)) - conj(Z(u)))
        check("K3 Re Z = R", re(Z(u)) - Rc(u))
    # principal part: Z(u) - 1/u -> finite as u -> 0, and Z(u) - 1/u is odd, so -> 0
    check("K4 Z(u)-1/u -> 0", Z(mpf(10) ** -8 * (1 + I)) - 1 / (mpf(10) ** -8 * (1 + I)), mpf(10) ** -6)


# ---------------------------------------------------------------- K5-K7
def f(z):
    return 1 / (wp(z) - I)


def H(z):
    return Z(z / VARPI - U1) - Z(z / VARPI + U1)


def checks_f():
    check("wp(z1) = i", wp(Z1) - I)
    check("K5 wp'(z1) = 2(1-i)", dwp(Z1) - 2 * (1 - I), mpf(10) ** -10)
    # K5 sign argument: h(s) = -i wp((1-i) varpi s) is real on (0, 1/2), h(1/4) = 1, h(1/2) = 0, h' < 0
    hs = [-I * wp((1 - I) * VARPI * mpf(k) / 40) for k in range(1, 20)]
    check("K5 h real on (0,1/2)", max(abs(im(v)) for v in hs))
    assert all(re(hs[k + 1]) < re(hs[k]) for k in range(len(hs) - 1)), "K5 h decreasing"
    check("K5 h(1/2) = 0", wp((1 - I) * VARPI / 2))
    check("K5 h'(1/4) = -(1+i) varpi wp'(z1) = -4 varpi", -(1 + I) * VARPI * dwp(Z1) + 4 * VARPI, mpf(10) ** -10)
    c1 = 1 / (VARPI * dwp(Z1))
    check("K6 c1 = (1+i)/(4 varpi)", c1 - (1 + I) / (4 * VARPI), mpf(10) ** -10)
    c1 = (1 + I) / (4 * VARPI)
    pts = [mpc("0.31", "0.17"), mpc("1.7", "-0.9"), mpc("0.05", "2.2"), VARPI / 2, Z1 + VARPI / 2, mpc("0.9", "0.4")]
    Cs = [f(z) - c1 * H(z) for z in pts]
    for C in Cs[1:]:
        check("K6 f - c1 H constant", C - Cs[0])
    C = Cs[0]
    check("K7 wp(z1 + varpi/2) = -i", wp(Z1 + VARPI / 2) + I)
    check("K7 f(z1 + varpi/2) = i/2", f(Z1 + VARPI / 2) - I / 2)
    check("K7 f(varpi/2) = (1+i)/2", f(VARPI / 2) - (1 + I) / 2)
    check("K7 Re H(z1 + varpi/2) = 0", re(H(Z1 + VARPI / 2)))
    check("K7 Re H(varpi/2) = 2 R(u1)", re(H(VARPI / 2)) - 2 * Rc(U1))
    check("K7 Re(C/c1) = varpi", re(C / c1) - VARPI)
    check("K7 R(u1) = varpi/2", Rc(U1) - VARPI / 2)
    return C


# ---------------------------------------------------------------- Hurwitz kernels (Mathlib normalisation)
def oddK(a, x):
    if x < 1:  # functional equation oddKernel a x = x^{-3/2} sinKernel a (1/x)
        return x ** mpf(-1.5) * sinK(a, 1 / x)
    n0 = int(math.floor(-a))
    return sum((n + a) * exp(-pi * (n + a) ** 2 * x) for n in range(n0 - 12, n0 + 14))


def evenK(b, x):
    if x < 1:
        return x ** mpf(-0.5) * cosK(b, 1 / x)
    n0 = int(math.floor(-b))
    return sum(exp(-pi * (n + b) ** 2 * x) for n in range(n0 - 12, n0 + 14))


def sinK(a, x):
    if x < 1 and x > 0:
        return x ** mpf(-1.5) * oddK(a, 1 / x)
    return sum(2 * n * sin(2 * pi * a * n) * exp(-pi * n * n * x) for n in range(1, 14))


def cosK(b, x):
    if x < 1 and x > 0:
        return x ** mpf(-0.5) * evenK(b, 1 / x)
    return 1 + sum(2 * cos(2 * pi * b * n) * exp(-pi * n * n * x) for n in range(1, 14))


def checks_kernels():
    for a, x in ((mpf("0.3"), mpf("1.7")), (mpf("0.83"), mpf("2.5"))):
        direct = sum((n + a) * exp(-pi * (n + a) ** 2 / x) for n in range(-30, 31))
        check("FE oddKernel", direct - (1 / x) ** mpf(-1.5) * sinK(a, x))
    for A_, B_ in ((mpf("0.7"), mpf("1.9")), (mpf("3.1"), mpf("0.2"))):
        lhs = quad(lambda t: t ** mpf(-1.5) * exp(-B_ / t - A_ * t), [0, 1, inf])
        check("K11 Bessel K_1/2", lhs - sqrt(pi / B_) * exp(-2 * sqrt(A_ * B_)), mpf(10) ** -15)
    for a, b, X, Y in ((mpf(1) / 12, mpf(1) / 6, mpf(144), mpf(36)), (mpf("0.37"), mpf("0.61"), mpf(5), mpf(2))):
        lhs = quad(lambda t: oddK(a, X * t) * evenK(b, Y * t), [0, 1 / X, 1 / Y, 1, inf])
        rho = sqrt(Y / X)
        rhs = 2 / X * sum(sin(2 * pi * n * a) * exp(-2 * pi * n * abs(m + b) * rho)
                          for n in range(1, 80) for m in range(-30, 31))
        check("K12 mixed integral", lhs - rhs, mpf(10) ** -15)


# ---------------------------------------------------------------- the L-side
def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def weight(p, i, j):
    return legendre(((4 * i + 1) ** 2 + (2 * j + 1) ** 2) // 2, p)


def theta(p, t):
    return sum(weight(p, i, j) * oddK(mpf(4 * i + 1) / (4 * p), 16 * p * p * t)
               * evenK(mpf(2 * j + 1) / (2 * p), 4 * p * p * t) for i in range(p) for j in range(p))


def checks_L(p, L):
    eps = (-1) ** ((p + 1) // 4)
    if p <= 7:  # K10 by quadrature (slow)
        val = quad(lambda t: theta(p, t), [0, mpf(1) / (16 * p * p), mpf(1) / (4 * p * p), 1, inf])
        check("K10 L(1) = 4 pi p int theta", 4 * pi * p * val - L, mpf(10) ** -11)
    ssum = sum(weight(p, i, j) * (R(mpf(4 * i + 1) / (4 * p), mpf(2 * j + 1) / (4 * p))
                                  + R(mpf(4 * i + 1) / (4 * p), mpf(2 * j + 1 + 2 * p) / (4 * p)))
               for i in range(p) for j in range(p))
    check("K13 L(1) = sum w R / 4p", ssum / (4 * p) - L, mpf(10) ** -11)
    # K14: gamma_beta = 4 beta - p(1 - i) has weight eps psi(beta) (exact)
    for b1 in range(p):
        for b2 in range(p):
            a_, b_ = 4 * b1 - p, 4 * b2 + p
            assert legendre((a_ * a_ + b_ * b_) // 2, p) == eps * legendre(b1 * b1 + b2 * b2, p)
    tw = sum(legendre(b1 * b1 + b2 * b2, p) * R(mpf(b1) / p - mpf(1) / 4, mpf(b2) / p + mpf(1) / 4)
             for b1 in range(p) for b2 in range(p))
    check("K14 sum psi R = 2 p eps L(1)", tw - 2 * p * eps * L, mpf(10) ** -11)
    check("K14 sum w R = 2 eps sum psi R", ssum - 2 * eps * tw, mpf(10) ** -11)
    # K9: distribution relation, at w = -u1 and at a random point
    for x0, y0 in ((mpf(-1) / 4, mpf(1) / 4), (mpf("0.123"), mpf("0.0371"))):
        tot = sum(R(x0 + mpf(a) / p, y0 + mpf(b) / p) for a in range(p) for b in range(p))
        check("K9 distribution", tot - p * R(p * x0, p * y0), mpf(10) ** -11)
    tot0 = sum(R(mpf(b1) / p - mpf(1) / 4, mpf(b2) / p + mpf(1) / 4)
               for b1 in range(p) for b2 in range(p) if (b1, b2) != (0, 0))
    check("K9 sum_{beta != 0} R = (p+1) varpi/2", tot0 - (p + 1) * VARPI / 2, mpf(10) ** -11)
    # K8, K15
    sq = [(b1, b2) for b1 in range(p) for b2 in range(p) if legendre(b1 * b1 + b2 * b2, p) == 1]
    assert len(sq) == (p * p - 1) // 2, "K14 card squares"
    assert sum(legendre(b1 * b1 + b2 * b2, p) for b1 in range(p) for b2 in range(p)) == 0, "K14 sum psi = 0"
    A = sum(f((b1 + b2 * I) * VARPI / p) for b1, b2 in sq)
    check("K8 A = -conj A", A + conj(A))
    Rsq = sum(R(mpf(b1) / p - mpf(1) / 4, mpf(b2) / p + mpf(1) / 4) for b1, b2 in sq)
    check("K15 A = i(p^2-1)/4 + (i/varpi) sum_sq R", A - (I * (p * p - 1) / 4 + I / VARPI * Rsq), mpf(10) ** -11)
    check("K15 = (K)", A - I * (mpf(p * (p + 1)) / 4 + eps * p * L / VARPI), mpf(10) ** -11)
    check("Re H(beta) = R(beta/p - u1) - R(beta/p + u1)",
          re(H((2 + 3 * I) * VARPI / p)) - (Rc((2 + 3 * I) / p - U1) - Rc((2 + 3 * I) / p + U1)))


def main():
    checks_Z()
    checks_f()
    checks_kernels()
    a = hecke_coeffs(20000)
    nz = [(n, a[n], -1 if n % 4 == 3 else 1) for n in range(1, 20001) if a[n]]
    for p in (3, 7, 11, 19, 23, 43):
        L = mpf(L_value(p, nz)[0])
        checks_L(p, L)
        print(f"p = {p}: done")
    for k, v in worst.items():
        print(f"{k:45s} max error {float(v):.1e}")
    print("all checks of the plan for A_eq pass.")


if __name__ == "__main__":
    main()
