"""Independent 2-adic checks of the proof in docs/twist-central-value.md, section 5ter.

No L-value is used anywhere in this script. It checks every intermediate valuation claim of 5ter
by exact arithmetic (Python Fractions) and Newton polygons, for p = 3, 7, 11, 19, 23, 43
(steps 2-5 of 5ter hold for every prime p = 3 (mod 4); step 6 distinguishes p mod 8).

Notation (as in 5ter). E : y^2 = x^3 - x. s is a square root of 1 - 2i, t a square root of s.
E' : Y^2 + (i-1) XY + Y = X^3 + 2i X^2 - i X, and x = u^2 X + r with u^2 = -2i/s, r = 1/s.
kappa = r^2 + 1 = (2 - 2i)/(1 - 2i). psi_n = n-th division polynomial (odd n: a polynomial in x).
v = valuation above 2 with v(2) = 1.

Part 1 (sympy, symbolic).
  1a. The change of variables x = (1 - 2iX)/t^2, y = (1+i)/t^3 (1 - (1-i)X + 2Y) maps E to E'
      (when t^4 = 1 - 2i); Delta(E') is computed (informative only: good reduction is not used).
  1b. Base cases of the transformation law of division polynomials (5ter, step 2):
      u^6 S'(x') = S(u^2 x' + r), u^8 psi_3'(x') = psi_3(u^2 x' + r),
      u^12 prepsi_4'(x') = prepsi_4(u^2 x' + r), with b_i' given by Silverman's Table III.1.2
      and 4 b8 = b2 b6 - b4^2.
Part 2 (exact, p = 3, 7, 11, 19, 23, 43).
  2a. psi_p for E: degree (p^2-1)/2, leading coefficient p, even.
  2b. psi_p' for E' (recursion over Z[i]): Z[i] coefficients, leading coefficient p, and
      psi_p'(X) == (u^2)^(-(p^2-1)/2) psi_p(u^2 X + r) exactly in Q(i, s)[X].
  2c. The roots of psi_p are the division values wp(beta varpi/p) (numerically, 30 digits), and
      there are (p^2-1)/2 of them, distinct.
  2d. Newton polygons (valuations of ALL roots):
      psi_p(z + r) over Q_2(i, s): every root has v >= 1          (v(x_beta - r) >= 1)
      psi_p(z + i) over Q_2(i):    every root has v = 3/4         (v(x_beta - i) = 3/4)
      Phi(w - 1) over Q_2, psi_p(x) = Phi(x^2): every root v = 3/2 (v(x_beta^2 + 1) = 3/2)
      Phi(kappa (1 + e) - 1) over Q_2(i): every root has v >= 1/2 (v(eps_beta) >= 1/2)
Part 3 (A computed from division values, no L-value; p = 3, 7, 11, 19, 23, 31, 43, 59).
  A = i(a + b sqrt p) with a = p(p+1)/4 and b an integer (rounded, residual < 1e-25); check
  v(A - N(1+3i)) >= 1, N = (p^2-1)/8 (5ter step 6), and v(A) = 1/2 (p = 3 mod 8),
  v(A) >= 1 (p = 7 mod 8, 5ter.7).

Usage: python3 scripts/check_A_2adic_proof.py     (needs sympy and mpmath; about 1 min)
Note: Part 3 finds the integer b by rounding a 40-digit value, so its b is numerical; Parts 1-2 are exact.
"""
import os
import sys
import time
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

FAIL = []


def check(cond, msg):
    print(("  ok   " if cond else "  FAIL ") + msg)
    if not cond:
        FAIL.append(msg)


# ---------------------------------------------------------------- Part 1 (symbolic)
def part1():
    import sympy as sp
    print("Part 1a: the model E'")
    X, Y, t = sp.symbols("X Y t")
    I = sp.I
    x = (1 - 2 * I * X) / t ** 2
    y = (1 + I) / t ** 3 * (1 - (1 - I) * X + 2 * Y)
    e = sp.expand((y ** 2 - (x ** 3 - x)) * t ** 6)
    for _ in range(3):
        e = sp.expand(e.subs(t ** 6, t ** 2 * (1 - 2 * I)).subs(t ** 4, 1 - 2 * I))
    target = Y ** 2 + (I - 1) * X * Y + Y - (X ** 3 + 2 * I * X ** 2 - I * X)
    check(sp.simplify(e - (-8 * I) * (-target)) == 0 or sp.simplify(e + 8 * I * target) == 0,
          "x=(1-2iX)/t^2, y=(1+i)/t^3(1-(1-i)X+2Y) maps y^2=x^3-x to "
          "Y^2+(i-1)XY+Y = X^3+2iX^2-iX  (t^4 = 1-2i)")
    a1, a2, a3, a4, a6 = I - 1, 2 * I, 1, -I, 0
    b2 = a1 ** 2 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 ** 2 + 4 * a6
    b8 = a1 ** 2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 ** 2 - a4 ** 2
    D = sp.expand(-b2 ** 2 * b8 - 8 * b4 ** 3 - 27 * b6 ** 2 + 9 * b2 * b4 * b6)
    print(f"       Delta(E') = {D}, norm {sp.expand(D * sp.conjugate(D))} (odd: good reduction at 1+i;"
          " not used in the proof)")

    print("Part 1b: transformation law of S, psi_3, prepsi_4 (Silverman Table III.1.2)")
    xx, u, r, c2, c4, c6, c8 = sp.symbols("x u r b2 b4 b6 b8")
    B2 = (c2 + 12 * r) / u ** 2
    B4 = (c4 + r * c2 + 6 * r ** 2) / u ** 4
    B6 = (c6 + 2 * r * c4 + r ** 2 * c2 + 4 * r ** 3) / u ** 6
    B8 = (c8 + 3 * r * c6 + 3 * r ** 2 * c4 + r ** 3 * c2 + 3 * r ** 4) / u ** 8
    S = lambda z, b2, b4, b6, b8: 4 * z ** 3 + b2 * z ** 2 + 2 * b4 * z + b6
    P3 = lambda z, b2, b4, b6, b8: 3 * z ** 4 + b2 * z ** 3 + 3 * b4 * z ** 2 + 3 * b6 * z + b8
    P4 = lambda z, b2, b4, b6, b8: (2 * z ** 6 + b2 * z ** 5 + 5 * b4 * z ** 4 + 10 * b6 * z ** 3
                                    + 10 * b8 * z ** 2 + (b2 * b8 - b4 * b6) * z + (b4 * b8 - b6 ** 2))
    rel = {c8: (c2 * c6 - c4 ** 2) / 4}
    for name, f, w in [("S", S, 6), ("psi_3", P3, 8), ("prepsi_4", P4, 12)]:
        d = sp.simplify((u ** w * f(xx, B2, B4, B6, B8) - f(u ** 2 * xx + r, c2, c4, c6, c8)).subs(rel))
        check(d == 0, f"u^{w} {name}'(x) = {name}(u^2 x + r)")
    check(sp.simplify((4 * B8 - (B2 * B6 - B4 ** 2)).subs(rel)) == 0, "4 b8' = b2' b6' - b4'^2")
    # the b_i' of E' are those of the table for u^2 = -2i/s, r = 1/s (s = t^2)
    s = t ** 2
    U2, R = -2 * I / s, 1 / s
    tab = [(0 + 12 * R) / U2, (-2 + 6 * R ** 2) / U2 ** 2, (0 + 2 * R * (-2) + 4 * R ** 3) / U2 ** 3,
           (-1 + 3 * R ** 2 * (-2) + 3 * R ** 4) / U2 ** 4]
    ok = True
    for a, bb in zip(tab, [b2, b4, b6, b8]):
        z = sp.expand(sp.simplify(a - bb) * t ** 16)
        for _ in range(5):
            z = sp.expand(z.subs(t ** 4, 1 - 2 * I))
        ok = ok and sp.simplify(z) == 0
    check(ok, "b_i(E') = table values for (u^2, r) = (-2i/s, 1/s), b(E) = (0, -2, 0, -1)")


# ---------------------------------------------------------------- exact fields
# Q(i): pairs (a, b) of Fractions meaning a + b i.
def gmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def gadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def gneg(x):
    return (-x[0], -x[1])


def ginv(x):
    n = x[0] * x[0] + x[1] * x[1]
    return (F(x[0]) / n, F(-x[1]) / n)


G0, G1 = (F(0), F(0)), (F(1), F(0))
GI = (F(0), F(1))
D_S = (F(1), F(-2))  # s^2 = 1 - 2i


def v2q(q):
    q = F(q)
    if q == 0:
        return None
    k, n, d = 0, q.numerator, q.denominator
    while n % 2 == 0:
        n //= 2
        k += 1
    while d % 2 == 0:
        d //= 2
        k -= 1
    return F(k)


def vg(x):
    """v on Q(i) (unique prime 1+i above 2), v(2) = 1."""
    n = v2q(x[0] * x[0] + x[1] * x[1])
    return None if n is None else n / 2


# Q(i, s): pairs (alpha, beta) of Gaussian rationals meaning alpha + beta s.
def kmul(x, y):
    return (gadd(gmul(x[0], y[0]), gmul(D_S, gmul(x[1], y[1]))), gadd(gmul(x[0], y[1]), gmul(x[1], y[0])))


def kadd(x, y):
    return (gadd(x[0], y[0]), gadd(x[1], y[1]))


def kinv(x):
    n = gadd(gmul(x[0], x[0]), gneg(gmul(D_S, gmul(x[1], x[1]))))
    ni = ginv(n)
    return (gmul(x[0], ni), gneg(gmul(x[1], ni)))


def vk(x):
    """v on Q(i, s): Q_2(i, s) is a quadratic FIELD over Q_2(i) (5ter step 4), so v = v(norm)/2."""
    n = gadd(gmul(x[0], x[0]), gneg(gmul(D_S, gmul(x[1], x[1]))))
    w = vg(n)
    return None if w is None else w / 2


K0, K1 = (G0, G0), (G1, G0)
KS = (G0, G1)


def kfromg(g):
    return (g, G0)


# ---------------------------------------------------------------- polynomials (lists, low degree first)
def padd(f, g, add, zero):
    n = max(len(f), len(g))
    return [add(f[k] if k < len(f) else zero, g[k] if k < len(g) else zero) for k in range(n)]


def pmul(f, g, mul, add, zero):
    if not f or not g:
        return []
    h = [zero] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        if a == zero:
            continue
        for j, b in enumerate(g):
            h[i + j] = add(h[i + j], mul(a, b))
    return h


def trim(f, zero):
    while f and f[-1] == zero:
        f.pop()
    return f


def division_polys(b, nmax, mul, add, neg, zero, one, const):
    """f_n = psi_n (n odd), psi_n / psi_2 (n even), as polynomials in x over the ring of b.
    Mathlib's preΨ'. Recursion derived from psi_{2m+1}, psi_{2m} with S = psi_2^2."""
    b2, b4, b6, b8 = b
    c = const
    M = lambda f, g: trim(pmul(f, g, mul, add, zero), zero)
    A = lambda f, g: trim(padd(f, g, add, zero), zero)
    N = lambda f: [neg(a) for a in f]
    S = [b6, add(b4, b4), b2, c(4)]
    f = {0: [], 1: [one], 2: [one],
         3: [b8, mul(c(3), b6), mul(c(3), b4), b2, c(3)],
         4: [add(mul(b4, b8), neg(mul(b6, b6))), add(mul(b2, b8), neg(mul(b4, b6))), mul(c(10), b8),
             mul(c(10), b6), mul(c(5), b4), b2, c(2)]}
    S2 = M(S, S)
    for n in range(5, nmax + 1):
        m = n // 2
        if n % 2:
            t1 = M(f[m + 2], M(f[m], M(f[m], f[m])))
            t2 = M(f[m - 1], M(f[m + 1], M(f[m + 1], f[m + 1])))
            if m % 2 == 0:
                t1 = M(S2, t1)
            else:
                t2 = M(S2, t2)
            f[n] = A(t1, N(t2))
        else:
            f[n] = M(f[m], A(M(f[m + 2], M(f[m - 1], f[m - 1])), N(M(f[m - 2], M(f[m + 1], f[m + 1])))))
    return f


def taylor_shift(f, a, mul, add):
    """coefficients of f(z + a)"""
    c = list(f)
    d = len(c) - 1
    for k in range(d):
        for j in range(d - 1, k - 1, -1):
            c[j] = add(c[j], mul(a, c[j + 1]))
    return c


def newton_slopes(vals):
    """vals[k] = v(c_k) (None for 0). Returns the list of root valuations (with multiplicity)."""
    pts = [(k, v) for k, v in enumerate(vals) if v is not None]
    hull = []
    for pt in pts:
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2], hull[-1]
            if (y2 - y1) * (pt[0] - x1) >= (pt[1] - y1) * (x2 - x1):
                hull.pop()
            else:
                break
        hull.append(pt)
    roots = []
    for (x1, y1), (x2, y2) in zip(hull, hull[1:]):
        roots += [-(y2 - y1) / (x2 - x1)] * (x2 - x1)
    roots += [None] * pts[0][0]  # roots equal to 0
    return roots


def summary(roots):
    out = {}
    for r in roots:
        out[r] = out.get(r, 0) + 1
    return ", ".join(f"v={k}: {m}" for k, m in sorted(out.items(), key=lambda kv: (kv[0] is None, kv[0] or 0)))


# ---------------------------------------------------------------- Part 2
def part2(PS):
    import mpmath
    from check_A_2adic import wp_v
    from mpmath import mp, mpc
    mp.dps = 40
    q = lambda n: F(n)
    for p in PS:
        t0 = time.perf_counter()
        d = (p * p - 1) // 2
        print(f"Part 2, p = {p} (degree {d})")
        # 2a. psi_p for E over Q
        fE = division_polys((F(0), F(-2), F(0), F(-1)), p, lambda a, b: a * b, lambda a, b: a + b,
                            lambda a: -a, F(0), F(1), q)[p]
        check(len(fE) - 1 == d and fE[-1] == p and all(fE[k] == 0 for k in range(1, d + 1, 2))
              and all(c.denominator == 1 for c in fE),
              "psi_p(E) in Z[x], degree (p^2-1)/2, leading coefficient p, even")
        # 2b. psi_p' for E' over Z[i] and the transformation law
        gq = lambda n: (F(n), F(0))
        # E': (a1, a2, a3, a4, a6) = (i-1, 2i, 1, -i, 0), so (b2, b4, b6, b8) = (6i, -1-i, 1, i)
        bEp = [(F(0), F(6)), (F(-1), F(-1)), (F(1), F(0)), (F(0), F(1))]
        check(gmul((F(4), F(0)), bEp[3]) == gadd(gmul(bEp[0], bEp[2]), gneg(gmul(bEp[1], bEp[1]))),
              "4 b8 = b2 b6 - b4^2 for E'")
        fEp = division_polys(bEp, p, gmul, gadd, gneg, G0, G1, gq)[p]
        check(len(fEp) - 1 == d and fEp[-1] == (p, 0)
              and all(c[0].denominator == 1 and c[1].denominator == 1 for c in fEp),
              "psi_p(E') in Z[i][X], degree (p^2-1)/2, leading coefficient p")
        r = kinv(KS)  # r = 1/s
        u2 = kmul(kfromg((F(0), F(-2))), r)  # u^2 = -2i/s
        fK = [kfromg((c, F(0))) for c in fE]
        g = taylor_shift(fK, r, kmul, kadd)  # psi_p(z + r)
        u2inv = kinv(u2)
        pw = K1
        for _ in range(d):
            pw = kmul(pw, u2inv)
        h = []
        for k in range(d + 1):  # coefficient of X^k in (u^2)^(-d) psi_p(u^2 X + r)
            h.append(kmul(g[k], pw))
            pw = kmul(pw, u2)
        check(all(h[k] == kfromg(fEp[k]) for k in range(d + 1)),
              "psi_p(E')(X) == (u^2)^(-d) psi_p(E)(u^2 X + r) exactly")
        # 2c. roots are the division values
        if p <= 11:
            vals = []
            for a in range(p):
                for b in range(p):
                    if (a, b) != (0, 0):
                        vals.append(wp_v(mp.pi * mpc(a, b) / p))
            ev = lambda z: sum(mpmath.mpf(c.numerator) / c.denominator * z ** k for k, c in enumerate(fE))
            sc = max(abs(c) for c in fE)
            res = max(abs(ev(z)) / (sc * max(1, abs(z)) ** d) for z in vals)
            distinct = []
            for z in vals:
                if all(abs(z - w) > 1e-20 for w in distinct):
                    distinct.append(z)
            check(res < 1e-25 and len(distinct) == d,
                  f"psi_p(wp(beta varpi/p)) = 0 for all beta != 0 (rel. residual {float(res):.1e}),"
                  f" {len(distinct)} distinct values")
        # 2d. Newton polygons
        roots = newton_slopes([vk(c) for c in g])
        check(all(x is not None and x >= 1 for x in roots), f"v(x_beta - r) >= 1  [{summary(roots)}]")
        gi = taylor_shift([(c, F(0)) for c in fE], GI, gmul, gadd)
        roots = newton_slopes([vg(c) for c in gi])
        check(all(x == F(3, 4) for x in roots), f"v(x_beta - i) = 3/4  [{summary(roots)}]")
        Phi = fE[0::2]
        g1 = taylor_shift(Phi, F(-1), lambda a, b: a * b, lambda a, b: a + b)
        roots = newton_slopes([v2q(c) for c in g1])
        check(all(x == F(3, 2) for x in roots), f"v(x_beta^2 + 1) = 3/2  [{summary(roots)}]")
        kappa = gmul((F(2), F(-2)), ginv((F(1), F(-2))))
        # Phi(kappa(1+e) - 1) = Phi1(kappa e) with Phi1(w) = Phi(w + kappa - 1)
        Phi1 = taylor_shift([(c, F(0)) for c in Phi], gadd(kappa, (F(-1), F(0))), gmul, gadd)
        pw, Pe = G1, []
        for c in Phi1:
            Pe.append(gmul(c, pw))
            pw = gmul(pw, kappa)
        roots = newton_slopes([vg(c) for c in Pe])
        check(all(x is not None and x >= F(1, 2) for x in roots),
              f"eps_beta := (x_beta^2+1)/kappa - 1 has v >= 1/2  [{summary(roots)}]")
        print(f"       ({time.perf_counter() - t0:.1f} s)")


# ---------------------------------------------------------------- Part 3
def part3(PS):
    import mpmath
    from mpmath import mp
    from check_A_2adic import A_direct
    mp.dps = 40
    for p in PS:
        A = A_direct(p)
        a = p * (p + 1) // 4
        b = int(mpmath.nint((A.imag - a) / mp.sqrt(p)))
        ok_num = abs(A.real) < 1e-25 and abs((A.imag - a) / mp.sqrt(p) - b) < 1e-25
        N = (p * p - 1) // 8

        def vA(alpha, beta):  # v(alpha + beta sqrt p), alpha, beta in Q(i): Q_2(i, sqrt p) is a field
            n = gadd(gmul(alpha, alpha), gneg(gmul((F(p), F(0)), gmul(beta, beta))))
            return vg(n) / 2

        v_A = vA((F(0), F(a)), (F(0), F(b)))  # A = i a + i b sqrt p
        v_D = vA((F(-N), F(a - 3 * N)), (F(0), F(b)))  # A - N(1+3i)
        want = (v_A == F(1, 2)) if p % 8 == 3 else (v_A >= 1)
        check(ok_num and want and v_D >= 1,
              f"p={p}: A = i({a} + ({b}) sqrt {p}) [from wp values], v(A) = {v_A} "
              f"(want {'1/2' if p % 8 == 3 else '>= 1'}), v(A - N(1+3i)) = {v_D} >= 1, N = {N}")


if __name__ == "__main__":
    T = time.perf_counter()
    part1()
    part2([3, 7, 11, 19, 23, 43])
    print("Part 3: A from division values (no L-value)")
    part3([3, 7, 11, 19, 23, 31, 43, 59])
    print(f"run time: {time.perf_counter() - T:.1f} s")
    print("ALL PASS" if not FAIL else f"FAILURES: {FAIL}")
