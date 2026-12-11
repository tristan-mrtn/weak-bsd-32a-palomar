# Mathlib's `L`-series of `E_p` is the twisted Hecke series

Goal (`LSeries_curve_eq`, `WeakBSD32a/LSeriesBridge.lean`): for `E_p : y² = x³ − p²x`,
`(curve p).LSeries s = ∑ (p/n) aₙ n⁻ˢ` with `aₙ = coeff n` (`WeakBSD32a/Basic.lean`).

## 0. What Mathlib defines

`WeierstrassCurve.LFunction W` is a formal Dirichlet series in `ArithmeticFunction ℤ`. It is the
`eulerProduct`, over the primes `v` of `𝓞 ℚ`, of `ofPowerSeries q (1 / f_v(T))`, where:
* `q = Nat.card` of the residue field of `ℤ_v`;
* `f_v = 1 − a T + q T²` in case of good reduction, with `a = q + 1 − #W_min(𝔽_v)`;
* `f_v = 1 ∓ T` in case of multiplicative reduction;
* `f_v = 1` in case of additive reduction.

`W.LSeries s = LSeries (↑ ∘ W.LFunction) s`. Apart from these definitions, Mathlib has
`isMultiplicative_eulerProduct` and the partial-product convergence lemmas, and nothing else about
the values of `LFunction`.

## 1. Reduction to the coefficients (proved)

Two `LSeries` with the same coefficients for `n ≠ 0` are equal (`LSeries_congr`), so it is enough to
show `(curve p).LFunction = twistFn p` as arithmetic functions. Both are multiplicative, so by
`IsMultiplicative.eq_iff_eq_on_prime_powers` it is enough to compare them on `ℓᵏ`
(`LFunction_curve_eq`, proved from the lemmas below):

| `ℓ` | `LFunction (ℓᵏ)` | `(p/ℓᵏ) coeff(ℓᵏ)` |
|---|---|---|
| `2` | `0` (additive) | `coeff(2ᵏ) = 0` |
| `p` | `0` (additive) | `(p/p) = 0` |
| other | `heckeSeq a_ℓ(E_p) ℓ k` | `(p/ℓ)ᵏ heckeSeq (coeff ℓ) ℓ k` |

Here `heckeSeq a q` is the coefficient sequence of `1/(1 − aT + qT²)`. In the last row, the two
sides agree because:
* `a_ℓ(E_p) = (p/ℓ) a_ℓ(E)` (§4);
* `a_ℓ(E) = coeff ℓ` (§5);
* `heckeSeq (u a) q k = uᵏ heckeSeq a q k` for `u = ±1` (proved).

## 2. Status

| lemma | content | status |
|---|---|---|
| `heckeSeq_mul` | twisting the recursion by a sign | proved |
| `trace_twist` | `a_ℓ(y² = x³ − c²x) = χ(c) a_ℓ(y² = x³ − x)` | proved |
| `LFunction_curve_eq`, `LSeries_curve_eq` | assembly | proved, modulo the rest |
| `LFunction_curve_isMultiplicative` | `ofPowerSeries` is multiplicative, then `isMultiplicative_eulerProduct` | proved (`LFunction_isMultiplicative`, `card_residue`) |
| `LFunction_curve_prime_pow_good` | §3 | sorry (hard: infrastructure) |
| `LFunction_curve_prime_pow_bad` | §3; needs `p ≠ 2` | proved (`localPolynomial_curve`, `no_good_no_mult`, `eulerProduct_apply_pow`) |
| `trace_eq_coeff` | Gauss, §5 | proved (`WeakBSD32a/Gauss.lean`, `docs/hecke-gauss.md`) |
| `coeff_mul`, `coeff_prime_pow` | Hecke, §5 | proved (`WeakBSD32a/Hecke.lean`, `docs/hecke-gauss.md`) |
| `coeff_two_pow` | `a² + b² = 2^{k+1}` with `a`, `b` odd forces `k = 0`, since `a² + b² ≡ 2 (mod 8)` | proved |

## 3. Local factors

* **The Euler product at `ℓᵏ`.** The factor at `v ≠ ℓ` is supported on powers of `q_v ≠ ℓ`, so
  it contributes `1` at `ℓᵏ`. Hence `LFunction (ℓᵏ)` is the `T^k`-coefficient of `1/f_ℓ`. Needed:
  `HeightOneSpectrum (𝓞 ℚ)` is the set of primes, and `Nat.card` of the residue field of `ℤ_ℓ` is `ℓ`.
* **Good reduction at `ℓ ∤ 2p`.** `Δ = 64 p⁶` is an `ℓ`-adic unit, so the integral model is
  minimal and has good reduction. Its reduction is `y² = x³ − p²x` over the residue field
  `≅ 𝔽_ℓ`, so `a = ℓ + 1 − (1 + #affine points) = trace ℓ (p²)`.
* **Additive reduction at `2` and `p`.** `v(Δ) = 6 < 12`, so the model is minimal. `c₄ = 48p²`
  vanishes mod `2` and mod `p`, and the reduction is singular, so the reduction is additive and
  `f = 1`.

## 4. Quadratic twist (proved)

There are `1 + χ(a)` square roots of `a` in `𝔽_ℓ`, so `a_ℓ(y² = x³ − cx) = −∑ₓ χ(x³ − cx)`.
Substituting `x ↦ c x`, we get `χ((cx)³ − c²·cx) = χ(c)³ χ(x³ − x) = χ(c) χ(x³ − x)`.

## 5. Gauss and Hecke (proved)

The detailed proof is `docs/hecke-gauss.md`; this section is the outline.

`coeff n = ½ ∑ a`, over the `(a, b)` with `a ≡ 1 (mod 4)`, `b` odd and `a² + b² = 2n`. Up to
normalisation, this is the Hecke character of `ℚ(i)` attached to `32a`: `coeff n = ∑_{N𝔞 = n} ψ(𝔞)`.
* **Gauss** (Ireland–Rosen, ch. 18, §4).
  * For `ℓ ≡ 3 (mod 4)`, both sides are `0`. For `x ↦ −x`, `χ(−1) = −1`; and `2ℓ` is not a sum of
    two odd squares.
  * For `ℓ ≡ 1 (mod 4)`, `−∑ χ(x³ − x) = 2a`, where `ℓ = a² + b²` and `a + bi ≡ 1 (mod 2 + 2i)`.
    This goes through the quartic Jacobi sum `J(χ₄, χ₂)`; Mathlib has `jacobiSum`.
* **Hecke.** `coeff` is multiplicative, and `coeff(ℓᵏ)` satisfies the recursion of
  `1/(1 − coeff(ℓ) T + ℓ T²)`. Both come from unique factorisation in `ℤ[i]` (Mathlib:
  `GaussianInt`, `Nat.Prime.sq_add_sq`).

## 6. Order of work

1. `LFunction_curve_isMultiplicative`, then the Euler product at prime powers.
2. The local factors (§3): this is new Mathlib-level infrastructure.
3. Hecke and Gauss (§5): **done**.
