# Analytic continuation of `L(E_p, s)`

Lean: `WeakBSD32a/TwistContinuation.lean`. Numerical check: `scripts/check_twist_kernel.py`.

Let `p ≡ 3 (mod 4)` be prime. Let `R(n)` be the set of pairs `(a, b) ∈ ℤ²` with
`a ≡ 1 (mod 4)`, `b` odd and `a² + b² = 2n` (`reps n`). Then `aₙ = ½ ∑_{R(n)} a` (`coeff n`), and

    L(E_p, s) = ∑_{n ≥ 1} (p/n) aₙ n⁻ˢ.

**Claim.** There is an entire function equal to `L(E_p, s)` on `re s > 3/2` (`exists_continuation`).

The proof follows Hecke's method for `E`, done one residue class at a time.

## 1. Absolute convergence for `σ > 3/2` (`summable_twist`)

`|aₙ| ≤ ½ ∑_{R(n)} |a|`, and every pair `(a, b)` lies in exactly one `R(n)`.

Take `(a, b) ∈ R(n)` and let `m = max(|a|, |b|)`. Then `m ≥ 1`, `|a| ≤ m` and `n = (a² + b²)/2 ≥ m²/2`, so

    |a| n^{-σ} ≤ 2^σ m^{1-2σ}.

Summing over all pairs,

    ∑ₙ |aₙ| n^{-σ} ≤ 2^{σ-1} ∑_{x ∈ ℤ² ∖ 0} ‖x‖_∞^{-(2σ-1)}.

This is finite because `2σ - 1 > 2` (Mathlib: `EisensteinSeries.summable_one_div_norm_rpow`).

## 2. The theta kernel (`hasSum_theta`)

For `t > 0`, set `Φ(a, b) = (N/p) a e^{-π(a²+b²)t}` when `a ≡ 1 (mod 4)` and `b` is odd, with
`N = (a² + b²)/2`, and `Φ(a, b) = 0` otherwise.

The family is absolutely summable: `|Φ(a, b)| ≤ |a| e^{-πa²t} · e^{-πb²t}`, a product of two summable
families.

**Grouping by `N`.**

    ∑ Φ = ∑ₙ (n/p) e^{-2πnt} ∑_{R(n)} a = 2 ∑ₙ (n/p) aₙ e^{-2πnt}.

`∑_{R(n)} a` is even, because `(a, b) ↦ (a, -b)` is an involution of `R(n)` without fixed points.

If `R(n) ≠ ∅`, then `2n` is a sum of two odd squares, so `2n ≡ 2 (mod 8)` and `n ≡ 1 (mod 4)`.
Quadratic reciprocity then gives `(n/p) = (p/n)`. If `R(n) = ∅`, then `aₙ = 0`.

**Grouping by classes mod `p`.**

Write `a = 4(pm + i) + 1` and `b = 2(pk + j) + 1` with `0 ≤ i, j < p` and `m, k ∈ ℤ`. This is a bijection
onto the pairs with `a ≡ 1 (mod 4)` and `b` odd.

* `a² + b² ≡ (4i+1)² + (2j+1)² (mod 4p)`, so `N ≡ ((4i+1)² + (2j+1)²)/2 (mod 2p)` and `(N/p) = wᵢⱼ`
  (`weight`).
* With `αᵢ = (4i+1)/(4p)` and `βⱼ = (2j+1)/(2p)`:
  * `a = 4p(m + αᵢ)` and `a²t = (m + αᵢ)² · 16p²t`;
  * `b²t = (k + βⱼ)² · 4p²t`.

So the `(i, j)` class sums, by Mathlib's `hasSum_int_oddKernel` and `hasSum_int_evenKernel`, to

    4p wᵢⱼ · oddKernel(αᵢ, 16p²t) · evenKernel(βⱼ, 4p²t).

**Conclusion.** Summing over the classes gives `∑ Φ = 4p θ_p(t)` (`theta`). Hence

    2p θ_p(t) = ∑ₙ (p/n) aₙ e^{-2πnt}.

## 3. The functional equation (`theta_one_div`)

Mathlib gives

    oddKernel(α, x) = x^{-3/2} sinKernel(α, 1/x),    evenKernel(β, x) = x^{-1/2} cosKernel(β, 1/x).

Apply these at `x = 16p²/t` and `x = 4p²/t`. With `y = 4p²/t`, the scalar factor is

    (4y)^{-3/2} y^{-1/2} = 1/(8y²) = t²/(128p⁴),

so

    θ_p(1/t) = t²/(128p⁴) · θ̂_p(t),    θ̂_p(t) = ∑ wᵢⱼ sinKernel(αᵢ, t/16p²) cosKernel(βⱼ, t/4p²)

(`dual`). Each term of `θ_p` and `θ̂_p` is an exponentially decaying kernel times a bounded one
(`evenKernel − [α = 0]` and `cosKernel − 1` decay). So both kernels are `O(t^r)` at `+∞` for every `r`
(`isBigO_theta`, `isBigO_dual`).

## 4. Mellin transform (`mellin_theta`, `exists_continuation`)

`(θ_p, θ̂_p)` is a strong FE-pair of weight `2` and root number `1/(128p⁴)` (`fePair`). Hence
`Λ = mellin θ_p` is entire (`IsStrongFEPair.differentiable_Λ`).

For `σ > 3/2`, integrate §2 term by term (`hasSum_mellin`; §1 gives the summability):

    Λ(s) = (2p)⁻¹ Γ(s) ∑ (p/n) aₙ (2πn)^{-s} = (2p)⁻¹ (2π)^{-s} Γ(s) L(E_p, s).

So `L(E_p, s) = 2p (2π)^s Λ(s) / Γ(s)` there, and the right-hand side is entire because `1/Γ` is.
