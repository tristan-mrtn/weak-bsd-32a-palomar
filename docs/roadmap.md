# Roadmap: weak BSD for infinitely many curves

## Target

For every prime `p ≡ 3 (mod 8)`, the curve `E_p : y² = x³ − p²x` satisfies

* `L(E_p, 1) ≠ 0` (analytic rank 0), and
* `E_p(ℚ)` is finite (algebraic rank 0),

and there are infinitely many such primes. So the weak Birch–Swinnerton-Dyer statement
"`L(E, 1) ≠ 0` and `rank E(ℚ) = 0`" holds for an infinite family of pairwise non-isomorphic
curves. `L` is Mathlib's `WeierstrassCurve.LFunction` (an Euler product built from point counts
modulo primes), and `L(E_p, 1)` is the value at `1` of any entire function equal to its
`L`-series on `3/2 < re s`.

Every piece is classical. As far as we found, no formal proof of such a family exists: Lean
projects on BSD treat single curves or general Selmer machinery.

## The three pieces

### A. `L(E_p, 1) ≠ 0` (analytic)

From `docs/twist-central-value.md`: `√p · L(E_p, 1) / ϖ` is an odd integer when
`p ≡ 3 (mod 8)`, hence nonzero. Lean: `WeakBSD32a/TwistCentralValue.lean`. Remaining bridges:

1. Mathlib's coefficients equal ours: for a good prime `ℓ`,
   `ℓ + 1 − #E_p(𝔽_ℓ) = (p/ℓ) a_ℓ`, which is Gauss's count of points on `y² = x³ − Dx` (Jacobi
   sums in `ℤ[i]`; **done**, `docs/hecke-gauss.md`). At the bad primes `2` and `p`, the reduction is additive, so the Euler
   factor is `1`, as in `twistCoeff`. This needs a minimal model and the reduction type.
2. Continuation (`exists_continuation`): **done**, sorry-free (`WeakBSD32a/TwistContinuation.lean`,
   `docs/continuation.md`). The twisted theta kernel is a sum over residue classes mod `p` of
   products of Mathlib's Hurwitz kernels, so their functional equations make it a strong FE-pair.

### B. `E_p(ℚ)` finite (algebraic)

For `p ≡ 3 (mod 8)`, `E_p(ℚ) = {O, (0,0), (p,0), (−p,0)}`: `p` is not a congruent number
(Genocchi 1855, Nagell 1929). In modern terms, the 2-Selmer group has rank 2 = `dim E[2]`
(Evink–Top–Top, arXiv:2105.01450), so the rank is 0 and `Ш[2] = 0`.

Two possible routes:

* **Elementary.** Write `x = m/e²`. Then `n² = m(m − pe²)(m + pe²)`; split by gcds; each case
  gives a quartic that is impossible mod 8 or mod `p`, or that admits an infinite descent.
  The work is self-contained and runs on Mathlib's `Affine.Point`.
* **Via M. Stoll's `EllipticCurves`** (github.com/MichaelStollBayreuth/EllipticCurves). It is
  `sorry`-free and has Mordell–Weil and explicit 2-descent with a Selmer rank bound
  (`pow_rank_le_card_of_range_μ_le`). It is built on Lean `v4.37.0-rc2` and a newer Mathlib,
  so it is **incompatible with this project's pinned toolchain** (`v4.36.0`, Mathlib
  `fc4f59e`). Using it means upgrading the toolchain: a decision for later.

### C. Infinitely many primes `p ≡ 3 (mod 8)`

Dirichlet's theorem is in Mathlib: `Nat.forall_exists_prime_gt_and_eq_mod`
(`Mathlib/NumberTheory/LSeries/PrimesInAP.lean`).

## Order of work

| # | Task | State |
|---|---|---|
| 1 | State the final theorem; prove C (`InfiniteFamily.lean`) | done |
| 2 | A: algebraic deduction from (K), rationality and `A²/2` integral; `℘` facts for the square lattice (`SquareLattice.lean`) | done |
| 3 | B: `finite_point` by 2-isogeny descent on `den x` (`Descent.lean`, `docs/descent.md`) | done |
| 4 | A: continuation of `L(E_p, s)` (`TwistContinuation.lean`) | done |
| 5 | A: Hecke and Gauss for `coeff` (`Hecke.lean`, `Gauss.lean`) | done |
| 6 | A: local factors of Mathlib's `LFunction` (`LSeriesBridge.lean`): fully proved | done |
| 7 | A: identity (K) and the 2-adic estimate (`TwistCentralValue.lean`) | 2-adic estimate done; (K): 1 `sorry` |

Task 7 is the hardest: Eisenstein–Kronecker (§3.1), Galois action (§4.1–4.2), 2-adic estimates
(§5). Task 6 needs a minimal model and the reduction type at `2` and `p`.

## Status: finished, no `sorry`

`InfiniteFamily.infinite_setOf_weakBSDRankZero` depends only on `propext`, `Classical.choice` and
`Quot.sound`, and is listed in `Verify.lean`.

* `LSeriesBridge.lean` is `sorry`-free.
* `WeakBSD32a/TwistCentralValue.lean`: `A_eq` (identity (K), §3) is **done** (K1–K15 below), and
  `exists_odd_mul_isIntegral_A_sq_div_two` (§5ter) is **done** (T1–T8). `centralValue_ne_zero`
  (non-vanishing for `p ≡ 3 (mod 8)`) is proved from them.

### Breakdown of `exists_odd_mul_isIntegral_A_sq_div_two` (§5ter)

`TwoIntegral z :⇔ ∃ d : ℤ, Odd d ∧ IsIntegral ℤ (d * z)` (`v(z) ≥ 0` at every prime above `2`).
`s² = 1 − 2i`, `r = 1/s`, `μ = −2i/s`, `κ = r² + 1 = (2−2i)/(1−2i)`, `x_β = ℘(βϖ/p)`, `X_β = (x_β − r)/μ`.

| # | Lemma | Size | State |
|---|---|---|---|
| T1 | `TwoIntegral` is a subring of `ℂ` containing `I` and the algebraic integers | small | done (`TwoIntegral.lean`) |
| T2 | `TwoIntegral α`, `1 + (1+i)α ≠ 0` ⇒ `TwoIntegral (1 + (1+i)α)⁻¹` (constant term of the shifted polynomial is odd) | medium | done (`TwoIntegral.lean`) |
| T3 | `s`, `s⁻¹` are `TwoIntegral`; `1/(1+i)` is not | small | done (`TwoIntegral.lean`) |
| T4 | `isRoot_preΨ'_x`: `x_β` is a root of `preΨ'_p` of `y² = x³ − x` (Mathlib has no link between division polynomials and `[n]P`). Plan: `docs/twist-central-value.md` §5quater (only `℘`-values, no `Φₙ`, `ω`, `σ`, uniformisation) | **large** | done |
| T4a | L1: elliptic Liouville: `f` meromorphic, `Λ`-periodic, order `≥ 0` everywhere ⇒ `f = c` where analytic (`toMeromorphicNFOn`, `IsZLattice.isCompact_range_of_periodic`, `Differentiable.apply_eq_apply_of_bounded`); reusable for K3 | medium | done (`EllipticLiouville.lean`) |
| T4b | L2, L3: `℘'` not locally zero; `℘'' = 6℘² − g₂/2` off `Λ` (differentiate `derivWeierstrassP_sq`) | small | done (`EllipticLiouville.lean`) |
| T4c | L4: pole removal at `0`: `c₂℘² + c₁℘ + c₀` (`cᵢ` analytic, `c₂`, `c₁` even) has order `≥ 0` if `c₂(0) = 0`, `c₂''(0) + 2c₁(0) = 0` (`℘ = ℘[L - 0] + 1/u²`) | medium | done (`EllipticLiouville.lean`) |
| T4d | L5: `(℘(u+v) − T)(℘(u−v) − T)(℘u − ℘v)² − Q(℘u, ℘v, T)` is constant in `u` (T4a; orders at `±v + Λ`; T4c at `Λ` with T4b) | **large** | done (`WeierstrassQ.lean`) |
| T4e | L6: the constant is `0` (symmetry in `u ↔ v`, half periods `ϖ/2`, `iϖ/2`): identity (Q), `Q` symmetric | small–medium | done (`WeierstrassQ.lean`) |
| T4f | L7: from (Q): `℘(u+v) + ℘(u−v)` formula; `℘u = ℘v ⇒ ℘'v = 0`; duplication `℘(2z)℘'(z)² = (℘(z)²+1)²` (`z, 2z ∉ Λ`); `℘'(z) ≠ 0` for `z, 2z ∉ Λ` | small | done (`DivisionRoot.lean`) |
| T4g | L8: `normEDS (℘'z) (Ψ₃(℘z)) (preΨ₄(℘z)) n = preΨ'_n(℘z)·(℘'z if n even)` (`normEDS_ofNat`, `map_preNormEDS'`) | small | done (`DivisionRoot.lean`) |
| T4h | L9: `W_{N+1}W_{N−1} = W_N²(℘z − ℘(Nz))`, `W_N ≠ 0` for `z, …, Nz ∉ Λ`, by induction with `IsEllipticSequence.normEDS` (`rel (N−1) 2 1 0`) and (Q) | medium | done (`DivisionRoot.lean`) |
| T4i | L10: at `z₀ = βϖ/p`: `℘((p−1)z₀) = ℘(z₀)`, so `W_p W_{p−2} = 0`, `W_{p−2} ≠ 0`; conclude with T4g | small–medium | done (`DivisionRoot.lean`) |
| T5 | Lemma T: `preΨ'_n(W₁)(μX + r) = μ^e · preΨ'_n(W')`, `W'` over `ℤ[i]`, leading coefficient `p`; so a root `z` of `preΨ'_p(W₁)` has `TwoIntegral ((z − r)/2)` | medium | done (`DivisionPolyChange.lean`) |
| T6 | `x_β² + 1 = κ(1 + (1+i)T_β)` with `TwoIntegral T_β` (`T_β = (1−2i)Y(Y+r)`, `Y = (x_β − r)/2`), and `x_β² + 1 ≠ 0` | small | done (`TwistCentralValue.lean`) |
| T7a | a rotation-invariant sum over a rotation-stable set without `0` is `4 Σ_D` (`exists_sum_eq_four_mul`) | medium | done (`DivisionValues.lean`) |
| T7b | `x(iβ) = −x(β)`, squares stable under `β ↦ iβ` (`x_rot`, `rot_mem_squares`) | small | done (`DivisionValues.lean`) |
| T7c | involution `β ↦ iβ`: `A = Σ_{squares} i/(x_β² + 1)`, and `i/κ = (1+3i)/4` | small | done (`TwistCentralValue.lean`) |
| T8 | `A = (1+3i) Σ_D u_β` with `u_β = (1 + (1+i)T_β)⁻¹` `TwoIntegral` (T2), so `A²/2 = (−4+3i)(Σ_D u_β)²`: conclusion (`N` is not needed) | small | done (`TwistCentralValue.lean`) |

T4 + T5 give `twoIntegral_x_sub_div_two` (`TwoIntegral ((x_β − r)/2)`), from which
`exists_odd_mul_isIntegral_A_sq_div_two` is proved. All of T1–T8 is proved: `exists_odd_mul_isIntegral_A_sq_div_two` is sorry-free.
Order: T1, T3, T2, T7a–b, then T6, T7c, T8 (with T4 + T5 as one stated lemma), T5, then T4 (shared with `A_eq`: T4a is also needed in §3.2).

### Breakdown of `A_eq` (identity (K), §3): done

Plan: `docs/twist-central-value.md` §3bis (real parts of a cotangent series; no `ζ`, no Legendre relation,
no Kronecker limit formula; every identity checked by `scripts/check_A_eq_plan.py`).
`u₁ = (1−i)/4`, `z₁ = ϖu₁`, `F = 1/(℘ − i)`, `cotZ u = Σₙ π cot π(u + ni)` (symmetric), `R(x, y) = Re cotZ(x + iy)`,
`ψ(β) = ((a²+b²)/p)`, `ε = (−1)^((p+1)/4)`.

| # | Lemma | Size | State |
|---|---|---|---|
| K1 | `cotZ`: tail bound from `pi_mul_cot_pi_q_exp`, analytic off `ℤ[i]`, meromorphic, principal part `1/u` at `0`; `1`-periodic, odd, commutes with `conj` (everywhere, junk values included) | medium–large | done (`CotSeries.lean`) |
| K2 | `cotZ (u + i) = cotZ u − 2πi` (telescoping partial sums, `cot π(u ± Ni) → ∓i`) | small–medium | done (`CotSeries.lean`) |
| K3 | `R` is `ℤ²`-periodic, odd, even in `y`; for `y ∉ ℤ`, `R(x, y) = Σ_{m∈ℤ} Σ_{n≥1} 2π sin(2πnx) e^{−2πn|y+m|}` | medium | done (`CotSeries.lean`) |
| K4 | simple poles: `g/φ − g(z₀)/(φ'(z₀)(z − z₀))` has order `≥ 0` at a simple zero `z₀` of `φ` | small–medium | done (`CotSeries.lean`) |
| K5 | `℘'(z₁) = 2(1−i)` (sign: `h(s) = −i℘((1−i)ϖs)` is real, `h(1/4) = 1`, `h(1/2) = 0`, `h' ≠ 0` on `(0, 1/2)`; MVT + IVT; uses L7d) | medium | done (`DivisionValueSum.lean`) |
| K6 | `F = c₁(cotZ(z/ϖ − u₁) − cotZ(z/ϖ + u₁)) + C` off `Λ ∪ (±z₁ + Λ)`, `c₁ = (1+i)/(4ϖ)` (L1 = T4a; `℘ = i` only on `±z₁ + Λ` by L7b + K5; K4 at `±z₁`) | medium | done (`DivisionValueSum.lean`) |
| K7 | `Re(C/c₁) = ϖ`, `R(1/4, −1/4) = ϖ/2` (from `F(ϖ/2) = (1+i)/2`, `F(z₁ + ϖ/2) = i/2`, K3 symmetries) | small | done (`DivisionValueSum.lean`) |
| K8 | `conj A = −A` (`(a, b) ↦ (−b, −a)` on squares, `x ↦ −conj x`; as `x_rot`) | small | done (`DivisionValueSum.lean`) |
| K9 | distribution: `Σ_{a,b<p} R(x + a/p, y + b/p) = p R(px, py)`; so `Σ_{β≠0} R(β/p − u₁) = (p+1)ϖ/2` | medium | done (`CotSeries.lean`) |
| K10 | `IsLFunction p L → L 1 = 4πp ∫₀^∞ θ_p` (identity theorem, `IsStrongFEPair.Λ_eq`; expose the witness of `exists_continuation`) | small | done (`TwistValue.lean`) |
| K11 | `∫₀^∞ t^{−3/2} e^{−B/t − At} dt = √(π/B) e^{−2√(AB)}` (`s ↦ 1/s`, `v = √s − 1/√s`, `integral_gaussian`; not in Mathlib) | medium | done (`TwistValue.lean`) |
| K12 | `∫₀^∞ oddKernel a (Xt) evenKernel b (Yt) dt = (2/X) Σ_{n≥1, m∈ℤ} sin(2πna) e^{−2πn|m+b|√(Y/X)}` for `b ∉ ℤ` (FE of the odd kernel only, K11, `integral_tsum_of_summable_integral_norm`) | medium | done (`TwistValue.lean`) |
| K13 | `L(1) = (1/4p) Σ_{i,j<p} wᵢⱼ (R(αᵢ, βⱼ/2) + R(αᵢ, (βⱼ+1)/2))` (K10, K12 with `ρ = 1/2`, split `m` even/odd, K3) | small–medium | done (`TwistValue.lean`) |
| K14 | (a) the sum of K13 is `2ε Σ_β ψ(β) R(β/p − u₁)` (classes mod `4p`, `γ = 4β − p(1−i)`, weight `εψ(β)` by `jacobiSym.at_two`); (b) `#squares = (p²−1)/2`, `Σ ψ = 0` | medium | done (`TwistValue.lean`) |
| K15 | assembly: `A = (i/2ϖ) Re(A/c₁)` (K8), `Re(A/c₁) = 2Σ_sq R(β/p − u₁) + Nϖ`, split `[ψ = 1] = (1+ψ)/2` (K9, K13, K14), `√p² = p` | small–medium | done (`TwistCentralValue.lean`) |

Order: K4, K1–K3, K5–K8 (the `F`-side), K11, K12, K10, K13 (the `L`-side), K9, K14, K15. Rough total
1100–1600 lines; hardest K1 and K14.

`lake build` must then report no warning at all.

## Known risks

* The 2-adic estimate (Razar R 4.11, 4.16) now has a complete paper proof in
  `docs/twist-central-value.md` §5ter (`v(A − (1+3i)N) ≥ 1`, so `v(A) = 1/2` for `p ≡ 3 (mod 8)`),
  checked by `scripts/check_A_2adic_proof.py`. It uses two facts absent from Mathlib: the
  uniformisation `ℂ/Λ ≅ E(ℂ)` and `[n]P = O ⇒ ψ_n(x(P)) = 0`. §4 (integrality at odd primes) is no
  longer needed (§5bis).
* Stoll's `EllipticCurves` is not usable without upgrading the toolchain; it is not needed now that
  `finite_point` is proved.

## Sources

* M. J. Razar, Amer. J. Math. 96 (1974) 104–126.
* B. J. Birch, H. P. F. Swinnerton-Dyer, Crelle 218 (1965) 79–108.
* J. Evink, J. Top, J. Top, *A remark on prime (non)congruent numbers*, arXiv:2105.01450.
* M. Stoll, `EllipticCurves` (Lean 4), github.com/MichaelStollBayreuth/EllipticCurves.
