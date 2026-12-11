# Journal

Newest entry last. Each entry: what was done, what was learned, what is next.

## 2026-12-10

All of the work so far happened on this day, in eight pull requests.

* **Start.** Paper proof (`docs/twist-central-value.md`), numerical checks (`scripts/`) and the
  Lean statements with `sorry`. Main statement stated for the family `p ≡ 3 (mod 8)`.
* **#1 `InfiniteFamily`.** Piece C proved with Dirichlet's theorem.
* **#2 central value.** Integrality and parity of the central value deduced from (K).
* **#3 CI.** Build, axiom check, frozen main statement, kernel replay, numerical checks.
* **#4 square lattice.** `℘` facts: `g₂ = 4`, `g₃ = 0`, `℘(iz) = −℘(z)`, `℘(ϖ/2) = 1`,
  `℘(ϖ/(2+2i)) = i`. Mathlib has no addition formula, so the last one splits `ϖℤ[i]` into the
  cosets of `(1+i)ϖℤ[i]`.
* **#5 descent.** `finite_point` proved by an explicit 2-isogeny descent on `den x`, with no group
  law and no Mordell–Weil. A 2-Selmer computation alone was not enough.
* **#6 L-series bridge.** `LSeries_curve_eq` reduced to three local-factor lemmas, Gauss and Hecke.
* **#7 continuation.** `exists_continuation` proved: the twisted theta kernel is a sum over
  residue classes mod `p` of products of Mathlib's Hurwitz kernels, hence a strong FE-pair.
* **#8 Hecke and Gauss.** Multiplicativity, prime-power recursion, `coeff (2ᵏ) = 0`, and
  `trace_eq_coeff` (Gauss's count of points on `y² = x³ − x`).
* **#9 cleanup.** Removed `FEPair`, `Positivity`, `Dirichlet` and `LOne` (10 `sorry`, not imported
  by the main chain, replaced by `TwistContinuation`). Fixed every Lean linter warning
  (unused section variable, `haveI`, unused variable, module-system import of Mathlib). Local
  build now shows only the 6 remaining `sorry`. README and roadmap rewritten.

**Lessons.** Proving the continuation through Mathlib's Hurwitz kernels made the hand-written
positivity route unnecessary. `lake` warns when a file imports `Mathlib` without `module`.

**State.** 6 `sorry`: 3 in `LSeriesBridge.lean`, 3 in `TwistCentralValue.lean`.
**Next.** The three local-factor lemmas (`LFunction_curve_isMultiplicative`, `_prime_pow_good`,
`_prime_pow_bad`), then the central-value lemmas (`A_eq`, `centralValue_rat`,
`isIntegral_A_sq_div_two`).

## 2026-12-10 (continued)

* **Critical reading of `docs/twist-central-value.md`.** The argument of §4 (rationality, integrality
  at odd primes) and the case `p ≡ 7 (mod 8)` are not needed for non-vanishing: `A` algebraic and
  `v(A) > 0` at one prime above `2` are enough (§5bis). The estimates of §5.3 come from Razar and
  are not independently checked; they are the main risk.
* **`LFunction_isMultiplicative` proved** (`LSeriesBridge.lean`). The residue field of the
  completion at `v` has `ℓ` elements (`card_residue`, from `Rat.HeightOneSpectrum.primesEquiv` and
  `PadicInt.residueField`), so each local factor `ofPowerSeries ℓ f`, with `f(0) = 1`, is
  multiplicative.


* **`LFunction_curve_prime_pow_bad` proved.** The Euler product at `ℓᵏ` is the local factor at `ℓ`
  (`eulerProduct_apply_pow`, `LFunction_apply_prime_pow`). At `ℓ = 2` and `ℓ = p` the valuations
  are `v(Δ) = exp(−6)` and `v(c₄) = exp(−a)`, `a > 0` (`valuation_natCast`); a change of variable
  multiplies them by `u⁻¹²` and `u⁻⁴`, so no model has good or multiplicative reduction
  (`no_good_no_mult`), the local polynomial is `1` (`localPolynomial_eq_one`) and the factor
  vanishes at `ℓᵏ`.
  **The statement now needs `p ≠ 2`**: for `p = 2` the curve `y² = x³ − 4x` has `v₂(Δ) = 12`, and
  the valuations alone no longer exclude good reduction (integrality of the change of variable
  would be needed). `p ≠ 2` is added to `LFunction_curve_eq`, `LFunction_curve_apply`,
  `LSeries_curve_eq`; `isLFunction_iff` gets it from `p ≡ 3 (mod 4)`. The main statement is
  unchanged.

* **`LFunction_curve_prime_pow_good` proved; `LSeriesBridge.lean` is `sorry`-free.** Point count is
  invariant under change of variable (`card_point_variableChange`); for `Δ` a unit the minimal model
  reduces to `W₀ mod ℓ` (`card_reduction_minimal`), so `localPolynomial = 1 − aT + ℓT²` with
  `a = ℓ + 1 − #E(𝔽_ℓ)` (`localPolynomial_of_isUnit_Δ`). For `curveR` (`y² = x³ − p²x` over the
  completion's integers, `Δ = 64p⁶` a unit when `ℓ ∤ 2p`) the count over the residue field equals
  that over `ZMod ℓ` (`card_points_curveR`), so `a = trace ℓ (p²)`.

**State.** 3 `sorry`, all in `TwistCentralValue.lean` (`A_eq`, `centralValue_rat`,
`isIntegral_A_sq_div_two`).
**Next.** Rewrite the central-value statements per `docs/twist-central-value.md` §5bis, then attack
identity (K).

## 2026-12-10 (orchestration, step 1)

* **Environment.** The session's network now allows the Lean release and Mathlib cache hosts; `lake build`
  shows only the 3 known `sorry`, `check_axioms.sh` OK.
* **Numerical check of `v₂(A)`** (`scripts/check_A_2adic.py`, added to CI). For every prime `p ≡ 3 (mod 8)`,
  `p ≤ 200`, `A` computed from division values is `i(p(p+1)/4 − S_p√p)` and `v(A) = 1/2`. All pass.
  The value quoted for `p = 3` in the note was `i(3 + √3)`; it is `i(3 − √3)` (fixed).
**Next.** Paper proof of the 2-adic estimate (§5.3), separating checked and unchecked steps.

## 2026-12-10 (orchestration, step 2)

* **Paper proof of the 2-adic estimate** (`docs/twist-central-value.md` §5ter, all steps verified).
  With `s² = 1 − 2i`, `r = 1/s`, `x = μX + r` (`μ = −2i/s`) the curve gets a model over `ℤ[i]`; the
  division polynomial transforms by weight (Lemma T), so `X_β` is integral and `v(x_β − r) ≥ 1`.
  Then `x_β² + 1 = κ(1 + ε_β)`, `κ = r² + 1`, `v(κ) = 3/2`, `v(ε_β) ≥ 1/2`; grouping squares in
  `μ₄`-orbits gives `A = (1+3i)(N + η)`, `N = (p²−1)/8`, `v(η) ≥ 1/2`. So `v(A) = 1/2` for
  `p ≡ 3 (mod 8)`. Razar's model quoted in §5.1 was wrong; the proof does not use it.
  Checked by `scripts/check_A_2adic_proof.py` (Newton polygons, no L-value; added to CI).
* **Not in Mathlib:** the uniformisation `ℂ/Λ ≅ E(ℂ)` and `[n]P = O ⇒ ψ_n(x(P)) = 0`; both are also
  needed for "`A` algebraic".
**Next.** Rewrite `centralValue_rat` and `isIntegral_A_sq_div_two` as "A algebraic" and "v₂(A) > 0".

## 2026-12-10 (orchestration, step 3)

* **Statements rewritten per §5bis.** `centralValue_rat`, `isIntegral_A_sq_div_two` and the parity theorem
  `exists_int_eq_centralValue_and_modEq` are removed. The new `exists_odd_mul_isIntegral_A_sq_div_two`
  (`∃ d` odd, `d · A²/2` algebraic integer, for `p ≡ 3 (mod 8)`) says "`A` algebraic and `v(A²/2) ≥ 0`
  above `2`" without valuations. `centralValue_ne_zero` (proved) deduces non-vanishing: if `S = 0`, (K)
  gives `A = im`, `m = p(p+1)/4` odd, and `d m²/2` would be an integer. `L_one_ne_zero` uses it.
  `exists_int_of_mul_sq` stays (named in the frozen `Verify.lean`), unused.
* Mathlib (`fc4f59e`) has neither the addition formula for `℘` nor `x([n]P) = Φₙ/ΨSqₙ`: T4 below is large.
**State.** 2 `sorry`: `A_eq`, `exists_odd_mul_isIntegral_A_sq_div_two`. Breakdown in `docs/roadmap.md`.
**Next.** T1–T3 (`TwoIntegral`).

## 2026-12-10 (orchestration, step 4: T1, T3)

* **`TwoIntegral.lean`** (sorry-free): `TwoIntegral z :⇔ ∃ d` odd, `d·z` algebraic integer; closed under
  `+ − ·`, powers, finite sums, division by odd integers; contains `I`; `2⁻¹` and `(1+i)⁻¹` are not
  `TwoIntegral`; for `s² = 1 − 2i`, `s` and `s⁻¹` are. Namespace `WeakBSD32a` (not
  `WeakBSD32a.TwoIntegral`, which trips the `dupNamespace` linter on `TwoIntegral.*` names).
* **T2 proved** (`TwoIntegral.inv_one_add_two_mul`, `.inv_one_add_one_add_I_mul`): `2β` is a root of
  `f.scaleRoots 2`, so `d + 2β` is a root of a monic integer polynomial with odd constant term.
* **T7a, T7b proved** (`DivisionValues.lean`; `squares` and `A` moved there unchanged): `rot (a,b) = (−b,a)`,
  `x(rot β) = −x β`, and a rotation-invariant sum over a rotation-stable set is 4 times a sum.
  Simplification: the involution `β ↦ iβ` gives `A = Σ i/(x²+1)`; grouping by 4 gives
  `A²/2 = (−4+3i)(Σ_D u_β)²` with `u_β` `TwoIntegral`, so `N = (p²−1)/8` odd is not needed.
* **T6, T7c, T8 proved**: `exists_odd_mul_isIntegral_A_sq_div_two` now follows from the single `sorry`
  `twoIntegral_x_sub_div_two` (`TwoIntegral ((x_β − s⁻¹)/2)`, T4 + T5).
**State.** 2 `sorry`: `A_eq`, `twoIntegral_x_sub_div_two`.
* **T5 proved** (`DivisionPolyChange.lean`): Lemma T by strong induction on `preΨ'_odd`/`_even` (weights
  `μ³, μ⁴, μ⁶` for `Ψ₂Sq, Ψ₃, preΨ₄`), the model `W'` (`a = (i−1, 2i, 1, −i, 0)`) over `GaussianInt`, and
  "a root of a polynomial with integral coefficients and odd leading coefficient is `TwoIntegral`".
  `TwoIntegral.intro` added: definitions are not exposed across modules.
**State.** 2 `sorry`: `A_eq`, `isRoot_preΨ'_x` (T4).
* **Plan for T4** (`docs/twist-central-value.md` §5quater, roadmap T4a–T4i): only values of `℘`. Identity
  (Q) `(℘(u+v)−T)(℘(u−v)−T)(℘u−℘v)² = Q(℘u,℘v,T)` by Liouville, then
  `W_{N+1}W_{N−1} = W_N²(℘z − ℘(Nz))` for `W = normEDS(℘', Ψ₃(℘), preΨ₄(℘))`; at `z₀ = βϖ/p`,
  `℘((p−1)z₀) = ℘(z₀)` gives `W_p = preΨ'_p(℘ z₀) = 0`. (Q) checked numerically, the induction by sympy.
* **T4f–T4i proved** (`DivisionRoot.lean`): corollaries of (Q) (S-form, duplication, `℘' ≠ 0` off the
  half periods), `normEDS` ↔ `preΨ'`, the multiplication formula `C(N)`, and the assembly: `isRoot_preΨ'_x`
  is proved from identity (Q), stated as `weierstrassP_Q` (`WeierstrassQ.lean`, `sorry`; checked
  numerically to `10⁻⁴⁰`).
**State.** 2 `sorry`: `A_eq`, `weierstrassP_Q`. The 2-adic side depends only on (Q).
* **T4a, T4b proved** (`EllipticLiouville.lean`): `exists_eq_const_of_periodic` (meromorphic, `Λ`-periodic,
  order `≥ 0` everywhere ⇒ constant where analytic), `apply_eq_apply_of_periodic`,
  `eventually_derivWeierstrassP_ne_zero`, `deriv_derivWeierstrassP` (`℘'' = 6℘² − g₂/2`).
* **T4c proved**: `meromorphicOrderAt_quadratic_weierstrassP_nonneg` (`R = ℘[L − 0] = u²S`,
  `c₂ + c₁u² = u⁴M`, so the function agrees near `0` with an analytic one).
* **T4d proved**: `exists_Q_const` (L5, square lattice): the defect of (Q) is constant in `u`, by L1 with
  orders checked at analytic points, at `u₀ ± v ∈ Λ` (order `≥ 2` when `2v ∈ Λ`), and at `0` via L4.
* **T4e proved: identity (Q) holds** (`weierstrassP_Q`), so `exists_odd_mul_isIntegral_A_sq_div_two` is
  sorry-free (standard axioms only) and listed in `Verify.lean`. The 2-adic side of §5bis is finished.
**State.** 1 `sorry`: `A_eq` (identity (K)).
**Next.** Break `A_eq` down (Eisenstein–Kronecker, §3).

## 2026-12-10 (orchestration, A_eq: checks and plan)

* **R 2.16, R 2.18 checked** (`scripts/check_twist_central_value.py`): `S₀−S₁+S₂−S₃ = 2ipε L/ϖ`,
  `S₀+S₁+S₂+S₃ = ip(p+1)/2`, `A = S₀+S₂`, for `p = 3, …, 43`, errors `< 10⁻¹²`.
* **Plan for `A_eq`** (`docs/twist-central-value.md` §3bis, roadmap K1–K15). Route without Weierstrass `ζ`,
  Legendre or Kronecker's limit formula: `1/(℘ − i) = c₁(Z(u−u₁) − Z(u+u₁)) + C` with the cotangent series
  `Z(u) = Σₙ π cot π(u+ni)` (Liouville, L1); `A` is purely imaginary, so only `R = Re Z` (`ℤ²`-periodic)
  matters. On the `L` side, the strong FE-pair of `TwistContinuation` gives `L(1) = 4πp ∫₀^∞ θ_p`; the
  functional equation of the odd kernel alone turns it into the double series of `R`. Every K-identity and
  (K) checked by `scripts/check_A_eq_plan.py` (~2 min). K5 (sign of `℘'(z₁)`) is needed: algebra only gives
  `℘'(z₁)²`. Estimate 1100–1600 lines.
**Next.** K-statements with `sorry` (new file), then K1…K15.

## 2026-12-10 (orchestration, A_eq: K-statements)

* **K1–K15 stated with `sorry`**, everything compiles: `CotSeries.lean` (`cotZ`, `R`; K1–K4, K9),
  `DivisionValueSum.lean` (K5–K8, `sum_R_ne_zero`), `TwistValue.lean` (K10–K14; not a module, since
  `TwistContinuation` is not), K15 `A_eq_assembly` in `TwistCentralValue.lean`, `A_eq := A_eq_assembly`.
  K10, K13 spell out the hypotheses of `IsLFunction` (defined downstream). Added `psi_eq_one_iff` (K14).
**State.** 30 `sorry`, all K-lemmas. **Next.** K1 (`CotSeries.lean`).
* **K1 proved** (`CotSeries.lean`): tail bound via `cot_pi_eq_exp_ratio`, analyticity off `ℤ[i]` by
  `differentiableOn_tsum_of_summable_norm` on strips, meromorphy, residue `1` at `0` (`dslope`),
  `1`-periodicity, oddness, `conj`. **State.** 23 `sorry`. **Next.** K2, K3.
* **K2, K3 proved** (`CotSeries.lean`): quasi-period by telescoping partial sums; `R` periodic, odd,
  even in `y`; Fourier expansion `hasSum_R` (`HasSum.prod_fiberwise`, `HasSum.nat_add_neg`).
  **State.** 17 `sorry`. **Next.** K4, K9.
* **K4, K9 proved**: `CotSeries.lean` is sorry-free (simple poles via `dslope`; distribution relation via
  `sum_sin_roots`, `divModEquiv : Fin p × ℤ ≃ ℤ`). **State.** 15 `sorry`. **Next.** K5–K8 (`DivisionValueSum`).
* **K5, K8 proved** (`DivisionValueSum.lean`): `℘'(z₁)² = −8i`; the sign by contradiction (with the wrong
  sign `h(s) = −i℘((1−i)ϖs)` exceeds `1` after `1/4`, IVT gives a second preimage of `i`, then
  `derivWeierstrassP_eq_zero_of_eq`). `conj A = −A` via `(a,b) ↦ (−b,−a)` (`neg_swap_mem_squares` added
  to `DivisionValues.lean`). **State.** 13 `sorry`. **Next.** K6, K7.
* **K6, K7, `sum_R_ne_zero` proved**: `DivisionValueSum.lean` is sorry-free (`G := 1/(℘−i) − c₁H` by L1, poles
  at `±z₁` by K4 + K5; constants from `ϖ/2` and `z₁ + ϖ/2`). **State.** 9 `sorry` (`TwistValue`, K15).
  **Next.** K10–K14 (`TwistValue.lean`).
* **K10, K11 proved**: `eq_continuation` (added to `TwistContinuation.lean`: an entire `L` equal to the
  Dirichlet series on `Re s > 3/2` is `2p(2π)^s Λ(s)/Γ(s)`), so `L(1) = 4πp ∫ θ_p`; the `K_{1/2}` integral by
  `u = √A x − √B/x`, the symmetry `x ↦ √(B/A)/x` and `t = x²`. **State.** 7 `sorry`. **Next.** K12.
* **K12 proved** (`TwistValue.lean`): the mixed integral as a double series (`oddKernel_functional_equation`,
  `hasSum_nat_sinKernel`, `hasSum_int_evenKernel`, K11, `hasSum_integral_of_summable_integral_norm`).
  **State.** 6 `sorry`. **Next.** K13, K14.
* **K13 proved** (`TwistValue.lean`): `L(1) = (1/4p) Σ wᵢⱼ (R(αᵢ, βⱼ/2) + R(αᵢ, (βⱼ+1)/2))` (K10, K12 with
  `X = 16p²`, `Y = 4p²`, even/odd split of `m` against K3). **State.** 5 `sorry`. **Next.** K14.
* **K14 proved**: `TwistValue.lean` is sorry-free (weight `w(4x−p, 4y+p) = εψ` via `legendreSym.at_two`;
  `Σψ = 0` by multiplication by a non-square norm; `#squares = (p²−1)/2`). **State.** 1 `sorry`: K15
  `A_eq_assembly`. **Next.** K15.
* **K15 proved: identity (K) holds** (`A_eq_assembly`, `A_eq`). No `sorry` left in the project; `lake build`
  has no warning; `check_axioms.sh` reports `infinite_setOf_weakBSDRankZero` and `centralValue_ne_zero` as
  standard-axioms-only. **Next.** Move them to `Verify.lean`, clean up docstrings, README.

## 2026-12-10 (orchestration, finish)

* **Main theorem finished.** `infinite_setOf_weakBSDRankZero`, `centralValue_ne_zero` and `A_eq` moved to
  `Verify.lean` (standard axioms only); `InProgress.lean` is empty. `lake build`: no warning.
  Stale docstrings fixed (`InfiniteFamily`, `LSeriesBridge`, `exists_int_of_mul_sq` now unused but kept
  because `Verify.lean` lists it); README and roadmap updated. `check_axioms.sh` no longer fails on an empty `InProgress.lean`.
