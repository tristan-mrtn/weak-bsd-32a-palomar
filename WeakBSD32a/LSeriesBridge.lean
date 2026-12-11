/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
module

public import WeakBSD32a.TwistCentralValue
public import WeakBSD32a.Gauss

@[expose] public section

/-!
# Mathlib's `L`-function of `E_p` is the twisted Hecke series

`LSeries_curve_eq`: for `E_p : y² = x³ - p²x`, Mathlib's `WeierstrassCurve.LSeries` is the
Dirichlet series `∑ (p/n) aₙ n⁻ˢ` of `WeakBSD32a.TwistCentralValue.twistCoeff`. The paper proof
is `docs/lseries-bridge.md`.

Both sides are Dirichlet series, so it is enough that the coefficients agree
(`LFunction_curve_apply`). Both coefficient functions are multiplicative, so it is enough to
compare them on prime powers `ℓᵏ`:

* `ℓ ∤ 2p` (good reduction): `LFunction (ℓᵏ) = heckeSeq aₗ ℓ k`, with `aₗ` the trace of
  Frobenius of `E_p` mod `ℓ`; by the twist `aₗ(E_p) = (p/ℓ) aₗ(E)` (`trace_twist`), Gauss
  `aₗ(E) = coeff ℓ` (`trace_eq_coeff`), and Hecke `coeff (ℓᵏ) = heckeSeq (coeff ℓ) ℓ k`;
* `ℓ = 2` or `ℓ = p` (additive reduction): both sides vanish for `k ≠ 0`.

## Local factors (all proved)

* `LFunction_curve_prime_pow_good`: the local factor at `ℓ ∤ 2p` (the minimal model has good
  reduction, and the reduction is `y² = x³ - p²x` over `𝔽_ℓ`).

Also proved: `LFunction_isMultiplicative` and `LFunction_curve_prime_pow_bad` (the latter needs
`p ≠ 2`: the valuations of `Δ = 64 p⁶` and `c₄ = 48 p²` at `2` and `p` exclude good and
multiplicative reduction).

Gauss (`trace_eq_coeff`) and Hecke (`coeff_mul`, `coeff_prime_pow`, `coeff_two_pow`) are proved
in `WeakBSD32a/Gauss.lean` and `WeakBSD32a/Hecke.lean` (`docs/hecke-gauss.md`).
-/

open WeakBSD32a.TwistCentralValue ArithmeticFunction

namespace WeakBSD32a.InfiniteFamily

/-- `E_p : y² = x³ - p²x`. -/
def curve (p : ℕ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -(p : ℚ) ^ 2, a₆ := 0 }

/-! ### The local power series `1/(1 - aT + qT²)` -/

/-- `1, a, a² - q, …`: the coefficients of `1/(1 - aT + qT²)`. -/
def heckeSeq (a q : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => a
  | k + 2 => a * heckeSeq a q (k + 1) - q * heckeSeq a q k

/-- Twisting `a` by a sign `u` twists the `k`-th coefficient by `uᵏ`. -/
theorem heckeSeq_mul {u : ℤ} (hu : u ^ 2 = 1) (a q : ℤ) (k : ℕ) :
    heckeSeq (u * a) q k = u ^ k * heckeSeq a q k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [heckeSeq]
    | 1 => simp [heckeSeq]
    | k + 2 =>
      simp only [heckeSeq]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      linear_combination (q * u ^ k * heckeSeq a q k) * hu

open Polynomial in
/-- The `k`-th coefficient of `1/(1 - aT + qT²)` is `heckeSeq a q k`. -/
theorem coeff_invOfUnit_quadratic (a q : ℤ) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.invOfUnit (((1 - C a * X + C q * X ^ 2 : ℤ[X])) : PowerSeries ℤ) 1) =
      heckeSeq a q k := by
  set f := PowerSeries.invOfUnit (((1 - C a * X + C q * X ^ 2 : ℤ[X])) : PowerSeries ℤ) 1 with hf
  have hmul : (((1 - C a * X + C q * X ^ 2 : ℤ[X])) : PowerSeries ℤ) * f = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  have heq : f = 1 + PowerSeries.C a * PowerSeries.X * f - PowerSeries.C q * PowerSeries.X ^ 2 * f := by
    have : (((1 - C a * X + C q * X ^ 2 : ℤ[X])) : PowerSeries ℤ) =
        1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 := by
      simp only [Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
        Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X]
    rw [this] at hmul
    linear_combination hmul
  have h1 : ∀ n, PowerSeries.coeff (n + 1) (PowerSeries.C a * PowerSeries.X * f) =
      a * PowerSeries.coeff n f := fun n => by
    rw [mul_comm (PowerSeries.C a), mul_assoc, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_mul]
  have h2 : ∀ n, PowerSeries.coeff (n + 2) (PowerSeries.C q * PowerSeries.X ^ 2 * f) =
      q * PowerSeries.coeff n f := fun n => by
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp
  have h2' : ∀ n, n < 2 → PowerSeries.coeff n (PowerSeries.C q * PowerSeries.X ^ 2 * f) = 0 :=
    fun n hn => by
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      simp [not_le.2 hn]
  have hf0 : PowerSeries.coeff 0 f = 1 := by
    simpa using congrArg (PowerSeries.coeff 0) heq
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simpa [heckeSeq] using hf0
    | 1 =>
      have := congrArg (PowerSeries.coeff 1) heq
      rw [map_sub, map_add, h1 0, h2' 1 (by norm_num), hf0] at this
      simpa [heckeSeq, PowerSeries.coeff_one] using this
    | k + 2 =>
      have := congrArg (PowerSeries.coeff (k + 2)) heq
      rw [map_sub, map_add, h1 (k + 1), h2 k] at this
      simp only [heckeSeq]
      rw [← ih (k + 1) (by omega), ← ih k (by omega)]
      simpa [PowerSeries.coeff_one] using this

/-! ### Point counts -/

/-- The trace of Frobenius of `y² = x³ - c x` over `𝔽_ℓ`: `ℓ` minus the number of affine
points (the projective count is that plus `1`, so this is `ℓ + 1 - #E(𝔽_ℓ)`). -/
def trace (ℓ : ℕ) [NeZero ℓ] (c : ZMod ℓ) : ℤ :=
  ℓ - (Finset.univ.filter fun q : ZMod ℓ × ZMod ℓ => q.2 ^ 2 = q.1 ^ 3 - c * q.1).card

/-- The number of `y` with `y² = a` is `1 + χ(a)`. -/
theorem card_sq_eq {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) (a : ZMod ℓ) :
    ((Finset.univ.filter fun y : ZMod ℓ => y ^ 2 = a).card : ℤ) = 1 + quadraticChar (ZMod ℓ) a := by
  have := quadraticChar_card_sqrts (F := ZMod ℓ) (by rwa [ZMod.ringChar_zmod_n]) a
  simp only [Set.toFinset_ofPred] at this
  rw [this]
  ring

theorem trace_eq_neg_sum {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) (c : ZMod ℓ) :
    trace ℓ c = -∑ x : ZMod ℓ, quadraticChar (ZMod ℓ) (x ^ 3 - c * x) := by
  have hcard : ((Finset.univ.filter fun q : ZMod ℓ × ZMod ℓ => q.2 ^ 2 = q.1 ^ 3 - c * q.1).card
      : ℤ) = ∑ x : ZMod ℓ, (1 + quadraticChar (ZMod ℓ) (x ^ 3 - c * x)) := by
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← card_sq_eq h2, Finset.card_filter]
    push_cast
    rfl
  rw [trace, hcard, Finset.sum_add_distrib]
  simp [ZMod.card]

/-- §4 Quadratic twist: `a_ℓ(y² = x³ - c²x) = χ(c) a_ℓ(y² = x³ - x)`, by `x ↦ c x`. -/
theorem trace_twist {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) {c : ZMod ℓ} (hc : c ≠ 0) :
    trace ℓ (c ^ 2) = quadraticChar (ZMod ℓ) c * trace ℓ 1 := by
  rw [trace_eq_neg_sum h2, trace_eq_neg_sum h2, mul_neg, Finset.mul_sum, neg_inj,
    ← Equiv.sum_comp (Equiv.mulLeft₀ c hc)]
  change ∑ x, quadraticChar (ZMod ℓ) ((c * x) ^ 3 - c ^ 2 * (c * x)) = _
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show (c * x) ^ 3 - c ^ 2 * (c * x) = c ^ 2 * c * (x ^ 3 - 1 * x) by ring, map_mul, map_mul,
    quadraticChar_sq_one' hc, one_mul]

/-! ### §3: local factors -/

section Local

open WeierstrassCurve IsDedekindDomain NumberField

/-- The residue field of the completion of `ℤ` at `v` has `ℓ` elements. -/
theorem card_residue (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v).1 := by
  open Rat.HeightOneSpectrum in
  have : Fact (primesEquiv v).1.Prime := ⟨(primesEquiv v).2⟩
  have e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+*
      IsLocalRing.ResidueField ℤ_[(primesEquiv v).1] :=
    IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  rw [Nat.card_congr e.toEquiv, Nat.card_congr (PadicInt.residueField).toEquiv]
  simp

theorem localPolynomial_coeff_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : (W.localPolynomial R).coeff 0 = 1 := by
  unfold localPolynomial
  split_ifs <;> simp

theorem localEulerFactor_isMultiplicative {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (hq : IsPrimePow (Nat.card (IsLocalRing.ResidueField R))) :
    (W.localEulerFactor R).IsMultiplicative := by
  apply isMultiplicative_ofPowerSeries_of_isPrimePow _ hq
  unfold localPowerSeries
  rw [PowerSeries.constantCoeff_invOfUnit]
  simp

/-- The Euler product of `ofPowerSeries (q i) (g i)`, with the `q i` distinct primes, at a power of
`q v` is the factor at `v`. -/
theorem eulerProduct_apply_pow {ι : Type*} [DecidableEq ι] (q : ι → ℕ) (hq : ∀ i, (q i).Prime)
    (hinj : Function.Injective q) (g : ι → PowerSeries ℤ) (hg : ∀ i, (g i).constantCoeff = 1)
    (v : ι) (k : ℕ) :
    eulerProduct (fun i => ofPowerSeries (q i) (g i)) (q v ^ k) =
      ofPowerSeries (q v) (g v) (q v ^ k) := by
  have hN : Northcott q :=
    (northcott_iff_tendsto q).2 (by rw [← Nat.cofinite_eq_atTop]; exact hinj.tendsto_cofinite)
  have key := tendsTo_eulerProduct_ofPowerSeries q g hg (q v ^ k)
  obtain ⟨s, hs, hvs⟩ := (key.and (Filter.eventually_ge_atTop ({v} : Finset ι))).exists
  have hv : v ∈ s := by simpa using hvs
  rw [← hs, ← Finset.mul_prod_erase s _ hv]
  set G := ∏ i ∈ s.erase v, ofPowerSeries (q i) (g i) with hG
  have hmult : ∀ i, (ofPowerSeries (q i) (g i)).IsMultiplicative := fun i =>
    isMultiplicative_ofPowerSeries_of_isPrimePow _ (hq i).isPrimePow _ (hg i)
  have hG1 : G 1 = 1 := (isMultiplicative_finsetProd _ _ fun i _ => hmult i).map_one
  -- `G` vanishes on multiples of `ℓ = q v`
  have hGdvd : ∀ n, q v ∣ n → G n = 0 := by
    have : ∀ t : Finset ι, v ∉ t → ∀ n, q v ∣ n →
        (∏ i ∈ t, ofPowerSeries (q i) (g i)) n = 0 := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro _ n hn
        simp only [Finset.prod_empty]
        have : n ≠ 1 := by rintro rfl; exact (hq v).one_lt.ne' (Nat.dvd_one.1 hn)
        simp [this]
      | insert w t hw ih =>
        intro hvt n hn
        rw [Finset.prod_insert hw, ArithmeticFunction.mul_apply]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxn := (Nat.mem_divisorsAntidiagonal.1 hx).1
        have hvd : q v ∣ x.1 * x.2 := hxn ▸ hn
        rcases (hq v).dvd_mul.1 hvd with h | h
        · have hwv : w ≠ v := fun e => hvt (e ▸ Finset.mem_insert_self _ _)
          rw [ofPowerSeries_apply (hq w).one_lt, Function.extend_apply', Pi.zero_apply, zero_mul]
          rintro ⟨j, hj⟩
          rw [← hj] at h
          exact hwv (hinj ((Nat.prime_dvd_prime_iff_eq (hq v) (hq w)).1
            ((hq v).dvd_of_dvd_pow h)).symm)
        · rw [ih (fun h => hvt (Finset.mem_insert_of_mem h)) _ h, mul_zero]
    exact fun n hn => this _ (by simp) n hn
  rw [ArithmeticFunction.mul_apply]
  rw [Finset.sum_eq_single (q v ^ k, 1)]
  · simp [hG1]
  · rintro ⟨a, b⟩ hab hne
    have hab' := (Nat.mem_divisorsAntidiagonal.1 hab).1
    have hb : b ≠ 1 := fun h => hne (by
      subst h; simp at hab'; simp [hab'])
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow (hq v)).1 (Dvd.intro_left a hab')
    have hj : j ≠ 0 := fun h => hb (by simp [h])
    rw [hGdvd _ (dvd_pow_self _ hj), mul_zero]
  · intro h
    exact absurd (Nat.mem_divisorsAntidiagonal.2 ⟨by simp, (pow_pos (hq v).pos k).ne'⟩) h

open Rat.HeightOneSpectrum in
/-- The coefficient of `W.LFunction` at `ℓᵏ`, `ℓ` the prime of `v`, is that of the local factor. -/
theorem LFunction_apply_prime_pow_v (W : WeierstrassCurve ℚ) (v : HeightOneSpectrum (𝓞 ℚ))
    (k : ℕ) :
    W.LFunction ((primesEquiv v).1 ^ k) =
      ((W.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ))
        ((primesEquiv v).1 ^ k) := by
  classical
  have hq : ∀ w : HeightOneSpectrum (𝓞 ℚ),
      Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) = (primesEquiv w).1 :=
    card_residue
  unfold WeierstrassCurve.LFunction WeierstrassCurve.localEulerFactor
  simp only [hq]
  exact eulerProduct_apply_pow (fun w => (primesEquiv w).1) (fun w => (primesEquiv w).2)
    (fun a b h => primesEquiv.injective (Subtype.ext h)) _
    (fun w => by
      simp only [WeierstrassCurve.localPowerSeries]
      rw [PowerSeries.constantCoeff_invOfUnit]
      simp) v k

open Rat.HeightOneSpectrum in
/-- The coefficient of `W.LFunction` at `ℓᵏ` is that of the local factor at `ℓ`. -/
theorem LFunction_apply_prime_pow (W : WeierstrassCurve ℚ) {ℓ : ℕ} (hℓ : ℓ.Prime) (k : ℕ) :
    W.LFunction (ℓ ^ k) =
      ((W.baseChange ((primesEquiv.symm ⟨ℓ, hℓ⟩ : HeightOneSpectrum (𝓞 ℚ)).adicCompletion ℚ)).localEulerFactor
        ((primesEquiv.symm ⟨ℓ, hℓ⟩ : HeightOneSpectrum (𝓞 ℚ)).adicCompletionIntegers ℚ)) (ℓ ^ k) := by
  classical
  set v : HeightOneSpectrum (𝓞 ℚ) := primesEquiv.symm ⟨ℓ, hℓ⟩ with hv
  have hvℓ : (primesEquiv v).1 = ℓ := congrArg Subtype.val (primesEquiv.apply_symm_apply (⟨ℓ, hℓ⟩ : Nat.Primes))
  have hq : ∀ w : HeightOneSpectrum (𝓞 ℚ),
      Nat.card (IsLocalRing.ResidueField (w.adicCompletionIntegers ℚ)) = (primesEquiv w).1 :=
    card_residue
  unfold WeierstrassCurve.LFunction WeierstrassCurve.localEulerFactor
  simp only [hq]
  rw [← hvℓ]
  exact eulerProduct_apply_pow (fun w => (primesEquiv w).1) (fun w => (primesEquiv w).2)
    (fun a b h => primesEquiv.injective (Subtype.ext h)) _
    (fun w => by
      simp only [WeierstrassCurve.localPowerSeries]
      rw [PowerSeries.constantCoeff_invOfUnit]
      simp) v k

theorem LFunction_isMultiplicative (W : WeierstrassCurve ℚ) : W.LFunction.IsMultiplicative := by
  refine isMultiplicative_eulerProduct _ fun v => localEulerFactor_isMultiplicative _ ?_
  rw [card_residue]
  exact (Nat.prime_iff.mp (Rat.HeightOneSpectrum.primesEquiv v).2).isPrimePow

end Local


section PointCount

open WeierstrassCurve

theorem equation_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)
    (x y : F) :
    (C • W).toAffine.Equation x y ↔
      W.toAffine.Equation (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rw [Affine.equation_iff, Affine.equation_iff]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, Units.val_inv_eq_inv_val]
  rw [← sub_eq_zero (a := _ + _ * _ * _ + _ * y), ← sub_eq_zero (b := _ + _ * _ ^ 2 + _ * _ + _)]
  have key2 : ((↑C.u ^ 3 * y + ↑C.u ^ 2 * C.s * x + C.t) ^ 2 +
            W.a₁ * (↑C.u ^ 2 * x + C.r) * (↑C.u ^ 3 * y + ↑C.u ^ 2 * C.s * x + C.t) +
          W.a₃ * (↑C.u ^ 3 * y + ↑C.u ^ 2 * C.s * x + C.t) -
        ((↑C.u ^ 2 * x + C.r) ^ 3 + W.a₂ * (↑C.u ^ 2 * x + C.r) ^ 2 + W.a₄ * (↑C.u ^ 2 * x + C.r) +
          W.a₆)) = (C.u : F) ^ 6 * (y ^ 2 + (↑C.u)⁻¹ * (W.a₁ + 2 * C.s) * x * y + (↑C.u)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) * y -
        (x ^ 3 + (↑C.u)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * x ^ 2 +
            (↑C.u)⁻¹ ^ 4 *
                (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t) *
              x +
          (↑C.u)⁻¹ ^ 6 * (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁))) := by
    field_simp
    ring
  rw [show W.toAffine.a₁ = W.a₁ from rfl, show W.toAffine.a₂ = W.a₂ from rfl,
    show W.toAffine.a₃ = W.a₃ from rfl, show W.toAffine.a₄ = W.a₄ from rfl,
    show W.toAffine.a₆ = W.a₆ from rfl, key2]
  simp [hu]

/-- Points of an elliptic curve over a field: `O` and the solutions of the equation. -/
noncomputable def pointEquivOption {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic] :
    W.toAffine.Point ≃ Option {xy : F × F // W.toAffine.Equation xy.1 xy.2} :=
  (Equiv.subtypeUnivEquiv (fun _ => trivial)).symm.trans
    ((Affine.pointEquivSubtype (W' := W.toAffine) (p := fun _ => True) trivial).trans
      (Equiv.optionCongr (Equiv.subtypeEquivRight (fun xy => by simp))))

theorem card_point_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]
    (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  let e : {xy : F × F // (C • W).toAffine.Equation xy.1 xy.2} ≃
      {xy : F × F // W.toAffine.Equation xy.1 xy.2} :=
    { toFun := fun xy => ⟨(C.u ^ 2 * xy.1.1 + C.r,
          C.u ^ 3 * xy.1.2 + C.u ^ 2 * C.s * xy.1.1 + C.t), (equation_variableChange W C _ _).1 xy.2⟩
      invFun := fun XY => ⟨((C.u : F)⁻¹ ^ 2 * (XY.1.1 - C.r),
          (C.u : F)⁻¹ ^ 3 * (XY.1.2 - C.u ^ 2 * C.s * ((C.u : F)⁻¹ ^ 2 * (XY.1.1 - C.r)) - C.t)), by
            rw [equation_variableChange]
            convert XY.2 using 2 <;> field_simp <;> ring⟩
      left_inv := fun xy => by
        apply Subtype.ext
        ext
        · simp
        · simp; field_simp; ring
      right_inv := fun XY => by
        apply Subtype.ext
        ext
        · simp
        · simp; field_simp; ring }
  exact Nat.card_congr ((pointEquivOption (C • W)).trans
    ((Equiv.optionCongr e).trans (pointEquivOption W).symm))


theorem card_point_curve {F : Type*} [Field F] [Finite F] (c : F)
    [(⟨0, 0, 0, -c, 0⟩ : WeierstrassCurve F).IsElliptic] :
    Nat.card (⟨0, 0, 0, -c, 0⟩ : WeierstrassCurve F).toAffine.Point =
      Nat.card {xy : F × F // xy.2 ^ 2 = xy.1 ^ 3 - c * xy.1} + 1 := by
  have e : {xy : F × F // (⟨0, 0, 0, -c, 0⟩ : WeierstrassCurve F).toAffine.Equation xy.1 xy.2} ≃
      {xy : F × F // xy.2 ^ 2 = xy.1 ^ 3 - c * xy.1} :=
    Equiv.subtypeEquivRight fun xy => by
      rw [Affine.equation_iff]
      constructor <;> intro h <;> simp at h ⊢ <;> linear_combination h
  rw [Nat.card_congr (pointEquivOption _), Nat.card_congr (Equiv.optionCongr e)]
  classical
  have := Fintype.ofFinite {xy : F × F // xy.2 ^ 2 = xy.1 ^ 3 - c * xy.1}
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]

theorem card_solutions_congr {F F' : Type*} [Field F] [Field F'] (e : F ≃+* F') (c : F) :
    Nat.card {xy : F × F // xy.2 ^ 2 = xy.1 ^ 3 - c * xy.1} =
      Nat.card {xy : F' × F' // xy.2 ^ 2 = xy.1 ^ 3 - e c * xy.1} :=
  Nat.card_congr (Equiv.subtypeEquiv (e.prodCongr e).toEquiv (fun xy => by
    rw [← e.apply_eq_iff_eq]
    simp))

end PointCount

section MinimalModel

open IsDedekindDomain WithZero Multiplicative WeierstrassCurve

section
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- An element of `K` of valuation `≤ 1` comes from `R`. -/
theorem exists_of_valuation_le_one (x : K)
    (h : (IsDiscreteValuationRing.maximalIdeal R).valuation K x ≤ 1) :
    ∃ r : R, algebraMap R K r = x := by
  have := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := R) K x (fun w => by
    have hw : w = IsDiscreteValuationRing.maximalIdeal R := by
      ext1
      exact IsLocalRing.eq_maximalIdeal (w.isPrime.isMaximal w.ne_bot)
    rwa [hw])
  simpa using this
end

section
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The minimal model of a curve with an integral model with unit discriminant has valuation-one
discriminant. -/
theorem valuation_minimal_Δ (W₀ : WeierstrassCurve R) (hΔ : IsUnit W₀.Δ) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation K ((W₀.baseChange K).minimal R).Δ = 1 := by
  classical
  set v := (IsDiscreteValuationRing.maximalIdeal R).valuation K with hv
  set W := W₀.baseChange K with hW
  have : IsIntegral R W := ⟨⟨W₀, rfl⟩⟩
  have hWΔ : algebraMap R K W₀.Δ = W.Δ := by simp [hW, baseChange, map_Δ]
  have hvΔ : v W.Δ = 1 := by
    rw [← hWΔ, hv, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff]
    exact IsLocalRing.notMem_maximalIdeal.2 hΔ
  set M := W.minimal R with hM
  obtain ⟨C, hC⟩ : ∃ C : VariableChange K, M = C • W := ⟨_, rfl⟩
  have hMin : IsMinimal R M := inferInstance
  have hj : IsIntegral R (C⁻¹ • M) := by rw [hC, inv_smul_smul]; infer_instance
  have hle : v M.Δ ≤ 1 := by
    obtain ⟨r, hr⟩ := Δ_integral_of_isIntegral R M
    rw [← hr, hv, HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_le_one _ _
  have hjΔ : valuation_Δ_aux R (C⁻¹ • M) = ⟨1, le_rfl⟩ := by
    have : C⁻¹ • M = W := by rw [hC, inv_smul_smul]
    rw [Subtype.ext_iff, this, valuation_Δ_aux_eq_of_isIntegral, ← hv, hvΔ]
  have h1 : valuation_Δ_aux R ((1 : VariableChange K) • M) ≤ valuation_Δ_aux R (C⁻¹ • M) := by
    rw [hjΔ]
    exact (valuation_Δ_aux R _).2
  have h2 := hMin.val_Δ_maximal.2 hj h1
  simp only at h2
  rw [hjΔ, one_smul] at h2
  have h3 : (1 : WithZero (Multiplicative ℤ)) ≤ (valuation_Δ_aux R M : WithZero (Multiplicative ℤ)) :=
    Subtype.coe_le_coe.2 h2
  rw [valuation_Δ_aux_eq_of_isIntegral, ← hv] at h3
  exact le_antisymm hle h3

theorem card_reduction_minimal (W₀ : WeierstrassCurve R) (hΔ : IsUnit W₀.Δ) :
    Nat.card (((W₀.baseChange K).minimal R).reduction R).toAffine.Point =
      Nat.card (W₀.map (IsLocalRing.residue R)).toAffine.Point := by
  classical
  set v := (IsDiscreteValuationRing.maximalIdeal R).valuation K with hv
  set W := W₀.baseChange K with hW
  have : IsIntegral R W := ⟨⟨W₀, rfl⟩⟩
  have hWΔ : algebraMap R K W₀.Δ = W.Δ := by simp [hW, baseChange, map_Δ]
  have hvΔ : v W.Δ = 1 := by
    rw [← hWΔ, hv, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff]
    exact IsLocalRing.notMem_maximalIdeal.2 hΔ
  have hMΔ : v (W.minimal R).Δ = 1 := valuation_minimal_Δ W₀ hΔ
  set M := W.minimal R with hM
  obtain ⟨C, hC⟩ : ∃ C : VariableChange K, M = C • W := ⟨_, rfl⟩
  -- `C.u` has valuation one
  have hu1 : v (C.u⁻¹ : Kˣ) = 1 := by
    have h12 : v M.Δ = v (C.u⁻¹ : Kˣ) ^ 12 := by
      rw [hC, variableChange_Δ, map_mul, map_pow, hvΔ, mul_one]
    rw [hMΔ] at h12
    obtain ⟨m, hm⟩ : ∃ m : ℤ, v ((C.u⁻¹ : Kˣ) : K) = exp m := ⟨_, (exp_log (by simp)).symm⟩
    rw [hm, ← exp_nsmul, ← exp_zero, exp_inj] at h12
    rw [hm, ← exp_zero, exp_inj]
    simp at h12; omega
  have hu1' : v (C.u : K) = 1 := by
    have : (C.u : K) = ((C.u⁻¹ : Kˣ) : K)⁻¹ := by simp
    rw [this, map_inv₀, hu1, inv_one]
  obtain ⟨a, ha⟩ := exists_of_valuation_le_one (R := R) (K := K) (C.u : K) hu1'.le
  obtain ⟨b, hb⟩ := exists_of_valuation_le_one (R := R) (K := K) ((C.u⁻¹ : Kˣ) : K) hu1.le
  have hab : a * b = 1 := by
    apply (IsFractionRing.injective R K)
    simp [ha, hb]
  let u : Rˣ := ⟨a, b, hab, by rw [mul_comm]; exact hab⟩
  have hu : algebraMap R K u = C.u := ha
  have : IsIntegral R M := inferInstance
  obtain ⟨CR, hCR⟩ := variableChange_integral_of_u_integral hC.symm hu
  have hint : integralModel R M = CR • W₀ := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    show (integralModel R M).map (algebraMap R K) = (CR • W₀).map (algebraMap R K)
    have h1 : (integralModel R M).map (algebraMap R K) = M := baseChange_integralModel_eq R M
    rw [h1, ← map_variableChange]
    change _ = (CR.baseChange K) • (W₀.baseChange K)
    rw [hCR, hC]
  have hred : M.reduction R = (CR.map (IsLocalRing.residue R)) • (W₀.map (IsLocalRing.residue R)) := by
    rw [reduction, hint, ← map_variableChange]
  have : (W₀.map (IsLocalRing.residue R)).IsElliptic := by
    rw [isElliptic_iff, map_Δ]; exact hΔ.map _
  rw [hred]
  exact card_point_variableChange (W₀.map (IsLocalRing.residue R)) (CR.map (IsLocalRing.residue R))
end

end MinimalModel

section MinimalModel2

open WeierstrassCurve Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- A curve with an integral model of unit discriminant has good reduction: its local polynomial is
`1 - aT + qT²`, with `q` the size of the residue field and `a = q + 1 - #W₀(κ)`. -/
theorem localPolynomial_of_isUnit_Δ (W₀ : WeierstrassCurve R) (hΔ : IsUnit W₀.Δ) :
    (W₀.baseChange K).localPolynomial R =
      1 - C ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
          Nat.card (W₀.map (IsLocalRing.residue R)).toAffine.Point) * X +
        C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * X ^ 2 := by
  classical
  have hgood : (((W₀.baseChange K).minimal R)).HasGoodReduction R :=
    { goodReduction := valuation_minimal_Δ W₀ hΔ }
  unfold localPolynomial
  simp only [hgood, ↓reduceIte, card_reduction_minimal W₀ hΔ]

end MinimalModel2

section Bad

open WeierstrassCurve IsDedekindDomain NumberField WithZero Multiplicative Rat.HeightOneSpectrum

section Val

variable (v : HeightOneSpectrum (𝓞 ℚ))

/-- `ℓ` is a uniformizer of the integers of the completion. -/
theorem irreducible_natCast_adic :
    Irreducible (((primesEquiv v).1 : ℕ) : v.adicCompletionIntegers ℚ) := by
  have : Fact (primesEquiv v).1.Prime := ⟨(primesEquiv v).2⟩
  let e := (adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  have h : Irreducible (e (((primesEquiv v).1 : ℕ) : v.adicCompletionIntegers ℚ)) := by
    rw [map_natCast]; exact PadicInt.irreducible_p
  exact (MulEquiv.irreducible_iff e.toMulEquiv).1 h

theorem natCast_notMem_of_not_dvd {m : ℕ} (hm : ¬ (primesEquiv v).1 ∣ m) :
    ((m : ℕ) : v.adicCompletionIntegers ℚ) ∉ IsLocalRing.maximalIdeal _ := by
  have : Fact (primesEquiv v).1.Prime := ⟨(primesEquiv v).2⟩
  let e := (adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
  have h1 : IsUnit (e ((m : ℕ) : v.adicCompletionIntegers ℚ)) := by
    rw [map_natCast, PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hm
  exact (MulEquiv.isUnit_map e.toMulEquiv).1 h1

open IsDiscreteValuationRing in
/-- The valuation of `ℓᵃ m`, `ℓ ∤ m`, is `exp (-a)`. -/
theorem valuation_natCast {a m : ℕ} (hm : ¬ (primesEquiv v).1 ∣ m) :
    (maximalIdeal (v.adicCompletionIntegers ℚ)).valuation (v.adicCompletion ℚ)
        (((((primesEquiv v).1 : ℕ) ^ a * m : ℕ)) : v.adicCompletion ℚ) = exp (-(a : ℤ)) := by
  have hirr := irreducible_natCast_adic v
  have hℓ0 : (((primesEquiv v).1 : ℕ) : v.adicCompletionIntegers ℚ) ≠ 0 := hirr.ne_zero
  have hval : (maximalIdeal (v.adicCompletionIntegers ℚ)).intValuation
      (((primesEquiv v).1 : ℕ) : v.adicCompletionIntegers ℚ) = exp (-1 : ℤ) :=
    HeightOneSpectrum.intValuation_singleton _ hℓ0 (hirr.maximalIdeal_eq)
  have hm1 : (maximalIdeal (v.adicCompletionIntegers ℚ)).intValuation
      ((m : ℕ) : v.adicCompletionIntegers ℚ) = 1 :=
    HeightOneSpectrum.intValuation_eq_one_iff.2 (natCast_notMem_of_not_dvd v hm)
  rw [← map_natCast (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)),
    HeightOneSpectrum.valuation_of_algebraMap]
  push_cast
  rw [map_mul, map_pow, hval, hm1, mul_one, ← exp_nsmul]
  simp

end Val

theorem no_good_no_mult {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) {a : ℕ}
    (ha : 0 < a)
    (hΔ : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ = exp (-6 : ℤ))
    (hc : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.c₄ = exp (-(a : ℤ)))
    (C : WeierstrassCurve.VariableChange K) :
    ¬ (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).Δ = 1 ∧
    ¬ ((IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).Δ < 1 ∧
       (IsDiscreteValuationRing.maximalIdeal R).valuation K (C • W).c₄ = 1) := by
  set v := (IsDiscreteValuationRing.maximalIdeal R).valuation K with hv
  have hu : v (C.u⁻¹ : Kˣ) ≠ 0 := by simp
  obtain ⟨m, hm⟩ : ∃ m : ℤ, v ((C.u⁻¹ : Kˣ) : K) = exp m := ⟨_, (exp_log hu).symm⟩
  have h12 : v (C • W).Δ = exp (12 * m - 6) := by
    rw [WeierstrassCurve.variableChange_Δ, map_mul, map_pow, hm, hΔ, ← exp_nsmul, ← exp_add]
    congr 1
  have h4 : v (C • W).c₄ = exp (4 * m - a) := by
    rw [WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hm, hc, ← exp_nsmul, ← exp_add]
    congr 1
  constructor
  · rw [h12, ← exp_zero, exp_inj]; omega
  · rintro ⟨h1, h2⟩
    rw [h12, ← exp_zero, exp_lt_exp] at h1
    rw [h4, ← exp_zero, exp_inj] at h2
    omega

/-- If the valuations of `Δ` and `c₄` are `exp (-6)` and `exp (-a)`, `a > 0`, no model has good or
multiplicative reduction, so the local polynomial is `1`. -/
theorem localPolynomial_eq_one {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) {a : ℕ}
    (ha : 0 < a)
    (hΔ : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ = exp (-6 : ℤ))
    (hc : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.c₄ = exp (-(a : ℤ))) :
    W.localPolynomial R = 1 := by
  have key := no_good_no_mult (R := R) W ha hΔ hc (W.exists_isMinimal R).choose
  have hmin : W.minimal R = (W.exists_isMinimal R).choose • W := rfl
  unfold localPolynomial
  split_ifs with h1 h2 h3
  · have := h1.goodReduction
    rw [hmin] at this
    exact absurd this key.1
  · have := h2.badReduction
    have h2' := h2.multiplicativeReduction
    rw [hmin] at this h2'
    exact absurd ⟨this, h2'⟩ key.2
  · have := h3.badReduction
    have h2' := h3.multiplicativeReduction
    rw [hmin] at this h2'
    exact absurd ⟨this, h2'⟩ key.2
  · rfl

/-- With local polynomial `1`, the local factor vanishes at `qᵏ`, `k ≠ 0`. -/
theorem localEulerFactor_apply_pow_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (h : W.localPolynomial R = 1)
    (hq : 1 < Nat.card (IsLocalRing.ResidueField R)) {k : ℕ} (hk : k ≠ 0) :
    W.localEulerFactor R (Nat.card (IsLocalRing.ResidueField R) ^ k) = 0 := by
  have h1 : PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 := by
    simpa using PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
  unfold localEulerFactor localPowerSeries
  rw [h, ofPowerSeries_apply_pow hq]
  simpa [PowerSeries.coeff_one, hk] using congrArg (PowerSeries.coeff k) h1

end Bad

section GoodCurve

open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum

variable (v : HeightOneSpectrum (𝓞 ℚ)) (p : ℕ)

/-- `E_p` over the integers of the completion at `v`. -/
noncomputable def curveR : WeierstrassCurve (v.adicCompletionIntegers ℚ) :=
  ⟨0, 0, 0, -(p : v.adicCompletionIntegers ℚ) ^ 2, 0⟩

theorem curve_baseChange :
    (curve p).baseChange (v.adicCompletion ℚ) = (curveR v p).baseChange (v.adicCompletion ℚ) := by
  ext <;> simp [curve, curveR, baseChange]

theorem curveR_Δ : (curveR v p).Δ = ((64 * p ^ 6 : ℕ) : v.adicCompletionIntegers ℚ) := by
  simp only [curveR, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  push_cast
  ring

theorem isUnit_curveR_Δ [Fact p.Prime] (h2 : (primesEquiv v).1 ≠ 2) (hp : (primesEquiv v).1 ≠ p) :
    IsUnit (curveR v p).Δ := by
  have hℓ : (primesEquiv v).1.Prime := (primesEquiv v).2
  have hpp : p.Prime := Fact.out
  rw [curveR_Δ, ← IsLocalRing.notMem_maximalIdeal]
  refine natCast_notMem_of_not_dvd v fun h => ?_
  rcases (Nat.Prime.dvd_mul hℓ).1 h with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1
      (hℓ.dvd_of_dvd_pow (show (primesEquiv v).1 ∣ 2 ^ 6 by norm_num; exact h)))
  · exact hp ((Nat.prime_dvd_prime_iff_eq hℓ hpp).1 (hℓ.dvd_of_dvd_pow h))


/-- The reduction of `E_p` at `ℓ ∤ 2p` has `1 + #{(x, y) ∈ 𝔽_ℓ² : y² = x³ - p²x}` points. -/
theorem card_points_curveR [Fact p.Prime] (h2 : (primesEquiv v).1 ≠ 2) (hp : (primesEquiv v).1 ≠ p) :
    haveI : Fact (primesEquiv v).1.Prime := ⟨(primesEquiv v).2⟩
    Nat.card ((curveR v p).map (IsLocalRing.residue (v.adicCompletionIntegers ℚ))).toAffine.Point =
      (Finset.univ.filter fun q : ZMod (primesEquiv v).1 × ZMod (primesEquiv v).1 =>
        q.2 ^ 2 = q.1 ^ 3 - (p : ZMod (primesEquiv v).1) ^ 2 * q.1).card + 1 := by
  have : Fact (primesEquiv v).1.Prime := ⟨(primesEquiv v).2⟩
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod (primesEquiv v).1 :=
    (IsLocalRing.ResidueField.mapEquiv
      (adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans PadicInt.residueField
  have : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) :=
    Finite.of_equiv _ e.symm.toEquiv
  have hmap : (curveR v p).map (IsLocalRing.residue (v.adicCompletionIntegers ℚ)) =
      (⟨0, 0, 0, -((p : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ 2), 0⟩ :
        WeierstrassCurve (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) := by
    ext <;> simp [curveR]
  have hell : (⟨0, 0, 0, -((p : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ 2), 0⟩ :
      WeierstrassCurve (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))).IsElliptic := by
    rw [← hmap, isElliptic_iff, map_Δ]
    exact (isUnit_curveR_Δ v p h2 hp).map _
  rw [hmap, card_point_curve, card_solutions_congr e, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  simp

end GoodCurve


theorem LFunction_curve_isMultiplicative (p : ℕ) : (curve p).LFunction.IsMultiplicative :=
  LFunction_isMultiplicative _

/-- Good reduction at `ℓ ∤ 2p`. -/
theorem LFunction_curve_prime_pow_good (p : ℕ) [Fact p.Prime] {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2)
    (hp : ℓ ≠ p) (k : ℕ) :
    (curve p).LFunction (ℓ ^ k) = heckeSeq (trace ℓ ((p : ZMod ℓ) ^ 2)) ℓ k := by
  obtain ⟨v, hvℓ⟩ : ∃ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      (Rat.HeightOneSpectrum.primesEquiv v).1 = ℓ :=
    ⟨Rat.HeightOneSpectrum.primesEquiv.symm ⟨ℓ, Fact.out⟩,
      congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply
        (⟨ℓ, Fact.out⟩ : Nat.Primes))⟩
  subst hvℓ
  rw [LFunction_apply_prime_pow_v]
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [curve_baseChange, localPolynomial_of_isUnit_Δ (curveR v p) (isUnit_curveR_Δ v p h2 hp),
    card_residue, card_points_curveR v p h2 hp,
    ofPowerSeries_apply_pow (Fact.out : (Rat.HeightOneSpectrum.primesEquiv v).1.Prime).one_lt]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [coeff_invOfUnit_quadratic]
  unfold trace
  refine congrArg (fun a => heckeSeq a _ k) ?_
  ring

theorem curve_Δ (p : ℕ) : (curve p).Δ = 64 * (p : ℚ) ^ 6 := by
  simp only [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem curve_c₄ (p : ℕ) : (curve p).c₄ = 48 * (p : ℚ) ^ 2 := by
  simp only [curve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

section BadCurve

open WeierstrassCurve IsDedekindDomain NumberField WithZero Multiplicative Rat.HeightOneSpectrum

/-- At `ℓ = 2` or `ℓ = p` (`p` odd), the local polynomial of `E_p` is `1`. -/
theorem localPolynomial_curve (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : (primesEquiv v).1 = 2 ∨ (primesEquiv v).1 = p) :
    ((curve p).baseChange (v.adicCompletion ℚ)).localPolynomial
      (v.adicCompletionIntegers ℚ) = 1 := by
  have hpp : p.Prime := Fact.out
  have hodd : Odd p := hpp.odd_of_ne_two hp2
  have hΔ : ((curve p).baseChange (v.adicCompletion ℚ)).Δ = ((64 * p ^ 6 : ℕ) : v.adicCompletion ℚ) := by
    rw [baseChange, map_Δ, curve_Δ]; simp [map_mul, map_pow, map_natCast, map_ofNat]
  have hc : ((curve p).baseChange (v.adicCompletion ℚ)).c₄ = ((48 * p ^ 2 : ℕ) : v.adicCompletion ℚ) := by
    rw [baseChange, map_c₄, curve_c₄]; simp [map_mul, map_pow, map_natCast, map_ofNat]
  rcases hv with hv | hv
  · -- `ℓ = 2`
    have h2 : ¬ (primesEquiv v).1 ∣ p ^ 6 := by
      rw [hv]; exact fun h => (Nat.not_even_iff_odd.2 (hodd.pow)) (even_iff_two_dvd.2 h)
    have h3 : ¬ (primesEquiv v).1 ∣ 3 * p ^ 2 := by
      rw [hv]; exact fun h => (Nat.not_even_iff_odd.2 (Odd.mul (by decide : Odd 3) hodd.pow))
        (even_iff_two_dvd.2 h)
    refine localPolynomial_eq_one _ (a := 4) (by norm_num) ?_ ?_
    · rw [hΔ, show 64 * p ^ 6 = (primesEquiv v).1 ^ 6 * p ^ 6 by rw [hv]; ring,
        valuation_natCast v h2]
      norm_num
    · rw [hc, show 48 * p ^ 2 = (primesEquiv v).1 ^ 4 * (3 * p ^ 2) by rw [hv]; ring,
        valuation_natCast v h3]
  · -- `ℓ = p`
    have h64 : ¬ (primesEquiv v).1 ∣ 64 := by
      rw [hv]; intro h
      have := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1
        (hpp.dvd_of_dvd_pow (show p ∣ 2 ^ 6 by norm_num; exact h))
      exact hp2 this
    obtain ⟨e, m, hm, h48⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show 48 ≠ 0 by norm_num) p
      hpp.ne_one
    refine localPolynomial_eq_one _ (a := 2 + e) (by omega) ?_ ?_
    · rw [hΔ, show 64 * p ^ 6 = (primesEquiv v).1 ^ 6 * 64 by rw [hv]; ring,
        valuation_natCast v h64]
      norm_num
    · rw [hc, show 48 * p ^ 2 = (primesEquiv v).1 ^ (2 + e) * m by rw [hv, h48]; ring,
        valuation_natCast v (by rwa [hv])]

end BadCurve

open IsDedekindDomain NumberField in
/-- Additive reduction at `2` and `p`. -/
theorem LFunction_curve_prime_pow_bad (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {ℓ : ℕ}
    (hℓ : ℓ = 2 ∨ ℓ = p) {k : ℕ} (hk : k ≠ 0) : (curve p).LFunction (ℓ ^ k) = 0 := by
  have hℓp : ℓ.Prime := by
    rcases hℓ with rfl | rfl
    · exact Nat.prime_two
    · exact Fact.out
  open Rat.HeightOneSpectrum in
  rw [LFunction_apply_prime_pow _ hℓp k]
  open Rat.HeightOneSpectrum in
  set v : HeightOneSpectrum (𝓞 ℚ) := primesEquiv.symm ⟨ℓ, hℓp⟩ with hv
  have hvℓ : (Rat.HeightOneSpectrum.primesEquiv v).1 = ℓ :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply (⟨ℓ, hℓp⟩ : Nat.Primes))
  have hcard := card_residue v
  rw [hvℓ] at hcard
  have hpoly := localPolynomial_curve p hp2 v (by rw [hvℓ]; exact hℓ)
  have := localEulerFactor_apply_pow_eq_zero ((curve p).baseChange (v.adicCompletion ℚ)) hpoly
    (R := v.adicCompletionIntegers ℚ) (by rw [hcard]; exact hℓp.one_lt) hk
  rwa [hcard] at this

/-! ### §5: Gauss and Hecke -/

theorem coeff_zero : coeff 0 = 0 := by decide

theorem coeff_one : coeff 1 = 1 := by decide +kernel

/-- Gauss: `a_ℓ(y² = x³ - x) = coeff ℓ`. -/
theorem trace_eq_coeff {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) : trace ℓ 1 = coeff ℓ := by
  simpa only [trace_eq_neg_sum h2, one_mul] using Gauss.neg_sum_eq_coeff h2

theorem coeff_mul {m n : ℕ} (h : m.Coprime n) : coeff (m * n) = coeff m * coeff n :=
  Hecke.coeff_mul h

theorem coeff_prime_pow {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (k : ℕ) :
    coeff (ℓ ^ k) = heckeSeq (coeff ℓ) ℓ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [heckeSeq, coeff_one]
    | 1 => simp [heckeSeq]
    | k + 2 =>
      rw [Hecke.coeff_prime_pow_add_two hℓ h2, heckeSeq, ih (k + 1) (by omega), ih k (by omega)]

theorem coeff_two_pow {k : ℕ} (hk : k ≠ 0) : coeff (2 ^ k) = 0 :=
  Hecke.coeff_two_pow hk

/-! ### Assembly -/

/-- `n ↦ (p/n) aₙ` as an arithmetic function. -/
def twistFn (p : ℕ) : ArithmeticFunction ℤ :=
  ⟨twistCoeff p, by simp [twistCoeff, coeff_zero]⟩

theorem twistFn_isMultiplicative (p : ℕ) : (twistFn p).IsMultiplicative := by
  refine ⟨by simp [twistFn, twistCoeff, coeff_one], fun {m n} hmn => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [twistFn, twistCoeff, coeff_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [twistFn, twistCoeff, coeff_zero]
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  simp only [twistFn, ArithmeticFunction.coe_mk, twistCoeff, jacobiSym.mul_right, coeff_mul hmn]
  ring

theorem LFunction_curve_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (curve p).LFunction = twistFn p := by
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers _ (LFunction_curve_isMultiplicative p) _
    (twistFn_isMultiplicative p)).2 fun ℓ k hℓ => ?_
  have := Fact.mk hℓ
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [(LFunction_curve_isMultiplicative p).map_one, (twistFn_isMultiplicative p).map_one]
  simp only [twistFn, ArithmeticFunction.coe_mk, twistCoeff, jacobiSym.pow_right]
  by_cases h2 : ℓ = 2
  · rw [LFunction_curve_prime_pow_bad p hp2 (Or.inl h2) hk.ne', h2, coeff_two_pow hk.ne', mul_zero]
  by_cases hpℓ : ℓ = p
  · subst hpℓ
    have : jacobiSym (ℓ : ℤ) ℓ = 0 := by
      rw [jacobiSym.eq_zero_iff_not_coprime, Int.gcd_self]
      simpa using hℓ.one_lt.ne'
    rw [LFunction_curve_prime_pow_bad ℓ hp2 (Or.inr rfl) hk.ne', this, zero_pow hk.ne', zero_mul]
  -- good reduction
  have hpz : ((p : ℕ) : ZMod ℓ) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact hpℓ ((Nat.prime_dvd_prime_iff_eq hℓ Fact.out).1 hd)
  have hχ : jacobiSym (p : ℤ) ℓ = quadraticChar (ZMod ℓ) (p : ZMod ℓ) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    simp [legendreSym]
  rw [LFunction_curve_prime_pow_good p h2 hpℓ, trace_twist h2 hpz, trace_eq_coeff h2,
    ← hχ, heckeSeq_mul _ _ _ k, coeff_prime_pow hℓ h2]
  rw [hχ, quadraticChar_sq_one hpz]

/-- The coefficients of Mathlib's `L`-function of `E_p` are `(p/n) aₙ`. -/
theorem LFunction_curve_apply (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) :
    (curve p).LFunction n = twistCoeff p n := by
  rw [LFunction_curve_eq p hp2]
  rfl

theorem LSeries_curve_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (s : ℂ) :
    (curve p).LSeries s = LSeries (fun n => (twistCoeff p n : ℂ)) s :=
  LSeries_congr (fun {n} _ => by simp [LFunction_curve_apply p hp2]) s

end WeakBSD32a.InfiniteFamily
