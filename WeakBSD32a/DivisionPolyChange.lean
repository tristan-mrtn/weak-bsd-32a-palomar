/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
module

public import Mathlib
public import WeakBSD32a.TwoIntegral

public section

/-!
# Division polynomials under a change of variable

Lemma T of docs/twist-central-value.md §5ter (roadmap T5): how the division polynomials `preΨ'`
transform under `x = μX + r`, applied to `y² = x³ - x` and the model `E'` with good reduction
at `1 + i`, and the resulting integrality at the primes above `2`.
-/

open Complex Polynomial WeierstrassCurve

namespace WeakBSD32a

/-- The exponent of `μ` in the transformation law of `preΨ' n`: `(n² - 1)/2` for odd `n`,
`(n² - 4)/2` for even `n` (the degree of `preΨ' n`). -/
def eμ (n : ℕ) : ℕ := (n ^ 2 - if Even n then 4 else 1) / 2

theorem two_mul_eμ_add {n : ℕ} (hn : n ≠ 0) :
    2 * eμ n + (if Even n then 4 else 1) = n ^ 2 := by
  unfold eμ
  have : (if Even n then 4 else 1) ≤ n ^ 2 := by
    split_ifs with h
    · have : 2 ≤ n := by
        rcases h with ⟨k, hk⟩; omega
      nlinarith
    · have : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      nlinarith
  have h2 : 2 ∣ n ^ 2 - (if Even n then 4 else 1) := by
    split_ifs with h
    · rcases h with ⟨k, hk⟩; subst hk
      have : (k + k) ^ 2 = 2 * (2 * k ^ 2) := by ring
      omega
    · rw [Nat.not_even_iff_odd] at h
      rcases h with ⟨k, hk⟩; subst hk
      have : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
      omega
  omega

theorem two_mul_eμ_odd {n : ℕ} (h : n % 2 = 1) : 2 * eμ n + 1 = n ^ 2 := by
  have := two_mul_eμ_add (n := n) (by omega)
  have h' : ¬ Even n := by rw [Nat.even_iff]; omega
  simpa [h'] using this

theorem two_mul_eμ_even {n : ℕ} (h : n % 2 = 0) (hn : n ≠ 0) : 2 * eμ n + 4 = n ^ 2 := by
  have := two_mul_eμ_add (n := n) hn
  have h' : Even n := by rw [Nat.even_iff]; exact h
  simpa [h'] using this

section transform

variable {R : Type*} [CommRing R]

/-- Lemma T: the transformation law of the division polynomials under `x = μX + r`. -/
theorem preΨ'_comp (W W' : WeierstrassCurve R) (μ r : R)
    (h2 : W.Ψ₂Sq.comp (C μ * X + C r) = C (μ ^ 3) * W'.Ψ₂Sq)
    (h3 : W.Ψ₃.comp (C μ * X + C r) = C (μ ^ 4) * W'.Ψ₃)
    (h4 : W.preΨ₄.comp (C μ * X + C r) = C (μ ^ 6) * W'.preΨ₄) (n : ℕ) :
    (W.preΨ' n).comp (C μ * X + C r) = C (μ ^ eμ n) * W'.preΨ' n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp
    | 1, _ => simp [eμ]
    | 2, _ => simp [eμ]
    | 3, _ => (rw [show eμ 3 = 4 by decide]; simpa using h3)
    | 4, _ => (rw [show eμ 4 = 6 by decide]; simpa using h4)
    | n + 5, ih =>
      obtain ⟨m, hm | hm⟩ : ∃ m, n + 5 = 2 * (m + 3) ∨ n + 5 = 2 * (m + 2) + 1 := by
        rcases Nat.even_or_odd' (n + 5) with ⟨k, hk | hk⟩
        · exact ⟨k - 3, Or.inl (by omega)⟩
        · exact ⟨k - 2, Or.inr (by omega)⟩
      · rw [hm]
        have i1 := ih (m + 1) (by omega)
        have i2 := ih (m + 2) (by omega)
        have i3 := ih (m + 3) (by omega)
        have i4 := ih (m + 4) (by omega)
        have i5 := ih (m + 5) (by omega)
        have e6 := two_mul_eμ_even (n := 2 * (m + 3)) (by omega) (by omega)
        have key : eμ (2 * (m + 3)) = 2 * eμ (m + 2) + eμ (m + 3) + eμ (m + 5) ∧
            eμ (2 * (m + 3)) = eμ (m + 1) + eμ (m + 3) + 2 * eμ (m + 4) := by
          rcases Nat.mod_two_eq_zero_or_one m with h | h
          · have e1 := two_mul_eμ_odd (n := m + 1) (by omega)
            have e2 := two_mul_eμ_even (n := m + 2) (by omega) (by omega)
            have e3 := two_mul_eμ_odd (n := m + 3) (by omega)
            have e4 := two_mul_eμ_even (n := m + 4) (by omega) (by omega)
            have e5 := two_mul_eμ_odd (n := m + 5) (by omega)
            constructor <;> nlinarith
          · have e1 := two_mul_eμ_even (n := m + 1) (by omega) (by omega)
            have e2 := two_mul_eμ_odd (n := m + 2) (by omega)
            have e3 := two_mul_eμ_even (n := m + 3) (by omega) (by omega)
            have e4 := two_mul_eμ_odd (n := m + 4) (by omega)
            have e5 := two_mul_eμ_even (n := m + 5) (by omega) (by omega)
            constructor <;> nlinarith
        rw [preΨ'_even, preΨ'_even, sub_comp, mul_comp, mul_comp, mul_comp, mul_comp, pow_comp,
          pow_comp, i1, i2, i3, i4, i5, mul_sub]
        congr 1
        · rw [key.1]; simp only [map_pow, map_mul, pow_add, pow_mul]; ring
        · rw [key.2]; simp only [map_pow, map_mul, pow_add, pow_mul]; ring
      · rw [hm]
        have i1 := ih (m + 1) (by omega)
        have i2 := ih (m + 2) (by omega)
        have i3 := ih (m + 3) (by omega)
        have i4 := ih (m + 4) (by omega)
        have e6 := two_mul_eμ_odd (n := 2 * (m + 2) + 1) (by omega)
        have key : (Even m → eμ (2 * (m + 2) + 1) = eμ (m + 4) + 3 * eμ (m + 2) + 6 ∧
              eμ (2 * (m + 2) + 1) = eμ (m + 1) + 3 * eμ (m + 3)) ∧
            (¬ Even m → eμ (2 * (m + 2) + 1) = eμ (m + 4) + 3 * eμ (m + 2) ∧
              eμ (2 * (m + 2) + 1) = eμ (m + 1) + 3 * eμ (m + 3) + 6) := by
          rcases Nat.mod_two_eq_zero_or_one m with h | h
          · have e1 := two_mul_eμ_odd (n := m + 1) (by omega)
            have e2 := two_mul_eμ_even (n := m + 2) (by omega) (by omega)
            have e3 := two_mul_eμ_odd (n := m + 3) (by omega)
            have e4 := two_mul_eμ_even (n := m + 4) (by omega) (by omega)
            refine ⟨fun _ => ?_, fun hh => absurd (Nat.even_iff.mpr h) hh⟩
            constructor <;> nlinarith
          · have e1 := two_mul_eμ_even (n := m + 1) (by omega) (by omega)
            have e2 := two_mul_eμ_odd (n := m + 2) (by omega)
            have e3 := two_mul_eμ_even (n := m + 3) (by omega) (by omega)
            have e4 := two_mul_eμ_odd (n := m + 4) (by omega)
            refine ⟨fun hh => absurd (Nat.even_iff.mp hh) (by omega), fun _ => ?_⟩
            constructor <;> nlinarith
        rw [W.preΨ'_odd m, W'.preΨ'_odd m]
        by_cases hE : Even m
        · simp only [hE, ite_true, sub_comp, mul_comp, pow_comp, h2, i1, i2, i3, i4, mul_sub,
            mul_one]
          congr 1
          · rw [(key.1 hE).1]; simp only [map_pow, map_mul, pow_add, pow_mul]; ring
          · rw [(key.1 hE).2]; simp only [map_pow, map_mul, pow_add, pow_mul]; ring
        · simp only [hE, ite_false, sub_comp, mul_comp, pow_comp, h2, i1, i2, i3, i4, mul_sub,
            mul_one]
          congr 1
          · rw [(key.2 hE).1]; simp only [map_pow, map_mul, pow_add, pow_mul]; ring
          · rw [(key.2 hE).2]; simp only [map_pow, map_mul, pow_add, pow_mul]; ring

end transform


/-! ### The curves -/

/-- The curve `y² = x³ - x`. The point `(℘(z), ℘'(z)/2)` lies on it for the square lattice. -/
def W₁ : WeierstrassCurve ℤ := ⟨0, 0, 0, -1, 0⟩

/-- The model `E' : Y² + (i-1)XY + Y = X³ + 2iX² - iX` of `W₁` (b-invariants `(6i, -1-i, 1, i)`),
obtained by `x = μX + r`, `μ = -2i/s`, `r = 1/s`, `s² = 1 - 2i`. -/
noncomputable def WcI (i : ℂ) : WeierstrassCurve ℂ := ⟨i - 1, 2 * i, 1, -i, 0⟩

/-- `WcI` at `i = I`. -/
noncomputable def Wc : WeierstrassCurve ℂ := WcI I

theorem rel_t {t : ℂ} (ht : t ^ 2 * (1 - 2 * I) = 1) :
    2 * I = 5 * t ^ 2 - 1 ∧ 5 * t ^ 4 = 2 * t ^ 2 - 1 := by
  have hI : I ^ 2 = -1 := Complex.I_sq
  have h1 : 2 * I = 5 * t ^ 2 - 1 := by
    linear_combination (-(1 + 2 * I)) * ht + (-4 * t ^ 2) * hI
  exact ⟨h1, by linear_combination (4 / 5) * hI - (2 * I + 5 * t ^ 2 - 1) / 5 * h1⟩

theorem comp_Ψ₂Sq_aux (i t : ℂ) (h1 : 2 * i = 5 * t ^ 2 - 1) (h2 : 5 * t ^ 4 = 2 * t ^ 2 - 1) :
    ((W₁.map (Int.castRingHom ℂ)).Ψ₂Sq).comp (C (-2 * i * t) * X + C t) =
      C ((-2 * i * t) ^ 3) * (WcI i).Ψ₂Sq := by
  refine Polynomial.funext fun z => ?_
  simp [Ψ₂Sq, W₁, WcI, b₂, b₄, b₆]
  obtain rfl : i = (5 * t ^ 2 - 1) / 2 := by linear_combination h1 / 2
  linear_combination (625*z^2*t^9/4 + t^7*(1125*z^2/4 - 125*z) + t^5*(25 - 525*z^2/4) + t^3*(55*z^2/4 + 25*z - 5) + t*(-4*z - 4)) * h2

theorem comp_Ψ₂Sq {t : ℂ} (ht : t ^ 2 * (1 - 2 * I) = 1) :
    ((W₁.map (Int.castRingHom ℂ)).Ψ₂Sq).comp (C (-2 * I * t) * X + C t) =
      C ((-2 * I * t) ^ 3) * Wc.Ψ₂Sq :=
  comp_Ψ₂Sq_aux I t (rel_t ht).1 (rel_t ht).2

theorem comp_Ψ₃_aux (i t : ℂ) (h1 : 2 * i = 5 * t ^ 2 - 1) (h2 : 5 * t ^ 4 = 2 * t ^ 2 - 1) :
    ((W₁.map (Int.castRingHom ℂ)).Ψ₃).comp (C (-2 * i * t) * X + C t) =
      C ((-2 * i * t) ^ 4) * (WcI i).Ψ₃ := by
  refine Polynomial.funext fun z => ?_
  simp [Ψ₃, W₁, WcI, b₂, b₄, b₆, b₈]
  obtain rfl : i = (5 * t ^ 2 - 1) / 2 := by linear_combination h1 / 2
  linear_combination (-3125*z^3*t^12/4 + t^10*(-1250*z^3 + 1875*z^2/2 - 625/2) + t^8*(1875*z^3/2 - 375*z^2/2 - 375*z + 375/2) + t^6*(-200*z^3 - 375*z^2/2 + 150*z + 25/2) + t^4*(55*z^3/4 + 135*z^2/2 + 45*z - 15/2) + t^2*(-6*z^2 - 12*z - 8) - 1) * h2

theorem comp_Ψ₃ {t : ℂ} (ht : t ^ 2 * (1 - 2 * I) = 1) :
    ((W₁.map (Int.castRingHom ℂ)).Ψ₃).comp (C (-2 * I * t) * X + C t) =
      C ((-2 * I * t) ^ 4) * Wc.Ψ₃ :=
  comp_Ψ₃_aux I t (rel_t ht).1 (rel_t ht).2

theorem comp_preΨ₄_aux (i t : ℂ) (h1 : 2 * i = 5 * t ^ 2 - 1) (h2 : 5 * t ^ 4 = 2 * t ^ 2 - 1) :
    ((W₁.map (Int.castRingHom ℂ)).preΨ₄).comp (C (-2 * i * t) * X + C t) =
      C ((-2 * i * t) ^ 6) * (WcI i).preΨ₄ := by
  refine Polynomial.funext fun z => ?_
  simp [preΨ₄, W₁, WcI, b₂, b₄, b₆, b₈]
  obtain rfl : i = (5 * t ^ 2 - 1) / 2 := by linear_combination h1 / 2
  linear_combination (-390625*z*t^20/8 + t^18*(-78125*z^5/4 - 390625*z/8 + 78125/4) + t^16*(-46875*z^5/2 + 78125*z^4/2 - 78125*z^2 + 734375*z/8 - 15625) + t^14*(140625*z^5/4 - 46875*z^4/2 - 31250*z^3 + 78125*z^2 - 265625*z/8 + 15625/4) + t^12*(-15625*z^5 - 3125*z^4 + 25000*z^3 - 18750*z^2 + 13125*z/8 - 1250) + t^10*(13125*z^5/4 + 5625*z^4 - 2500*z^3 - 1250*z^2 - 10875*z/8 + 2375/4) + t^8*(-675*z^5/2 - 3375*z^4/2 - 2000*z^3 - 1125*z^2 + 4725*z/8 + 75) + t^6*(55*z^5/4 + 425*z^4/2 + 550*z^3 + 475*z^2 + 2805*z/8 - 125/4) + t^4*(-10*z^4 - 40*z^3 + 20*z^2 + 20*z - 32) + t^2*(-10*z^2 - 20*z - 6) + 2) * h2

theorem comp_preΨ₄ {t : ℂ} (ht : t ^ 2 * (1 - 2 * I) = 1) :
    ((W₁.map (Int.castRingHom ℂ)).preΨ₄).comp (C (-2 * I * t) * X + C t) =
      C ((-2 * I * t) ^ 6) * Wc.preΨ₄ :=
  comp_preΨ₄_aux I t (rel_t ht).1 (rel_t ht).2

/-- Values of the division polynomials of `y² = x³ - x`. -/
theorem eval_Ψ₂Sq_W₁ (x : ℂ) : ((W₁.map (Int.castRingHom ℂ)).Ψ₂Sq).eval x = 4 * x ^ 3 - 4 * x := by
  simp [Ψ₂Sq, W₁, b₂, b₄, b₆]
  ring

theorem eval_Ψ₃_W₁ (x : ℂ) : ((W₁.map (Int.castRingHom ℂ)).Ψ₃).eval x = 3 * x ^ 4 - 6 * x ^ 2 - 1 := by
  simp [Ψ₃, W₁, b₂, b₄, b₆, b₈]
  ring

theorem eval_preΨ₄_W₁ (x : ℂ) :
    ((W₁.map (Int.castRingHom ℂ)).preΨ₄).eval x = 2 * x ^ 6 - 10 * x ^ 4 - 10 * x ^ 2 + 2 := by
  simp [preΨ₄, W₁, b₂, b₄, b₆, b₈]
  ring

/-! ### Integrality -/

/-- The model `Wc` is the image of a curve over the Gaussian integers. -/
def WG : WeierstrassCurve GaussianInt := ⟨⟨-1, 1⟩, ⟨0, 2⟩, 1, ⟨0, -1⟩, 0⟩

theorem WG_map : WG.map GaussianInt.toComplex = Wc := by
  ext <;> first
    | (simp [WG, Wc, WcI, GaussianInt.toComplex, Zsqrtd.lift]; done)
    | (simp [WG, Wc, WcI, GaussianInt.toComplex, Zsqrtd.lift]; ring)

theorem isIntegral_toComplex (c : GaussianInt) : IsIntegral ℤ (GaussianInt.toComplex c) := by
  have : GaussianInt.toComplex c = (c.re : ℂ) + (c.im : ℂ) * I := by
    simp [GaussianInt.toComplex, Zsqrtd.lift]
  rw [this]
  exact isIntegral_algebraMap.add (isIntegral_algebraMap.mul (isIntegral_I ℤ))

theorem isIntegral_coeff_preΨ'_Wc (n k : ℕ) : IsIntegral ℤ ((Wc.preΨ' n).coeff k) := by
  rw [← WG_map, WeierstrassCurve.map_preΨ', Polynomial.coeff_map]
  exact isIntegral_toComplex _

/-- A root of a polynomial with integral coefficients and leading coefficient `d ∈ ℤ`:
`d` times the root is integral. -/
theorem isIntegral_mul_of_isRoot {f : ℂ[X]} (hf : ∀ k, IsIntegral ℤ (f.coeff k)) {d : ℤ}
    (hd : f.leadingCoeff = d) {z : ℂ} (hz : f.eval z = 0) : IsIntegral ℤ ((d : ℂ) * z) := by
  set A := integralClosure ℤ ℂ
  have hl : f ∈ Polynomial.lifts (algebraMap A ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    exact ⟨⟨_, hf k⟩, rfl⟩
  obtain ⟨g, hg⟩ := hl
  have hg' : g.map (algebraMap A ℂ) = f := hg
  have hinj : Function.Injective (algebraMap A ℂ) := Subtype.val_injective
  have hlc : algebraMap A ℂ g.leadingCoeff = d := by
    rw [← hd, ← hg', Polynomial.leadingCoeff_map_of_injective hinj]
  have h0 : Polynomial.eval₂ (algebraMap A ℂ) z g = 0 := by
    rw [Polynomial.eval₂_eq_eval_map, hg']; exact hz
  have := (algebraMap A ℂ).isIntegralElem_leadingCoeff_mul g z h0
  rw [hlc] at this
  exact isIntegral_trans (R := ℤ) (A := A) _ this

/-- T5: a root of the `p`-division polynomial of `y² = x³ - x` satisfies `v(z - 1/s) ≥ 1` at
every prime above `2`. -/
theorem twoIntegral_sub_div_two_of_isRoot (p : ℕ) [Fact p.Prime] (hp : p % 2 = 1) {s : ℂ}
    (hs : s ^ 2 = 1 - 2 * I) {z : ℂ}
    (hz : ((W₁.map (Int.castRingHom ℂ)).preΨ' p).eval z = 0) :
    TwoIntegral ((z - s⁻¹) / 2) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    have := congrArg Complex.re hs
    simp at this
  have ht : s⁻¹ ^ 2 * (1 - 2 * I) = 1 := by
    rw [← hs, inv_pow]; exact inv_mul_cancel₀ (pow_ne_zero 2 hs0)
  have hμ : (-2 * I * s⁻¹ : ℂ) ≠ 0 := by
    simp [hs0]
  have hT := preΨ'_comp (W₁.map (Int.castRingHom ℂ)) Wc (-2 * I * s⁻¹) s⁻¹
    (comp_Ψ₂Sq ht) (comp_Ψ₃ ht) (comp_preΨ₄ ht) p
  have hroot : (Wc.preΨ' p).eval ((z - s⁻¹) / (-2 * I * s⁻¹)) = 0 := by
    have := congrArg (Polynomial.eval ((z - s⁻¹) / (-2 * I * s⁻¹))) hT
    simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at this
    rw [show (-2 * I * s⁻¹) * ((z - s⁻¹) / (-2 * I * s⁻¹)) + s⁻¹ = z by field_simp; ring, hz] at this
    have hne : (-2 * I * s⁻¹ : ℂ) ^ eμ p ≠ 0 := pow_ne_zero _ hμ
    exact (mul_eq_zero.mp this.symm).resolve_left hne
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hodd : ¬ Even p := by rw [Nat.even_iff]; omega
  have hlc : (Wc.preΨ' p).leadingCoeff = ((p : ℤ) : ℂ) := by
    rw [Wc.leadingCoeff_preΨ' hpC]; simp [hodd]
  have hX : TwoIntegral ((z - s⁻¹) / (-2 * I * s⁻¹)) :=
    TwoIntegral.intro (d := p) (by exact_mod_cast Nat.odd_iff.mpr hp)
      (isIntegral_mul_of_isRoot (isIntegral_coeff_preΨ'_Wc p) hlc hroot)
  have : (z - s⁻¹) / 2 = (z - s⁻¹) / (-2 * I * s⁻¹) * (-I * s⁻¹) := by
    field_simp
  rw [this]
  exact hX.mul (twoIntegral_I.neg.mul (twoIntegral_inv_of_sq_eq hs))

end WeakBSD32a
