/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
module

public import WeakBSD32a.Hecke

@[expose] public section

/-!
# Gauss: `ℓ - #{y² = x³ - x} = coeff ℓ`

`neg_sum_eq_coeff`: for an odd prime `ℓ`, `-∑ₓ ρ(x³ - x) = coeff ℓ`, where `ρ` is the quadratic
character of `𝔽_ℓ`.

* For `ℓ ≡ 3 (mod 4)` both sides vanish: `x ↦ -x` and `G ℓ = 0`.
* For `ℓ ≡ 1 (mod 4)`, let `χ : 𝔽_ℓ → ℤ[i]` be a quartic character. Then `χ² = ρ`
  (`sq_eq_quadraticChar`), and the sum is `J + J̄` for the Jacobi sum `J = J(χ, ρ)`
  (`sum_eq_jacobiSum`). Moreover `J J̄ = ℓ` (Mathlib) and `J ≡ -ℓ (mod 2 + 2i)`
  (`two_add_two_i_dvd`), so `-J` is primary of norm `ℓ` and
  `coeff ℓ = Re G(ℓ) = Re(-J - J̄) = -2 Re J` (`Hecke.G_prime_split`).

The paper proof is `docs/hecke-gauss.md`, §5.
-/

local notation "ℤ[i]" => GaussianInt

open Finset WeakBSD32a.Hecke

namespace WeakBSD32a.Gauss

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

theorem sum_eq_zero_of_mod_four_eq_three (h4 : ℓ % 4 = 3) :
    ∑ x : ZMod ℓ, quadraticChar (ZMod ℓ) (x ^ 3 - x) = 0 := by
  have hneg : quadraticChar (ZMod ℓ) (-1) = -1 := by
    rw [quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n]; omega), ZMod.card,
      ZMod.χ₄_nat_three_mod_four h4]
  have h : ∀ x : ZMod ℓ, quadraticChar (ZMod ℓ) ((-x) ^ 3 - -x) =
      -quadraticChar (ZMod ℓ) (x ^ 3 - x) := fun x => by
    rw [show (-x) ^ 3 - -x = -1 * (x ^ 3 - x) by ring, map_mul, hneg, neg_one_mul]
  have := Fintype.sum_equiv (Equiv.neg (ZMod ℓ))
    (fun x => quadraticChar (ZMod ℓ) ((-x) ^ 3 - -x)) (fun x => quadraticChar (ZMod ℓ) (x ^ 3 - x))
    fun _ => rfl
  simp only [h, sum_neg_distrib] at this
  linarith

/-! ### A quartic character and its square -/

theorem isPrimitiveRoot_i : IsPrimitiveRoot (⟨0, 1⟩ : ℤ[i]) 4 := by
  refine IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide) fun l hl hl4 => ?_
  interval_cases l <;> decide

theorem exists_quartic (h4 : ℓ % 4 = 1) : ∃ χ : MulChar (ZMod ℓ) ℤ[i], orderOf χ = 4 :=
  MulChar.exists_mulChar_orderOf (ZMod ℓ) (by rw [ZMod.card]; omega) isPrimitiveRoot_i

variable {χ : MulChar (ZMod ℓ) ℤ[i]}

omit hℓ in
theorem pow_four_eq_one (hχ : orderOf χ = 4) : χ ^ 4 = 1 := hχ ▸ pow_orderOf_eq_one χ

omit hℓ in
theorem pow_ne_one (hχ : orderOf χ = 4) {k : ℕ} (hk : k ≠ 0) (hk4 : k < 4) : χ ^ k ≠ 1 :=
  pow_ne_one_of_lt_orderOf hk (hχ ▸ hk4)

/-- `χ²` is the quadratic character: both are trivial on squares, and `χ² ≠ 1`. -/
theorem sq_eq_quadraticChar (hχ : orderOf χ = 4) :
    χ ^ 2 = (quadraticChar (ZMod ℓ)).ringHomComp (Int.castRingHom ℤ[i]) := by
  have hψ2 : (χ ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact pow_four_eq_one hχ
  have hsq1 : ∀ a : ZMod ℓ, a ≠ 0 → (χ ^ 2) a * (χ ^ 2) a = 1 := fun a ha => by
    rw [← sq, ← MulChar.pow_apply' _ two_ne_zero, hψ2, MulChar.one_apply (Ne.isUnit ha)]
  have hsq : ∀ a : ZMod ℓ, a ≠ 0 → IsSquare a → (χ ^ 2) a = 1 := by
    rintro a ha ⟨b, rfl⟩
    rw [map_mul]
    exact hsq1 b (by rintro rfl; simp at ha)
  obtain ⟨c, hc⟩ := MulChar.ne_one_iff.1 (pow_ne_one hχ two_ne_zero (by norm_num))
  have hc0 : (c : ZMod ℓ) ≠ 0 := c.ne_zero
  have hcm : (χ ^ 2) c = -1 := (mul_self_eq_one_iff.1 (hsq1 c hc0)).resolve_left hc
  have hcs : ¬IsSquare (c : ZMod ℓ) := fun h => hc (hsq c hc0 h)
  refine MulChar.ext' fun a => ?_
  rw [MulChar.ringHomComp_apply]
  by_cases ha : a = 0
  · simp [ha, MulChar.map_zero]
  by_cases hs : IsSquare a
  · rw [hsq a ha hs, (quadraticChar_one_iff_isSquare ha).2 hs, map_one]
  · rw [quadraticChar_neg_one_iff_not_isSquare.2 hs]
    have hac : IsSquare (a * c) := by
      rw [← quadraticChar_one_iff_isSquare (mul_ne_zero ha hc0), map_mul,
        quadraticChar_neg_one_iff_not_isSquare.2 hs, quadraticChar_neg_one_iff_not_isSquare.2 hcs]
      norm_num
    have := hsq _ (mul_ne_zero ha hc0) hac
    rw [map_mul, hcm] at this
    simp only [map_neg, map_one]
    linear_combination -this

/-! ### The character sum as a Jacobi sum -/

theorem sum_eq_jacobiSum (h4 : ℓ % 4 = 1) (hχ : orderOf χ = 4) :
    ((∑ x : ZMod ℓ, quadraticChar (ZMod ℓ) (x ^ 3 - x) : ℤ) : ℤ[i]) =
      jacobiSum χ (χ ^ 2) + jacobiSum (χ ^ 3) (χ ^ 2) := by
  have h2 : ringChar (ZMod ℓ) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hρ : ∀ a, ((quadraticChar (ZMod ℓ) a : ℤ) : ℤ[i]) = (χ ^ 2) a := fun a => by
    rw [sq_eq_quadraticChar hχ, MulChar.ringHomComp_apply]; rfl
  have hneg : (χ ^ 2) (-1) = 1 := by
    rw [← hρ, quadraticChar_neg_one h2, ZMod.card, ZMod.χ₄_nat_one_mod_four h4]; rfl
  have hcard : ∀ u : ZMod ℓ,
      ((univ.filter fun x : ZMod ℓ => x ^ 2 = u).card : ℤ[i]) = 1 + (χ ^ 2) u := by
    intro u
    have := quadraticChar_card_sqrts h2 u
    simp only [Set.toFinset_ofPred] at this
    rw [← hρ, add_comm]
    exact_mod_cast this
  have hfib : ∀ F : ZMod ℓ → ℤ[i], ∑ x, F (x ^ 2) =
      ∑ u, ((univ.filter fun x : ZMod ℓ => x ^ 2 = u).card : ℤ[i]) * F u := by
    intro F
    refine (sum_fiberwise univ (fun x : ZMod ℓ => x ^ 2) (fun x => F (x ^ 2))).symm.trans
      (sum_congr rfl fun u _ => ?_)
    rw [sum_congr rfl fun x hx => congrArg F (mem_filter.1 hx).2, sum_const, nsmul_eq_mul]
  push_cast
  simp_rw [hρ]
  calc ∑ x, (χ ^ 2) (x ^ 3 - x) = ∑ x, χ (x ^ 2) * (χ ^ 2) (x ^ 2 - 1) := by
        refine sum_congr rfl fun x _ => ?_
        rw [show x ^ 3 - x = x * (x ^ 2 - 1) by ring, map_mul, MulChar.pow_apply' _ two_ne_zero,
          map_pow]
    _ = ∑ u, (1 + (χ ^ 2) u) * (χ u * (χ ^ 2) (u - 1)) := by
        rw [hfib fun u => χ u * (χ ^ 2) (u - 1)]
        simp_rw [hcard]
    _ = _ := by
        simp only [jacobiSum, add_mul, one_mul, sum_add_distrib]
        congr 1 <;> refine sum_congr rfl fun u _ => ?_
        · rw [show u - 1 = -1 * (1 - u) by ring, map_mul, hneg, one_mul]
        · rw [show u - 1 = -1 * (1 - u) by ring, map_mul, hneg, one_mul,
            MulChar.pow_apply' _ (by norm_num : 3 ≠ 0), MulChar.pow_apply' _ two_ne_zero]
          ring

/-- A unit `z` of `ℤ[i]` with `z⁴ = 1` has `z̄ = z³`. -/
theorem star_eq_pow_three {z : ℤ[i]} (hz : z ^ 4 = 1) : star z = z ^ 3 := by
  have hu : IsUnit z := IsUnit.of_pow_eq_one hz (by norm_num)
  have hn : z.norm = 1 := by
    have := Zsqrtd.norm_eq_one_iff.2 hu
    have := GaussianInt.norm_nonneg z
    omega
  have h1 : z * star z = 1 := by rw [← Zsqrtd.norm_eq_mul_conj, hn]; rfl
  calc star z = star z * z ^ 4 := by rw [hz, mul_one]
    _ = (z * star z) * z ^ 3 := by ring
    _ = z ^ 3 := by rw [h1, one_mul]

theorem jacobiSum_pow_three (hχ : orderOf χ = 4) :
    jacobiSum (χ ^ 3) (χ ^ 2) = star (jacobiSum χ (χ ^ 2)) := by
  have hstar : ∀ a, star (χ a) = (χ ^ 3) a := by
    intro a
    rw [MulChar.pow_apply' _ (by norm_num : 3 ≠ 0)]
    by_cases ha : a = 0
    · simp [ha, MulChar.map_zero]
    · refine star_eq_pow_three ?_
      rw [← MulChar.pow_apply' _ (by norm_num : 4 ≠ 0), pow_four_eq_one hχ,
        MulChar.one_apply (Ne.isUnit ha)]
  have hreal : ∀ a, star ((χ ^ 2) a) = (χ ^ 2) a := by
    intro a
    rw [sq_eq_quadraticChar hχ, MulChar.ringHomComp_apply]
    exact star_intCast _
  simp only [jacobiSum, star_sum, star_mul', hstar, hreal]

/-! ### The norm and the congruence of the Jacobi sum -/

theorem jacobiSum_mul_star (hχ : orderOf χ = 4) :
    jacobiSum χ (χ ^ 2) * star (jacobiSum χ (χ ^ 2)) = ℓ := by
  have hinj : Function.Injective GaussianInt.toComplex := GaussianInt.toComplex_injective
  have h1 : χ ≠ 1 := by simpa using pow_ne_one hχ one_ne_zero (by norm_num)
  have h2 : χ ^ 2 ≠ 1 := pow_ne_one hχ two_ne_zero (by norm_num)
  have h3 : χ * χ ^ 2 ≠ 1 := by
    rw [← pow_succ']; exact pow_ne_one hχ (by norm_num) (by norm_num)
  have hinv1 : χ⁻¹ = χ ^ 3 := by
    rw [inv_eq_iff_mul_eq_one, ← pow_succ', pow_four_eq_one hχ]
  have hinv2 : (χ ^ 2)⁻¹ = χ ^ 2 := by
    rw [inv_eq_iff_mul_eq_one, ← pow_add, pow_four_eq_one hχ]
  have key := jacobiSum_mul_jacobiSum_inv (F := ZMod ℓ) (F' := ℂ)
    (by rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]; exact hℓ.out.ne_zero.symm)
    ((MulChar.ringHomComp_ne_one_iff hinj).2 h1) ((MulChar.ringHomComp_ne_one_iff hinj).2 h2)
    (by rw [← MulChar.ringHomComp_mul]; exact (MulChar.ringHomComp_ne_one_iff hinj).2 h3)
  rw [MulChar.ringHomComp_inv, MulChar.ringHomComp_inv, jacobiSum_ringHomComp,
    jacobiSum_ringHomComp, ZMod.card, hinv1, hinv2, ← map_mul, jacobiSum_pow_three hχ] at key
  apply hinj
  rw [key, map_natCast]

theorem one_add_i_dvd_sub_one {z : ℤ[i]} (hz : z.norm % 2 = 1) : (⟨1, 1⟩ : ℤ[i]) ∣ z - 1 := by
  rw [norm_eq] at hz
  have hsq : ∀ x : ℤ, x ^ 2 % 2 = x % 2 := fun x => by
    rcases Int.emod_two_eq_zero_or_one x with h | h <;> simp [pow_two, Int.mul_emod, h]
  have h1 := hsq z.re
  have h2 := hsq z.im
  have h : (z.re + z.im) % 2 = 1 := by
    generalize z.re ^ 2 = A at *
    generalize z.im ^ 2 = B at *
    omega
  refine ⟨⟨(z.re + z.im - 1) / 2, (z.im - z.re + 1) / 2⟩, ?_⟩
  ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega

/-- `J(χ, χ²) ≡ -ℓ (mod 2 + 2i)`: one factor `1 + i` more than Mathlib's
`exists_jacobiSum_eq_neg_one_add`, because `χ²` takes values `±1`. -/
theorem two_add_two_i_dvd (hχ : orderOf χ = 4) :
    (⟨2, 2⟩ : ℤ[i]) ∣ jacobiSum χ (χ ^ 2) + ℓ := by
  have h1 : χ ≠ 1 := by simpa using pow_ne_one hχ one_ne_zero (by norm_num)
  have h2 : χ ^ 2 ≠ 1 := pow_ne_one hχ two_ne_zero (by norm_num)
  have hsum1 : ∑ x, χ x = 0 := MulChar.sum_eq_zero_of_ne_one h1
  have hsum2 : ∑ x : ZMod ℓ, (χ ^ 2) (1 - x) = 0 := by
    rw [Fintype.sum_equiv (Equiv.subLeft 1) (fun x => (χ ^ 2) (1 - x)) (fun x => (χ ^ 2) x)
      fun _ => rfl]
    exact MulChar.sum_eq_zero_of_ne_one h2
  have hexp : jacobiSum χ (χ ^ 2) + ℓ = ∑ x, (χ x - 1) * ((χ ^ 2) (1 - x) - 1) := by
    have : ∑ x, (χ x - 1) * ((χ ^ 2) (1 - x) - 1) = ∑ x, χ x * (χ ^ 2) (1 - x) - ∑ x, χ x -
        ∑ x, (χ ^ 2) (1 - x) + ∑ _x : ZMod ℓ, (1 : ℤ[i]) := by
      rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [this, hsum1, hsum2, sum_const, card_univ, ZMod.card, jacobiSum]
    simp
  rw [hexp]
  refine dvd_sum fun x _ => ?_
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hx1 : x = 1
  · simp [hx1]
  have hA : (⟨1, 1⟩ : ℤ[i]) ∣ χ x - 1 := by
    refine one_add_i_dvd_sub_one ?_
    have hu : (χ x) ^ 4 = 1 := by
      rw [← MulChar.pow_apply' _ (by norm_num : 4 ≠ 0), pow_four_eq_one hχ,
        MulChar.one_apply (Ne.isUnit hx0)]
    have := Zsqrtd.norm_eq_one_iff.2 (IsUnit.of_pow_eq_one hu (by norm_num))
    have := GaussianInt.norm_nonneg (χ x)
    omega
  have hB : (2 : ℤ[i]) ∣ (χ ^ 2) (1 - x) - 1 := by
    have hx1' : (1 : ZMod ℓ) - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
    rw [sq_eq_quadraticChar hχ, MulChar.ringHomComp_apply]
    rcases quadraticChar_dichotomy hx1' with h | h <;> rw [h]
    · simp
    · exact ⟨-1, by simp; norm_num⟩
  rw [show (⟨2, 2⟩ : ℤ[i]) = ⟨1, 1⟩ * 2 by decide]
  exact mul_dvd_mul hA hB

/-- Gauss: `-∑ₓ ρ(x³ - x) = coeff ℓ` for every odd prime `ℓ` (`docs/hecke-gauss.md` §5). -/
theorem neg_sum_eq_coeff (h2 : ℓ ≠ 2) :
    -∑ x : ZMod ℓ, quadraticChar (ZMod ℓ) (x ^ 3 - x) = coeff ℓ := by
  rcases odd_prime_mod_four hℓ.out h2 with h4 | h4
  · obtain ⟨χ, hχ⟩ := exists_quartic h4
    have hS := sum_eq_jacobiSum h4 hχ
    rw [jacobiSum_pow_three hχ] at hS
    set J := jacobiSum χ (χ ^ 2)
    have hN : (-J).norm = ℓ := by
      have h := jacobiSum_mul_star hχ
      rw [← Zsqrtd.norm_eq_mul_conj] at h
      have := congrArg Zsqrtd.re h
      simp only [Zsqrtd.re_intCast, Zsqrtd.re_natCast] at this
      rw [Zsqrtd.norm_neg, this]
    have hP : IsPrimary (-J) := by
      have hl : IsPrimary (ℓ : ℤ[i]) := by
        simpa using isPrimary_intCast.2 (show (ℓ : ℤ) % 4 = 1 by omega)
      rw [isPrimary_iff] at hl ⊢
      rw [show -J - 1 = ((ℓ : ℤ[i]) - 1) - (J + ℓ) by ring]
      exact dvd_sub hl (two_add_two_i_dvd hχ)
    rw [coeff_eq_re_G, G_prime_split h4 hP hN]
    have := congrArg Zsqrtd.re hS
    simp only [Zsqrtd.re_intCast, Zsqrtd.re_add, Zsqrtd.re_star] at this
    simp only [Zsqrtd.re_add, Zsqrtd.re_star, Zsqrtd.re_neg]
    linarith
  · rw [sum_eq_zero_of_mod_four_eq_three h4, coeff_eq_re_G, G_prime_inert h4]
    rfl

end WeakBSD32a.Gauss
