/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
module

public import Mathlib
public import WeakBSD32a.SquareLattice
public import WeakBSD32a.WeierstrassQ
public import WeakBSD32a.DivisionValues
public import WeakBSD32a.DivisionPolyChange

public section

/-!
# `x_β` is a root of the `p`-division polynomial

Lemmas L7–L10 of docs/twist-central-value.md §5quater: corollaries of the identity (Q), the
multiplication formula `W_{N+1} W_{N-1} = W_N² (℘z - ℘(Nz))` for the normalised elliptic divisibility
sequence of `y² = x³ - x`, and the conclusion that `℘(βϖ/p)` is a root of `preΨ' p`.
-/

open Complex Filter Topology
open scoped PeriodPair

namespace WeakBSD32a.TwistCentralValue

/-- `℘` of the square lattice. -/
local notation "𝔓" => PeriodPair.weierstrassP squareLattice
/-- `℘'` of the square lattice. -/
local notation "𝔓'" => PeriodPair.derivWeierstrassP squareLattice

theorem derivWeierstrassP_sq_squareLattice {z : ℂ} (hz : z ∉ squareLattice.lattice) :
    𝔓' z ^ 2 = 4 * 𝔓 z ^ 3 - 4 * 𝔓 z := by
  rw [squareLattice.derivWeierstrassP_sq z hz, g₂_squareLattice, g₃_squareLattice]; ring

/-- L7a (S-form). -/
theorem weierstrassP_S {u v : ℂ} (hu : u ∉ squareLattice.lattice) (hv : v ∉ squareLattice.lattice)
    (huv : u + v ∉ squareLattice.lattice) (huv' : u - v ∉ squareLattice.lattice) :
    (𝔓 (u + v) + 𝔓 (u - v)) * (𝔓 u - 𝔓 v) ^ 2 = 2 * (𝔓 u + 𝔓 v) * (𝔓 u * 𝔓 v - 1) := by
  have h0 := weierstrassP_Q hu hv huv huv' 0
  have h1 := weierstrassP_Q hu hv huv huv' 1
  linear_combination h0 - h1

/-- L7b. -/
theorem derivWeierstrassP_eq_zero_of_eq {u v : ℂ} (hu : u ∉ squareLattice.lattice)
    (hv : v ∉ squareLattice.lattice) (huv : u + v ∉ squareLattice.lattice)
    (huv' : u - v ∉ squareLattice.lattice) (h : 𝔓 u = 𝔓 v) : 𝔓' v = 0 := by
  have hS := weierstrassP_S hu hv huv huv'
  rw [h] at hS
  have h2 := derivWeierstrassP_sq_squareLattice hv
  have : 𝔓 v * (𝔓 v ^ 2 - 1) = 0 := by linear_combination -hS / 4
  have : 𝔓' v ^ 2 = 0 := by rw [h2]; linear_combination 4 * this
  exact pow_eq_zero_iff (two_ne_zero) |>.1 this

/-- L7c, when `3z ∉ Λ`. -/
theorem duplication_aux {z : ℂ} (hz : z ∉ squareLattice.lattice)
    (h2 : 2 * z ∉ squareLattice.lattice) (h3 : 3 * z ∉ squareLattice.lattice) :
    𝔓 (2 * z) * 𝔓' z ^ 2 = (𝔓 z ^ 2 + 1) ^ 2 := by
  have hQ := weierstrassP_Q (u := 2 * z) (v := z) h2 hz (by rwa [show 2 * z + z = 3 * z by ring])
    (by rwa [show 2 * z - z = z by ring]) (𝔓 z)
  rw [show 2 * z + z = 3 * z by ring, show 2 * z - z = z by ring] at hQ
  rw [derivWeierstrassP_sq_squareLattice hz]
  linear_combination hQ

theorem eventually_mul_notMem {n : ℂ} (hn : n ≠ 0) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, n * w ∉ squareLattice.lattice := by
  have h1 : ((squareLattice.lattice : Set ℂ) \ {n * z})ᶜ ∈ 𝓝 (n * z) :=
    squareLattice.compl_lattice_sdiff_singleton_mem_nhds _
  have h2 : ∀ᶠ w in 𝓝 z, n * w ∈ ((squareLattice.lattice : Set ℂ) \ {n * z})ᶜ :=
    ((continuous_const.mul continuous_id : Continuous fun w : ℂ => n * w).continuousAt).eventually h1
  filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with w hw hne hmem
  apply hw
  refine ⟨hmem, ?_⟩
  intro h
  exact hne (mul_left_cancel₀ hn (Set.mem_singleton_iff.1 h))

/-- L7c (duplication). -/
theorem duplication {z : ℂ} (hz : z ∉ squareLattice.lattice)
    (h2 : 2 * z ∉ squareLattice.lattice) :
    𝔓 (2 * z) * 𝔓' z ^ 2 = (𝔓 z ^ 2 + 1) ^ 2 := by
  by_cases h3 : 3 * z ∈ squareLattice.lattice
  swap
  · exact duplication_aux hz h2 h3
  set f : ℂ → ℂ := fun w => 𝔓 (2 * w) * 𝔓' w ^ 2 - (𝔓 w ^ 2 + 1) ^ 2 with hf
  have hP : ContinuousAt 𝔓 z :=
    (squareLattice.analyticOnNhd_weierstrassP z (Set.mem_compl hz)).continuousAt
  have hP2 : ContinuousAt 𝔓 (2 * z) :=
    (squareLattice.analyticOnNhd_weierstrassP _ (Set.mem_compl h2)).continuousAt
  have hD : ContinuousAt 𝔓' z := by
    have : 𝔓' = deriv 𝔓 := squareLattice.deriv_weierstrassP.symm
    rw [this]
    exact (squareLattice.analyticOnNhd_weierstrassP z (Set.mem_compl hz)).deriv.continuousAt
  have hcont : ContinuousAt f z := by
    have h2c : ContinuousAt (fun w : ℂ => 𝔓 (2 * w)) z :=
      ContinuousAt.comp (g := 𝔓) (f := fun w : ℂ => 2 * w) hP2
        (continuous_const.mul continuous_id).continuousAt
    exact (h2c.mul (hD.pow 2)).sub ((hP.pow 2).add continuousAt_const |>.pow 2)
  have hev : ∀ᶠ w in 𝓝[≠] z, f w = 0 := by
    filter_upwards [eventually_mul_notMem (one_ne_zero (α := ℂ)) z,
      eventually_mul_notMem (two_ne_zero (α := ℂ)) z,
      eventually_mul_notMem (three_ne_zero (α := ℂ)) z] with w h1 h2 h3
    rw [one_mul] at h1
    simp only [hf]
    rw [duplication_aux h1 h2 h3, sub_self]
  have h0 : f z = 0 :=
    tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hev.mono fun w hw => hw.symm))
  simp only [hf] at h0
  linear_combination h0

theorem half_period_aux {z h : ℂ} (hz : z ∉ squareLattice.lattice)
    (h2z : 2 * z ∉ squareLattice.lattice) (hh : h ∉ squareLattice.lattice)
    (hh2 : 2 * h ∈ squareLattice.lattice) (e : 𝔓 z = 𝔓 h) : (𝔓 h ^ 2 + 1) ^ 2 = 0 := by
  have hzh : z + h ∉ squareLattice.lattice := fun hm => h2z (by
    have := squareLattice.lattice.sub_mem (squareLattice.lattice.add_mem hm hm) hh2
    convert this using 1; ring)
  have hzh' : z - h ∉ squareLattice.lattice := fun hm => h2z (by
    have := squareLattice.lattice.add_mem (squareLattice.lattice.add_mem hm hm) hh2
    convert this using 1; ring)
  have := weierstrassP_Q hz hh hzh hzh' 0
  rw [e] at this
  linear_combination -this

theorem half_one_notMem : (varpi : ℂ) / 2 ∉ squareLattice.lattice :=
  by simpa [squareLattice_ω₁] using squareLattice.ω₁_div_two_notMem_lattice

theorem two_half_one_mem : 2 * ((varpi : ℂ) / 2) ∈ squareLattice.lattice := by
  rw [mul_div_cancel₀ _ two_ne_zero]; exact varpi_mem_squareLattice

theorem half_two_notMem : (varpi : ℂ) * I / 2 ∉ squareLattice.lattice :=
  by simpa [squareLattice_ω₂] using squareLattice.ω₂_div_two_notMem_lattice

theorem two_half_two_mem : 2 * ((varpi : ℂ) * I / 2) ∈ squareLattice.lattice := by
  rw [mul_div_cancel₀ _ two_ne_zero]
  simpa [squareLattice_ω₂] using squareLattice.ω₂_mem_lattice

theorem weierstrassP_half_two : 𝔓 ((varpi : ℂ) * I / 2) = -1 := by
  rw [show (varpi : ℂ) * I / 2 = I * (varpi / 2) by ring, weierstrassP_I_mul, weierstrassP_half]

theorem half_three_notMem : (varpi : ℂ) / (1 + I) ∉ squareLattice.lattice := by
  have := (squareLattice.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := -1 / 2)).not.mpr
    (by simp)
  convert this using 2
  rw [varpi_div_one_add_I]
  simp only [squareLattice_ω₁, squareLattice_ω₂]
  push_cast
  ring

theorem two_half_three_mem : 2 * ((varpi : ℂ) / (1 + I)) ∈ squareLattice.lattice := by
  rw [varpi_div_one_add_I]
  have := squareLattice.lattice.sub_mem varpi_mem_squareLattice squareLattice.ω₂_mem_lattice
  rw [squareLattice_ω₂] at this
  convert this using 1
  ring

/-- L7d. -/
theorem derivWeierstrassP_ne_zero {z : ℂ} (hz : z ∉ squareLattice.lattice)
    (h2z : 2 * z ∉ squareLattice.lattice) : 𝔓' z ≠ 0 := by
  intro h0
  have hode := derivWeierstrassP_sq_squareLattice hz
  rw [h0] at hode
  have h3 : 𝔓 z * ((𝔓 z - 1) * (𝔓 z + 1)) = 0 := by linear_combination -hode / 4
  rcases mul_eq_zero.1 h3 with h | h
  · have := half_period_aux hz h2z half_three_notMem two_half_three_mem
      (by rw [weierstrassP_varpi_div_one_add_I]; exact h)
    rw [weierstrassP_varpi_div_one_add_I] at this
    norm_num at this
  rcases mul_eq_zero.1 h with h | h
  · have := half_period_aux hz h2z half_one_notMem two_half_one_mem
      (by rw [weierstrassP_half]; linear_combination h)
    rw [weierstrassP_half] at this
    norm_num at this
  · have := half_period_aux hz h2z half_two_notMem two_half_two_mem
      (by rw [weierstrassP_half_two]; linear_combination h)
    rw [weierstrassP_half_two] at this
    norm_num at this

/-! ### L8: `normEDS` and `preΨ'` -/

open WeierstrassCurve in
theorem normEDS_eq_eval_preΨ' (x b : ℂ) (hb : b ^ 2 = 4 * x ^ 3 - 4 * x) (n : ℕ) :
    normEDS b (((W₁.map (Int.castRingHom ℂ)).Ψ₃).eval x)
        (((W₁.map (Int.castRingHom ℂ)).preΨ₄).eval x) n =
      ((W₁.map (Int.castRingHom ℂ)).preΨ' n).eval x * if Even n then b else 1 := by
  rw [normEDS_ofNat]
  congr 1
  have h := map_preNormEDS' (Polynomial.evalRingHom x) (((W₁.map (Int.castRingHom ℂ)).Ψ₂Sq) ^ 2)
    ((W₁.map (Int.castRingHom ℂ)).Ψ₃) ((W₁.map (Int.castRingHom ℂ)).preΨ₄) n
  rw [preΨ']
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, eval_Ψ₂Sq_W₁] at h ⊢
  rw [h, ← hb]
  ring_nf

/-! ### L9: the multiplication formula -/

theorem mult_step_alg {a B c t u v w s A Bq D Y : ℂ} (ht : t ≠ 0) (hu : u ≠ 0)
    (R : s * t - w * v * B + c * u ^ 2 = 0) (E2 : w * v = u ^ 2 * A) (E3 : u * t = v ^ 2 * Bq)
    (E4 : D * Bq * A ^ 2 = (a ^ 2 + 1) ^ 2 - Y * B) (hcc : c = a * B - (a ^ 2 + 1) ^ 2)
    (hA : A = a - Y) : s * u = w ^ 2 * D := by
  subst hA
  have : t * u * (s * u) = t * u * (w ^ 2 * D) := by
    linear_combination u ^ 2 * R + (u ^ 2 * B - (w * v + u ^ 2 * (a - Y)) * D * Bq) * E2
      - w ^ 2 * D * E3 - u ^ 4 * E4 - u ^ 4 * hcc
  exact mul_left_cancel₀ (mul_ne_zero ht hu) this

theorem mult_three_alg {a b X2 X3 : ℂ} (hode : b ^ 2 = 4 * a ^ 3 - 4 * a)
    (E1 : X2 * b ^ 2 = (a ^ 2 + 1) ^ 2)
    (E2 : (X3 + a) * (X2 - a) ^ 2 = 2 * (X2 + a) * (X2 * a - 1))
    (hc : 3 * a ^ 4 - 6 * a ^ 2 - 1 = b ^ 2 * (a - X2)) :
    (2 * a ^ 6 - 10 * a ^ 4 - 10 * a ^ 2 + 2) * b * b = (3 * a ^ 4 - 6 * a ^ 2 - 1) ^ 2 * (a - X3) := by
  linear_combination (-(b ^ 2) * (2 - 6 * a ^ 2)) * E1 - b ^ 2 * (2 * a ^ 3 + 2 * a) * hode
    + b ^ 4 * E2 - ((3 * a ^ 4 - 6 * a ^ 2 - 1) + b ^ 2 * (a - X2)) * (a - X3) * hc

/-- L9 (multiplication formula `W_{k+1} W_{k-1} = W_k² (℘z - ℘(kz))`), indexed by `n = k - 1`. -/
theorem multiplication_formula {z : ℂ} {N : ℕ} (hN : 2 ≤ N)
    (hz : ∀ n : ℕ, n + 1 ≤ N → ((n : ℂ) + 1) * z ∉ squareLattice.lattice)
    (W : ℤ → ℂ)
    (hW : W = normEDS (𝔓' z) (3 * 𝔓 z ^ 4 - 6 * 𝔓 z ^ 2 - 1)
      (2 * 𝔓 z ^ 6 - 10 * 𝔓 z ^ 4 - 10 * 𝔓 z ^ 2 + 2)) :
    ∀ n : ℕ, n + 1 ≤ N → ∀ (l i j : ℤ) (y : ℂ), l = n → i = n + 1 → j = n + 2 →
      y = ((n : ℂ) + 1) * z → W i ≠ 0 ∧ W j * W l = W i ^ 2 * (𝔓 z - 𝔓 y) := by
  have hz1 : z ∉ squareLattice.lattice := by simpa using hz 0 (by omega)
  have hz2 : 2 * z ∉ squareLattice.lattice := by
    have := hz 1 (by omega)
    norm_num at this
    exact this
  have hb := derivWeierstrassP_ne_zero hz1 hz2
  have hode := derivWeierstrassP_sq_squareLattice hz1
  have hdup := duplication hz1 hz2
  have hW0 : W 0 = 0 := by simp [hW]
  have hW1 : W 1 = 1 := by simp [hW]
  have hW2 : W 2 = 𝔓' z := by simp [hW]
  have hW3 : W 3 = 3 * 𝔓 z ^ 4 - 6 * 𝔓 z ^ 2 - 1 := by simp [hW]
  have hW4 : W 4 = (2 * 𝔓 z ^ 6 - 10 * 𝔓 z ^ 4 - 10 * 𝔓 z ^ 2 + 2) * 𝔓' z := by simp [hW]
  have hrel : ∀ t v u w s : ℤ, v = t + 1 → u = t + 2 → w = t + 3 → s = t + 4 →
      W s * W t - W w * W v * 𝔓' z ^ 2 + (3 * 𝔓 z ^ 4 - 6 * 𝔓 z ^ 2 - 1) * W u ^ 2 = 0 := by
    intro t v u w s hv hu hw hs
    have h := IsEllipticSequence.normEDS (𝔓' z) (3 * 𝔓 z ^ 4 - 6 * 𝔓 z ^ 2 - 1)
      (2 * 𝔓 z ^ 6 - 10 * 𝔓 z ^ 4 - 10 * 𝔓 z ^ 2 + 2) (t + 2) 2 1
    rw [← hW] at h
    simp only [IsEllipticNet.rel] at h
    rw [show t + 2 + 2 + 0 = s by omega, show t + 2 - 2 = t by omega,
      show t + 2 + 1 + 0 = w by omega, show t + 2 - 1 = v by omega, show t + 2 + 0 = u by omega,
      show (1 : ℤ) + 0 = 1 by norm_num, show (2 : ℤ) + 0 = 2 by norm_num,
      show (2 : ℤ) + 1 + 0 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, ← hu, hW1, hW2, hW3] at h
    linear_combination h
  have hC2 : 3 * 𝔓 z ^ 4 - 6 * 𝔓 z ^ 2 - 1 = 𝔓' z ^ 2 * (𝔓 z - 𝔓 (2 * z)) := by
    linear_combination hdup - 𝔓 z * hode
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn l i j y hl hi hj hy
  rcases n with _ | _ | _ | m
  · obtain rfl : l = 0 := by simpa using hl
    obtain rfl : i = 1 := by simpa using hi
    obtain rfl : j = 2 := by simpa using hj
    obtain rfl : y = z := by simpa using hy
    rw [hW0, hW1, hW2]
    simp
  · obtain rfl : l = 1 := by simpa using hl
    obtain rfl : i = 2 := by simpa using hi
    obtain rfl : j = 3 := by simpa using hj
    obtain rfl : y = 2 * z := by rw [hy]; norm_num
    rw [hW1, hW2, hW3]
    refine ⟨hb, ?_⟩
    linear_combination hC2
  · have hz3 : 3 * z ∉ squareLattice.lattice := by
      have := hz 2 hn
      norm_num at this
      exact this
    obtain rfl : l = 2 := by simpa using hl
    obtain rfl : i = 3 := by simpa using hi
    obtain rfl : j = 4 := by simpa using hj
    obtain rfl : y = 3 * z := by rw [hy]; norm_num
    have hne : 𝔓 z - 𝔓 (2 * z) ≠ 0 := by
      intro h
      apply hb
      refine derivWeierstrassP_eq_zero_of_eq (u := 2 * z) (v := z) hz2 hz1
        (by rwa [show 2 * z + z = 3 * z by ring]) (by rwa [show 2 * z - z = z by ring]) ?_
      linear_combination -h
    have hS := weierstrassP_S (u := 2 * z) (v := z) hz2 hz1
      (by rwa [show 2 * z + z = 3 * z by ring]) (by rwa [show 2 * z - z = z by ring])
    rw [show 2 * z + z = 3 * z by ring, show 2 * z - z = z by ring] at hS
    rw [hW2, hW3, hW4]
    refine ⟨?_, ?_⟩
    · rw [hC2]; exact mul_ne_zero (pow_ne_zero 2 hb) hne
    · exact mult_three_alg hode hdup hS hC2
  · -- `k = m + 4`
    have hzm : ∀ k : ℕ, k ≤ m + 4 → 1 ≤ k → (k : ℂ) * z ∉ squareLattice.lattice := by
      intro k hk1 hk2
      obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
      simpa using hz q (by omega)
    have hl' : l = (m : ℤ) + 3 := by rw [hl]; push_cast; ring
    have hi' : i = (m : ℤ) + 4 := by rw [hi]; push_cast; ring
    have hj' : j = (m : ℤ) + 5 := by rw [hj]; push_cast; ring
    have hy' : y = ((m : ℂ) + 4) * z := by rw [hy]; push_cast; ring
    subst hl' hi' hj' hy'
    have hm3 := hzm (m + 3) (by omega) (by omega)
    have hm4 := hzm (m + 4) (by omega) (by omega)
    have hm2 := hzm (m + 2) (by omega) (by omega)
    push_cast at hm3 hm4 hm2
    obtain ⟨hu, E2⟩ := ih (m + 2) (by omega) (by omega) ((m : ℤ) + 2) ((m : ℤ) + 3)
      ((m : ℤ) + 4) (((m : ℂ) + 3) * z) (by push_cast; ring) (by push_cast; ring)
      (by push_cast; ring) (by push_cast; ring)
    obtain ⟨hv, E3⟩ := ih (m + 1) (by omega) (by omega) ((m : ℤ) + 1) ((m : ℤ) + 2)
      ((m : ℤ) + 3) (((m : ℂ) + 2) * z) (by push_cast; ring) (by push_cast; ring)
      (by push_cast; ring) (by push_cast; ring)
    obtain ⟨ht, -⟩ := ih m (by omega) (by omega) (m : ℤ) ((m : ℤ) + 1)
      ((m : ℤ) + 2) (((m : ℂ) + 1) * z) (by ring) (by ring)
      (by ring) (by ring)
    have hne : 𝔓 z - 𝔓 (((m : ℂ) + 3) * z) ≠ 0 := by
      intro h
      apply hb
      refine derivWeierstrassP_eq_zero_of_eq (u := ((m : ℂ) + 3) * z) (v := z) hm3 hz1
        (by rwa [show ((m : ℂ) + 3) * z + z = ((m : ℂ) + 4) * z by ring])
        (by rwa [show ((m : ℂ) + 3) * z - z = ((m : ℂ) + 2) * z by ring]) ?_
      linear_combination -h
    have hw : W ((m : ℤ) + 4) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at E2
      exact mul_ne_zero (pow_ne_zero 2 hu) hne E2.symm
    refine ⟨hw, ?_⟩
    have hQ := weierstrassP_Q (u := ((m : ℂ) + 3) * z) (v := z) hm3 hz1
      (by rwa [show ((m : ℂ) + 3) * z + z = ((m : ℂ) + 4) * z by ring])
      (by rwa [show ((m : ℂ) + 3) * z - z = ((m : ℂ) + 2) * z by ring]) (𝔓 z)
    rw [show ((m : ℂ) + 3) * z + z = ((m : ℂ) + 4) * z by ring,
      show ((m : ℂ) + 3) * z - z = ((m : ℂ) + 2) * z by ring] at hQ
    have R := hrel ((m : ℤ) + 1) ((m : ℤ) + 2) ((m : ℤ) + 3) ((m : ℤ) + 4) ((m : ℤ) + 5)
      (by ring) (by ring) (by ring) (by ring)
    exact mult_step_alg (a := 𝔓 z) (B := 𝔓' z ^ 2) (Y := 𝔓 (((m : ℂ) + 3) * z)) ht hu R E2 E3
      (by linear_combination hQ + 𝔓 (((m : ℂ) + 3) * z) * hode)
      (by linear_combination (-𝔓 z) * hode) rfl

/-! ### L10: assembly -/

theorem mul_notMem_lattice (p : ℕ) [Fact p.Prime] {a b : ℕ} (ha : a < p) (hb : b < p)
    (hab : ¬ (a = 0 ∧ b = 0)) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < p) :
    (k : ℂ) * (((a : ℂ) + b * I) * varpi / p) ∉ squareLattice.lattice := by
  intro h
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hmem := (squareLattice.mul_ω₁_add_mul_ω₂_mem_lattice (α := (k * a / p : ℚ))
    (β := (k * b / p : ℚ))).1 (by
      rw [squareLattice_ω₁, squareLattice_ω₂]
      convert h using 1
      push_cast
      field_simp)
  have key : ∀ c : ℕ, c < p → ((k * c / p : ℚ)).den = 1 → c = 0 := by
    intro c hc hden
    have h1 := Rat.den_eq_one_iff _ |>.1 hden
    have h2 : (k * c : ℚ) = (((k * c / p : ℚ).num : ℤ) : ℚ) * p := by
      rw [h1]; field_simp
    have h3 : ((k * c : ℕ) : ℤ) = (k * c / p : ℚ).num * p := by exact_mod_cast h2
    have h4 : p ∣ k * c := by
      have : (p : ℤ) ∣ ((k * c : ℕ) : ℤ) := ⟨_, by rw [h3]; ring⟩
      exact_mod_cast this
    rcases (Fact.out : p.Prime).dvd_mul.1 h4 with h5 | h5
    · exact absurd (Nat.le_of_dvd (by omega) h5) (by omega)
    · exact Nat.eq_zero_of_dvd_of_lt h5 hc
  exact hab ⟨key a ha hmem.1, key b hb hmem.2⟩

/-- L10: `x_β` is a root of `preΨ' p`. -/
theorem isRoot_preΨ'_x_aux (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) {β : ZMod p × ZMod p}
    (hβ : β ∈ squares p) : ((W₁.map (Int.castRingHom ℂ)).preΨ' p).eval (x p β) = 0 := by
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  set a := β.1.val with ha
  set b := β.2.val with hb
  set z : ℂ := ((a : ℂ) + b * I) * varpi / p with hzdef
  have hxz : x p β = 𝔓 z := x_eq p β
  have hab : ¬ (a = 0 ∧ b = 0) := by
    rintro ⟨h1, h2⟩
    apply zero_notMem_squares p hp
    have e1 : β.1 = 0 := by rwa [ha, ZMod.val_eq_zero] at h1
    have e2 : β.2 = 0 := by rwa [hb, ZMod.val_eq_zero] at h2
    have : β = (0, 0) := Prod.ext e1 e2
    rwa [this] at hβ
  have hz : ∀ n : ℕ, n + 1 ≤ p - 1 → ((n : ℂ) + 1) * z ∉ squareLattice.lattice := by
    intro n hn
    have := mul_notMem_lattice p (ZMod.val_lt β.1) (ZMod.val_lt β.2) hab (k := n + 1) (by omega)
      (by omega)
    have e : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
    rw [e]
    exact this
  have hz1 : z ∉ squareLattice.lattice := by simpa using hz 0 (by omega)
  have hode := derivWeierstrassP_sq_squareLattice hz1
  have hmf := multiplication_formula (z := z) (N := p - 1) (by omega) hz _ rfl
  -- `℘((p-1) z) = ℘ z`
  have hpz : (p : ℂ) * z ∈ squareLattice.lattice := by
    have : (p : ℂ) * z = (a : ℂ) * squareLattice.ω₁ + (b : ℂ) * squareLattice.ω₂ := by
      rw [squareLattice_ω₁, squareLattice_ω₂, hzdef]
      field_simp
    rw [this]
    exact PeriodPair.mem_lattice.2 ⟨a, b, by simp⟩
  have hX : 𝔓 (((((p - 2 : ℕ) : ℂ) + 1)) * z) = 𝔓 z := by
    have e : (((p - 2 : ℕ) : ℂ) + 1) * z = -z + ((p : ℂ) * z) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e]
    have := squareLattice.weierstrassP_add_coe (-z) ⟨_, hpz⟩
    simp only at this
    rw [this, squareLattice.weierstrassP_neg]
  obtain ⟨-, h1⟩ := hmf (p - 2) (by omega) ((p - 2 : ℕ) : ℤ) ((p - 2 : ℕ) + 1 : ℤ)
    ((p - 2 : ℕ) + 2 : ℤ) ((((p - 2 : ℕ) : ℂ) + 1) * z) rfl rfl rfl rfl
  obtain ⟨h2, -⟩ := hmf (p - 3) (by omega) ((p - 3 : ℕ) : ℤ) ((p - 3 : ℕ) + 1 : ℤ)
    ((p - 3 : ℕ) + 2 : ℤ) ((((p - 3 : ℕ) : ℂ) + 1) * z) rfl rfl rfl rfl
  rw [hX, sub_self, mul_zero] at h1
  have e1 : ((p - 2 : ℕ) : ℤ) + 2 = p := by omega
  have e2 : ((p - 3 : ℕ) : ℤ) + 1 = ((p - 2 : ℕ) : ℤ) := by omega
  rw [e1] at h1
  rw [e2] at h2
  have hWp := (mul_eq_zero.1 h1).resolve_right h2
  rw [hxz]
  have hnorm := normEDS_eq_eval_preΨ' (𝔓 z) (𝔓' z) hode p
  rw [eval_Ψ₃_W₁, eval_preΨ₄_W₁] at hnorm
  rw [hWp] at hnorm
  have hodd : ¬ Even p := by rw [Nat.not_even_iff_odd, Nat.odd_iff]; omega
  simp only [hodd, ↓reduceIte, mul_one] at hnorm
  exact hnorm.symm

end WeakBSD32a.TwistCentralValue
