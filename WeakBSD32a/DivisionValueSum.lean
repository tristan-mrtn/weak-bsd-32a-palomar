/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
module

public import Mathlib
public import WeakBSD32a.CotSeries
public import WeakBSD32a.SquareLattice
public import WeakBSD32a.DivisionValues
public import WeakBSD32a.DivisionRoot
public import WeakBSD32a.EllipticLiouville

public section

/-!
# `1 / (℘ - i)` through the cotangent series

`℘'(ϖ/(2+2i)) = 2(1-i)`, `1/(℘ - i) = c₁ (cotZ(z/ϖ - u₁) - cotZ(z/ϖ + u₁)) + C`, the constants, and
`conj A = -A` (docs/twist-central-value.md §3bis.3, roadmap K5–K8, K9 corollary). All statements
are proved.
-/

open Complex
open scoped PeriodPair Real

namespace WeakBSD32a.TwistCentralValue

theorem diag_notMem {s : ℝ} (hs : ∀ m : ℤ, (m : ℝ) ≠ s) :
    ((s : ℂ) * ((1 - I) * varpi)) ∉ squareLattice.lattice := by
  intro h
  obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.1 h
  rw [squareLattice_ω₁, squareLattice_ω₂] at e
  have hre := congrArg Complex.re e
  simp at hre
  have hv := varpi_pos.ne'
  exact hs m (hre.resolve_right hv)

/-- Roadmap K5: the sign of `℘'(z₁)`, `z₁ = ϖ/(2+2i)`: `℘'(z₁) = 2(1 − i)`. -/
theorem derivWeierstrassP_varpi_div_two_add_two_I :
    ℘'[squareLattice] (varpi / (2 + 2 * I)) = 2 * (1 - I) := by
  set c : ℂ := (1 - I) * varpi with hc
  have hz1 : (varpi : ℂ) / (2 + 2 * I) = c * ((1 / 4 : ℝ) : ℂ) := by
    have : (2 + 2 * I : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    rw [div_eq_iff this, hc]
    push_cast
    ring_nf
    simp only [I_sq]
    ring
  have hzn : ∀ t : ℝ, 0 < t → t < 1 → (c * (t : ℂ)) ∉ squareLattice.lattice := by
    intro t h0 h1
    rw [mul_comm]
    refine diag_notMem fun m hm => ?_
    have h2 : (0 : ℝ) < m := by linarith
    have h3 : (m : ℝ) < 1 := by linarith
    have : (0 : ℤ) < m := by exact_mod_cast h2
    have : m < (1 : ℤ) := by exact_mod_cast h3
    omega
  have hz1n : (varpi : ℂ) / (2 + 2 * I) ∉ squareLattice.lattice := by
    rw [hz1]; exact hzn _ (by norm_num) (by norm_num)
  have hP1 := weierstrassP_div_two_add_two_I
  have hsq := derivWeierstrassP_sq_squareLattice hz1n
  rw [hP1] at hsq
  have hsq' : (℘'[squareLattice] (varpi / (2 + 2 * I))) ^ 2 = (2 * (1 - I)) ^ 2 := by
    rw [hsq]; ring_nf; simp only [I_sq, I_pow_three]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq' with h | h
  · exact h
  exfalso
  -- the real function `e s = -I ℘(c s)`
  have hconj : ∀ s : ℝ, starRingEnd ℂ (c * (s : ℂ)) = I * (c * (s : ℂ)) := by
    intro s
    simp only [hc, map_mul, map_sub, conj_ofReal, conj_I, map_one, conj_ofReal]
    ring_nf; simp only [I_sq]; ring
  have hereal : ∀ s : ℝ, (((-I * ℘[squareLattice] (c * (s : ℂ))).re : ℝ) : ℂ)
      = -I * ℘[squareLattice] (c * (s : ℂ)) := by
    intro s
    apply Complex.conj_eq_iff_re.1
    rw [map_mul, map_neg, conj_I, ← weierstrassP_conj, hconj, weierstrassP_I_mul]
    ring
  set hh : ℝ → ℝ := fun s => (-I * ℘[squareLattice] (c * (s : ℂ))).re with hhdef
  have hderiv : ∀ s : ℝ, (c * (s : ℂ)) ∉ squareLattice.lattice →
      HasDerivAt hh (-I * (℘'[squareLattice] (c * (s : ℂ)) * (c * 1))).re s := by
    intro s hs
    have hP : HasDerivAt ℘[squareLattice] (℘'[squareLattice] (c * (s : ℂ))) (c * (s : ℂ)) := by
      have := ((squareLattice.analyticOnNhd_weierstrassP _ hs).differentiableAt).hasDerivAt
      rwa [PeriodPair.deriv_weierstrassP] at this
    have h1 : HasDerivAt (fun w : ℂ => c * w) (c * 1) (s : ℂ) := (hasDerivAt_id _).const_mul c
    have h2 := (hP.comp (s : ℂ) (h1) :
      HasDerivAt (fun w : ℂ => ℘[squareLattice] (c * w)) _ (s : ℂ))
    exact (h2.const_mul (-I)).real_of_complex
  have h14 : hh (1 / 4) = 1 := by
    simp only [hhdef]; rw [← hz1, hP1]; simp
  have hc2 : c * ((1 / 2 : ℝ) : ℂ) = varpi / (1 + I) := by
    rw [eq_div_iff one_add_I_ne_zero, hc]
    push_cast
    ring_nf
    simp only [I_sq]
    ring
  have h12 : hh (1 / 2) = 0 := by
    simp only [hhdef]; rw [hc2, weierstrassP_varpi_div_one_add_I]; simp
  have hd : HasDerivAt hh (4 * varpi) (1 / 4) := by
    have := hderiv (1 / 4) (by rw [← hz1]; exact hz1n)
    have hv : (-I * (℘'[squareLattice] (c * ((1 / 4 : ℝ) : ℂ)) * (c * 1))).re = 4 * varpi := by
      rw [← hz1, h]
      have : (-I * (-(2 * (1 - I)) * (c * 1))) = ((4 * varpi : ℝ) : ℂ) := by
        rw [hc]; push_cast; ring_nf; simp only [I_sq, I_pow_three]; ring
      rw [this, Complex.ofReal_re]
    rwa [hv] at this
  have hpos : 0 < 4 * varpi := by have := varpi_pos; linarith
  have hev := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds hpos)
  have hev2 : ∀ᶠ s in nhdsWithin (1 / 4 : ℝ) (Set.Ioi (1 / 4)), 0 < slope hh (1 / 4) s :=
    (nhdsWithin_mono _ (fun x hx => ne_of_gt hx) |> fun hm => hm hev)
  obtain ⟨s0, hs0, hs0'⟩ := (hev2.and (Ioo_mem_nhdsGT (by norm_num : (1 / 4 : ℝ) < 1 / 2))).exists
  have hs0a : (1 / 4 : ℝ) < s0 := hs0'.1
  have hs0b : s0 < 1 / 2 := hs0'.2
  have hhs0 : 1 < hh s0 := by
    rw [slope_def_field] at hs0
    have : 0 < hh s0 - hh (1 / 4) := by
      have := (div_pos_iff_of_pos_right (by linarith : (0 : ℝ) < s0 - 1 / 4)).1 hs0
      exact this
    linarith
  have hcont : ContinuousOn hh (Set.Icc s0 (1 / 2)) := by
    intro s hs
    refine (hderiv s (hzn s (by linarith [hs.1]) (by linarith [hs.2]))).continuousAt.continuousWithinAt
  obtain ⟨t, ht, htv⟩ := intermediate_value_Icc' (by linarith) hcont ⟨by rw [h12]; norm_num, hhs0.le⟩
  have ht1 : (1 / 4 : ℝ) < t := by linarith [ht.1]
  have ht2 : t < 1 / 2 := by
    rcases ht.2.lt_or_eq with h' | h'
    · exact h'
    · rw [h'] at htv; rw [h12] at htv; norm_num at htv
  have hPt : ℘[squareLattice] (c * (t : ℂ)) = I := by
    have h1 := hereal t
    have h2 : (-I * ℘[squareLattice] (c * (t : ℂ))) = 1 := by
      rw [← h1]; have : (-I * ℘[squareLattice] (c * (t : ℂ))).re = 1 := htv
      rw [this]; simp
    have : ℘[squareLattice] (c * (t : ℂ)) = I * (-I * ℘[squareLattice] (c * (t : ℂ))) := by
      rw [← mul_assoc, show I * -I = 1 by rw [mul_neg, I_mul_I]; simp, one_mul]
    rw [this, h2, mul_one]
  have hu := hzn t (by linarith) (by linarith)
  have huv1 : c * (t : ℂ) + c * ((1 / 4 : ℝ) : ℂ) ∉ squareLattice.lattice := by
    have := hzn (t + 1 / 4) (by linarith) (by linarith)
    convert this using 2; push_cast; ring
  have huv2 : c * (t : ℂ) - c * ((1 / 4 : ℝ) : ℂ) ∉ squareLattice.lattice := by
    have := hzn (t - 1 / 4) (by linarith) (by linarith)
    convert this using 2; push_cast; ring
  have h0 := derivWeierstrassP_eq_zero_of_eq hu (by rw [← hz1]; exact hz1n) huv1 huv2
    (by rw [hPt, ← hz1, hP1])
  rw [← hz1, h] at h0
  have : (2 * (1 - I) : ℂ) ≠ 0 := by
    intro h3
    have := congrArg Complex.re h3
    simp at this
  exact this (neg_eq_zero.1 h0)

theorem coords_notMem {a b : ℝ} (h : (∀ m : ℤ, a ≠ m) ∨ (∀ n : ℤ, b ≠ n)) :
    (a : ℂ) * varpi + b * (varpi * I) ∉ squareLattice.lattice := by
  intro hm
  obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.1 hm
  rw [squareLattice_ω₁, squareLattice_ω₂] at e
  have := coords_eq (a := (m : ℝ)) (b := (n : ℝ)) (c := a) (d := b) (by push_cast; exact e)
  rcases h with h | h
  · exact h m this.1.symm
  · exact h n this.2.symm

theorem not_int_of_half {t : ℝ} (ht : ∃ k : ℤ, t = k + 1 / 2 ∨ t = k + 1 / 4 ∨ t = k + 3 / 4) :
    ∀ m : ℤ, t ≠ m := by
  rintro m rfl
  obtain ⟨k, h | h | h⟩ := ht
  · have : (2 : ℝ) * ((m : ℝ) - k) = 1 := by linarith
    have h2 : (2 : ℤ) * (m - k) = 1 := by exact_mod_cast this
    omega
  · have : (4 : ℝ) * ((m : ℝ) - k) = 1 := by linarith
    have h2 : (4 : ℤ) * (m - k) = 1 := by exact_mod_cast this
    omega
  · have : (4 : ℝ) * ((m : ℝ) - k) = 3 := by linarith
    have h2 : (4 : ℤ) * (m - k) = 3 := by exact_mod_cast this
    omega

local notation "z₁" => (varpi : ℂ) / (2 + 2 * I)
local notation "u₁" => (1 : ℂ) / (2 + 2 * I)

theorem z1_eq : (varpi : ℂ) / (2 + 2 * I) =
    ((1 / 4 : ℝ) : ℂ) * varpi + ((-1 / 4 : ℝ) : ℂ) * (varpi * I) := by
  have h22 : (2 + 2 * I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  rw [div_eq_iff h22]; push_cast; ring_nf; simp only [I_sq]; ring

theorem z1_notMem : z₁ ∉ squareLattice.lattice := by
  rw [z1_eq]
  exact coords_notMem (Or.inl (not_int_of_half ⟨0, Or.inr (Or.inl (by simp))⟩))

theorem two_z1_notMem : z₁ + z₁ ∉ squareLattice.lattice := by
  have : z₁ + z₁ = ((1 / 2 : ℝ) : ℂ) * varpi + ((-1 / 2 : ℝ) : ℂ) * (varpi * I) := by
    rw [z1_eq]; push_cast; ring
  rw [this]
  exact coords_notMem (Or.inl (not_int_of_half ⟨0, Or.inl (by simp)⟩))

theorem neg_z1_notMem : -z₁ ∉ squareLattice.lattice := fun h =>
  z1_notMem (by simpa using squareLattice.lattice.neg_mem h)

theorem weierstrassP_neg_z1 : ℘[squareLattice] (-z₁) = I := by
  rw [PeriodPair.weierstrassP_neg, weierstrassP_div_two_add_two_I]

theorem eq_I_of_mem {z : ℂ}
    (h : z - z₁ ∈ squareLattice.lattice ∨ z + z₁ ∈ squareLattice.lattice) :
    ℘[squareLattice] z = I := by
  rcases h with h | h
  · have e : z = z₁ + (z - z₁) := by ring
    rw [e, squareLattice.weierstrassP_add_coe z₁ ⟨_, h⟩, weierstrassP_div_two_add_two_I]
  · have e : z = -z₁ + (z + z₁) := by ring
    rw [e, squareLattice.weierstrassP_add_coe (-z₁) ⟨_, h⟩, weierstrassP_neg_z1]

theorem mem_of_eq_I {z : ℂ} (hz : z ∉ squareLattice.lattice) (h : ℘[squareLattice] z = I) :
    z - z₁ ∈ squareLattice.lattice ∨ z + z₁ ∈ squareLattice.lattice := by
  by_contra hc
  obtain ⟨h1, h2⟩ := not_or.1 hc
  have := derivWeierstrassP_eq_zero_of_eq hz z1_notMem h2 h1
    (by rw [h, weierstrassP_div_two_add_two_I])
  rw [derivWeierstrassP_varpi_div_two_add_two_I] at this
  have h3 : (2 * (1 - I) : ℂ) ≠ 0 := by
    intro h3; have := congrArg Complex.re h3; simp at this
  exact h3 this

theorem cotZ_add_int (w : ℂ) (m : ℤ) : cotZ (w + m) = cotZ w := by
  have h : Function.Periodic cotZ 1 := cotZ_add_one
  simpa using (h.int_mul m) w

theorem cotZ_add_int_I (w : ℂ) (n : ℤ) : cotZ (w + n * I) = cotZ w - 2 * π * I * n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have : w + ((i + 1 : ℤ) : ℂ) * I = (w + (i : ℤ) * I) + I := by push_cast; ring
    rw [this, cotZ_add_I, ih]; push_cast; ring
  | pred i ih =>
    have h2 := cotZ_add_I (w + ((-(i : ℤ) - 1 : ℤ) : ℂ) * I)
    rw [show w + ((-(i : ℤ) - 1 : ℤ) : ℂ) * I + I = w + ((-(i : ℤ) : ℤ) : ℂ) * I by
      push_cast; ring, ih] at h2
    push_cast at h2 ⊢
    linear_combination -h2

theorem cotZ_lattice_diff (w₁ w₂ : ℂ) (m n : ℤ) :
    cotZ (w₁ + (m + n * I)) - cotZ (w₂ + (m + n * I)) = cotZ w₁ - cotZ w₂ := by
  rw [← add_assoc, ← add_assoc, cotZ_add_int_I, cotZ_add_int_I, cotZ_add_int, cotZ_add_int]
  ring

/-- The function `1/(℘ − i) − c₁ H`. -/
noncomputable def Gk6 (z : ℂ) : ℂ :=
  1 / (℘[squareLattice] z - I) - (1 + I) / (4 * varpi) *
    (cotZ (z / varpi - u₁) - cotZ (z / varpi + u₁))

theorem meromorphic_Gk6 : Meromorphic Gk6 := by
  intro z
  have h1 : MeromorphicAt (fun z => ℘[squareLattice] z - I) z :=
    (squareLattice.meromorphic_weierstrassP z).sub (MeromorphicAt.const _ _)
  have h2 : MeromorphicAt (fun z : ℂ => cotZ (z / varpi - u₁)) z :=
    (meromorphic_cotZ _).comp_analyticAt (g := fun z : ℂ => z / varpi - u₁) (by fun_prop)
  have h3 : MeromorphicAt (fun z : ℂ => cotZ (z / varpi + u₁)) z :=
    (meromorphic_cotZ _).comp_analyticAt (g := fun z : ℂ => z / varpi + u₁) (by fun_prop)
  exact ((MeromorphicAt.const 1 z).div h1).sub ((MeromorphicAt.const _ z).mul (h2.sub h3))

theorem Gk6_add_lattice (z : ℂ) {l : ℂ} (hl : l ∈ squareLattice.lattice) :
    Gk6 (z + l) = Gk6 z := by
  obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.1 hl
  rw [squareLattice_ω₁, squareLattice_ω₂] at e
  have hv : (varpi : ℂ) ≠ 0 := varpi_ne_zero
  have hz : (z + l) / varpi = z / varpi + (m + n * I) := by
    rw [← e]; field_simp
  have hP : ℘[squareLattice] (z + l) = ℘[squareLattice] z :=
    squareLattice.weierstrassP_add_coe z ⟨l, hl⟩
  have e1 : (z + l) / varpi - u₁ = (z / varpi - u₁) + (m + n * I) := by rw [hz]; ring
  have e2 : (z + l) / varpi + u₁ = (z / varpi + u₁) + (m + n * I) := by rw [hz]; ring
  unfold Gk6
  rw [hP, e1, e2, cotZ_lattice_diff]

theorem order_Gk6_shift {w z : ℂ} (h : z - w ∈ squareLattice.lattice) :
    meromorphicOrderAt Gk6 z = meromorphicOrderAt Gk6 w := by
  have hc := meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (x := w) (f := Gk6)
    (c := z - w)
  have hfun : (Gk6 ∘ (· + (z - w))) = Gk6 := by
    funext u; exact Gk6_add_lattice u h
  rw [hfun, add_sub_cancel] at hc
  exact hc.symm

theorem ord_add_nonneg' {f g : ℂ → ℂ} {w : ℂ} (hf : MeromorphicAt f w) (hg : MeromorphicAt g w)
    (o1 : 0 ≤ meromorphicOrderAt f w) (o2 : 0 ≤ meromorphicOrderAt g w) :
    0 ≤ meromorphicOrderAt (fun z => f z + g z) w :=
  le_trans (le_min o1 o2) (meromorphicOrderAt_add hf hg)

theorem ord_neg_nonneg' {f : ℂ → ℂ} {w : ℂ} (o : 0 ≤ meromorphicOrderAt f w) :
    0 ≤ meromorphicOrderAt (fun z => -f z) w := by
  rw [← meromorphicOrderAt_fun_neg]; exact o

theorem ord_const_mul_nonneg {f : ℂ → ℂ} {w : ℂ} (c : ℂ) (hf : MeromorphicAt f w)
    (o : 0 ≤ meromorphicOrderAt f w) : 0 ≤ meromorphicOrderAt (fun z => c * f z) w := by
  have h : meromorphicOrderAt (fun z => c * f z) w =
      meromorphicOrderAt (fun _ : ℂ => c) w + meromorphicOrderAt f w :=
    meromorphicOrderAt_mul (MeromorphicAt.const c w) hf
  rw [h]
  exact add_nonneg (analyticAt_const (v := c)).meromorphicOrderAt_nonneg o

theorem ord_sub_mul_nonneg {A B : ℂ → ℂ} {w : ℂ} (c : ℂ) (hA : MeromorphicAt A w)
    (hB : MeromorphicAt B w) (oA : 0 ≤ meromorphicOrderAt A w)
    (oB : 0 ≤ meromorphicOrderAt B w) :
    0 ≤ meromorphicOrderAt (fun z => A z - c * B z) w := by
  have hcB : MeromorphicAt (fun z => c * B z) w := (MeromorphicAt.const c w).mul hB
  have o1 := ord_const_mul_nonneg c hB oB
  have : (fun z => A z - c * B z) = fun z => A z + -(c * B z) := by
    funext z; ring
  rw [this]
  exact ord_add_nonneg' hA hcB.neg oA (ord_neg_nonneg' o1)

theorem ord_comb_nonneg {A B C : ℂ → ℂ} {w : ℂ} (c : ℂ) (hA : MeromorphicAt A w)
    (hB : MeromorphicAt B w) (hC : MeromorphicAt C w) (oA : 0 ≤ meromorphicOrderAt A w)
    (oB : 0 ≤ meromorphicOrderAt B w) (oC : 0 ≤ meromorphicOrderAt C w) :
    0 ≤ meromorphicOrderAt (fun z => A z - c * B z + c * C z) w := by
  have hcB : MeromorphicAt (fun z => c * B z) w := (MeromorphicAt.const c w).mul hB
  have hcC : MeromorphicAt (fun z => c * C z) w := (MeromorphicAt.const c w).mul hC
  have o1 := ord_const_mul_nonneg c hB oB
  have o2 := ord_const_mul_nonneg c hC oC
  have : (fun z => A z - c * B z + c * C z) = fun z => (A z + -(c * B z)) + c * C z := by
    funext z; ring
  rw [this]
  exact ord_add_nonneg' (hA.add hcB.neg) hcC (ord_add_nonneg' hA hcB.neg oA (ord_neg_nonneg' o1)) o2

theorem order_cotZ_pole (b w : ℂ) (hw : w + varpi * b = 0) :
    0 ≤ meromorphicOrderAt (fun z : ℂ => cotZ (z / varpi + b) - varpi / (z + varpi * b)) w := by
  have hv : (varpi : ℂ) ≠ 0 := varpi_ne_zero
  set g : ℂ → ℂ := fun z => z / varpi + b with hg
  have hga : AnalyticAt ℂ g w := by simp only [hg]; fun_prop
  have hgd : deriv g w ≠ 0 := by
    have : deriv g w = 1 / varpi := by
      simp only [hg]
      rw [deriv_add_const, deriv_div_const, deriv_id'']
    rw [this]; exact one_div_ne_zero hv
  have hc := meromorphicOrderAt_comp_of_deriv_ne_zero (f := fun u : ℂ => cotZ u - 1 / u) hga hgd
  have h0 : g w = 0 := by
    simp only [hg]
    rw [div_add' _ _ _ hv]
    have : w + b * varpi = 0 := by rw [← hw]; ring
    rw [this, zero_div]
  rw [h0] at hc
  have hfun : (fun z : ℂ => cotZ (z / varpi + b) - varpi / (z + varpi * b)) =
      (fun u : ℂ => cotZ u - 1 / u) ∘ g := by
    funext z
    simp only [Function.comp, hg]
    have e : z / varpi + b = (z + varpi * b) / varpi := by field_simp
    rw [e, one_div_div]
  rw [hfun, hc]
  exact meromorphicOrderAt_cotZ_sub_inv_nonneg

theorem analyticAt_cotZ_minus {z : ℂ} (h : z - z₁ ∉ squareLattice.lattice) :
    AnalyticAt ℂ (fun z : ℂ => cotZ (z / varpi - u₁)) z := by
  have hv : (varpi : ℂ) ≠ 0 := varpi_ne_zero
  have ha : AnalyticAt ℂ cotZ (z / varpi - u₁) := by
    refine analyticAt_cotZ fun m n hmn => h ?_
    refine PeriodPair.mem_lattice.2 ⟨m, n, ?_⟩
    have e : z - z₁ = varpi * (z / varpi - u₁) := by field_simp
    rw [squareLattice_ω₁, squareLattice_ω₂, e, hmn]
    ring
  exact ha.comp (f := fun z : ℂ => z / varpi - u₁) (by fun_prop)

theorem analyticAt_cotZ_plus {z : ℂ} (h : z + z₁ ∉ squareLattice.lattice) :
    AnalyticAt ℂ (fun z : ℂ => cotZ (z / varpi + u₁)) z := by
  have hv : (varpi : ℂ) ≠ 0 := varpi_ne_zero
  have ha : AnalyticAt ℂ cotZ (z / varpi + u₁) := by
    refine analyticAt_cotZ fun m n hmn => h ?_
    refine PeriodPair.mem_lattice.2 ⟨m, n, ?_⟩
    have e : z + z₁ = varpi * (z / varpi + u₁) := by field_simp
    rw [squareLattice_ω₁, squareLattice_ω₂, e, hmn]
    ring
  exact ha.comp (f := fun z : ℂ => z / varpi + u₁) (by fun_prop)

theorem analyticAt_Gk6 {z : ℂ} (hz : z ∉ squareLattice.lattice) (hP : ℘[squareLattice] z ≠ I) :
    AnalyticAt ℂ Gk6 z := by
  have h1 : AnalyticAt ℂ (fun z => ℘[squareLattice] z - I) z :=
    (squareLattice.analyticOnNhd_weierstrassP _ hz).sub analyticAt_const
  have h2 := analyticAt_cotZ_minus (z := z) fun h => hP (eq_I_of_mem (Or.inl h))
  have h3 := analyticAt_cotZ_plus (z := z) fun h => hP (eq_I_of_mem (Or.inr h))
  exact (analyticAt_const.div h1 (sub_ne_zero.2 hP)).sub (analyticAt_const.mul (h2.sub h3))

theorem order_Gk6_zero : 0 ≤ meromorphicOrderAt Gk6 0 := by
  have hm : MeromorphicAt (fun z => ℘[squareLattice] z - I) 0 :=
    (squareLattice.meromorphic_weierstrassP 0).sub (MeromorphicAt.const _ _)
  have hconst : 0 ≤ meromorphicOrderAt (fun _ : ℂ => -I) 0 :=
    (analyticAt_const (v := -I)).meromorphicOrderAt_nonneg
  have hlt : meromorphicOrderAt ℘[squareLattice] 0 < meromorphicOrderAt (fun _ : ℂ => -I) 0 := by
    rw [squareLattice.order_weierstrassP 0 (zero_mem _)]
    exact lt_of_lt_of_le (by decide) hconst
  have hP : meromorphicOrderAt (fun z => ℘[squareLattice] z - I) 0 = -2 := by
    have := meromorphicOrderAt_add_eq_left_of_lt (f₁ := ℘[squareLattice])
      (f₂ := fun _ : ℂ => -I) (x := 0) (MeromorphicAt.const _ _) hlt
    rw [squareLattice.order_weierstrassP 0 (zero_mem _)] at this
    have hfun : (fun z => ℘[squareLattice] z - I) = ℘[squareLattice] + fun _ : ℂ => -I := by
      funext z; simp [sub_eq_add_neg]
    rw [hfun]; exact this
  have hF : 0 ≤ meromorphicOrderAt (fun z => 1 / (℘[squareLattice] z - I)) 0 := by
    have := meromorphicOrderAt_inv (f := fun z => ℘[squareLattice] z - I) (x := 0)
    rw [hP] at this
    have hfun : (fun z => 1 / (℘[squareLattice] z - I)) =
        (fun z => ℘[squareLattice] z - I)⁻¹ := by funext z; simp
    rw [hfun, this]
    decide
  have hH : AnalyticAt ℂ (fun z : ℂ => cotZ (z / varpi - u₁) - cotZ (z / varpi + u₁)) 0 :=
    (analyticAt_cotZ_minus (by simpa using neg_z1_notMem)).sub
      (analyticAt_cotZ_plus (by simpa using z1_notMem))
  have hfun : Gk6 = fun z => 1 / (℘[squareLattice] z - I) -
      (1 + I) / (4 * varpi) * (cotZ (z / varpi - u₁) - cotZ (z / varpi + u₁)) := rfl
  rw [hfun]
  refine ord_sub_mul_nonneg _ ?_ ?_ hF hH.meromorphicOrderAt_nonneg
  · exact (MeromorphicAt.const 1 0).div hm
  · exact hH.meromorphicAt

theorem c1_mul : (1 + I) / (4 * (varpi : ℂ)) * varpi = 1 / (2 * (1 - I)) := by
  have hv : (varpi : ℂ) ≠ 0 := varpi_ne_zero
  have h1I : (1 - I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  field_simp
  ring_nf
  simp only [I_sq]
  ring

theorem meromorphicAt_cotZ_minus (a w : ℂ) :
    MeromorphicAt (fun z : ℂ => cotZ (z / varpi - a)) w :=
  (meromorphic_cotZ _).comp_analyticAt (g := fun z : ℂ => z / varpi - a) (by fun_prop)

theorem meromorphicAt_cotZ_plus (a w : ℂ) :
    MeromorphicAt (fun z : ℂ => cotZ (z / varpi + a)) w :=
  (meromorphic_cotZ _).comp_analyticAt (g := fun z : ℂ => z / varpi + a) (by fun_prop)

theorem order_cotZ_pole_minus (a w : ℂ) (hw : w - varpi * a = 0) :
    0 ≤ meromorphicOrderAt (fun z : ℂ => cotZ (z / varpi - a) - varpi / (z - varpi * a)) w := by
  have h := order_cotZ_pole (-a) w (by rw [← hw]; ring)
  have e : (fun z : ℂ => cotZ (z / varpi - a) - varpi / (z - varpi * a)) =
      fun z : ℂ => cotZ (z / varpi + -a) - varpi / (z + varpi * -a) := by
    funext z
    rw [← sub_eq_add_neg, show z + (varpi : ℂ) * -a = z - varpi * a by ring]
  rw [e]; exact h

theorem order_Gk6_z1 : 0 ≤ meromorphicOrderAt Gk6 z₁ := by
  set φ : ℂ → ℂ := fun z => ℘[squareLattice] z - I with hφ
  have hφa : AnalyticAt ℂ φ z₁ :=
    (squareLattice.analyticOnNhd_weierstrassP _ z1_notMem).sub analyticAt_const
  have hφ0 : φ z₁ = 0 := by
    simp only [hφ]; rw [weierstrassP_div_two_add_two_I]; ring
  have hφd : deriv φ z₁ = 2 * (1 - I) := by
    simp only [hφ]
    rw [deriv_sub_const, PeriodPair.deriv_weierstrassP, derivWeierstrassP_varpi_div_two_add_two_I]
  have hne : (2 * (1 - I) : ℂ) ≠ 0 := by
    intro h3; have := congrArg Complex.re h3; simp at this
  have hK4 := meromorphicOrderAt_div_sub_nonneg (g := fun _ => (1 : ℂ)) (z₀ := z₁)
    analyticAt_const hφa hφ0 (by rw [hφd]; exact hne)
  rw [hφd] at hK4
  have hA : 0 ≤ meromorphicOrderAt (fun z => 1 / φ z - 1 / (2 * (1 - I)) / (z - z₁)) z₁ := hK4
  have hAm : MeromorphicAt (fun z => 1 / φ z - 1 / (2 * (1 - I)) / (z - z₁)) z₁ :=
    ((MeromorphicAt.const 1 _).div hφa.meromorphicAt).sub
      ((MeromorphicAt.const _ _).div ((analyticAt_id.sub analyticAt_const).meromorphicAt))
  have hB := order_cotZ_pole_minus u₁ z₁ (by ring)
  have hBm : MeromorphicAt (fun z : ℂ => cotZ (z / varpi - u₁) - varpi / (z - varpi * u₁)) z₁ :=
    (meromorphicAt_cotZ_minus _ _).sub ((MeromorphicAt.const _ _).div
      ((analyticAt_id.sub analyticAt_const).meromorphicAt))
  have hC := analyticAt_cotZ_plus (z := z₁) two_z1_notMem
  have key := ord_comb_nonneg (w := z₁) ((1 + I) / (4 * varpi)) hAm hBm hC.meromorphicAt hA hB
    hC.meromorphicOrderAt_nonneg
  have hG : Gk6 = fun z => (1 / φ z - 1 / (2 * (1 - I)) / (z - z₁)) -
      (1 + I) / (4 * varpi) * (cotZ (z / varpi - u₁) - varpi / (z - varpi * u₁)) +
        (1 + I) / (4 * varpi) * cotZ (z / varpi + u₁) := by
    funext z
    simp only [Gk6, hφ]
    rw [← c1_mul]
    ring
  rw [hG]; exact key

theorem order_Gk6_neg_z1 : 0 ≤ meromorphicOrderAt Gk6 (-z₁) := by
  set φ : ℂ → ℂ := fun z => ℘[squareLattice] z - I with hφ
  have hφa : AnalyticAt ℂ φ (-z₁) :=
    (squareLattice.analyticOnNhd_weierstrassP _ neg_z1_notMem).sub analyticAt_const
  have hφ0 : φ (-z₁) = 0 := by
    simp only [hφ]; rw [weierstrassP_neg_z1]; ring
  have hφd : deriv φ (-z₁) = -(2 * (1 - I)) := by
    simp only [hφ]
    rw [deriv_sub_const, PeriodPair.deriv_weierstrassP, PeriodPair.derivWeierstrassP_neg,
      derivWeierstrassP_varpi_div_two_add_two_I]
  have hne : (-(2 * (1 - I)) : ℂ) ≠ 0 := by
    intro h3; have := congrArg Complex.re h3; simp at this
  have hK4 := meromorphicOrderAt_div_sub_nonneg (g := fun _ => (1 : ℂ)) (z₀ := -z₁)
    analyticAt_const hφa hφ0 (by rw [hφd]; exact hne)
  rw [hφd] at hK4
  have hA : 0 ≤ meromorphicOrderAt
      (fun z => 1 / φ z - 1 / (-(2 * (1 - I))) / (z - -z₁)) (-z₁) := hK4
  have hAm : MeromorphicAt (fun z => 1 / φ z - 1 / (-(2 * (1 - I))) / (z - -z₁)) (-z₁) :=
    ((MeromorphicAt.const 1 _).div hφa.meromorphicAt).sub
      ((MeromorphicAt.const _ _).div ((analyticAt_id.sub analyticAt_const).meromorphicAt))
  have hC := order_cotZ_pole u₁ (-z₁) (by ring)
  have hCm : MeromorphicAt (fun z : ℂ => cotZ (z / varpi + u₁) - varpi / (z + varpi * u₁)) (-z₁) :=
    (meromorphicAt_cotZ_plus _ _).sub ((MeromorphicAt.const _ _).div
      ((analyticAt_id.add analyticAt_const).meromorphicAt))
  have hB := analyticAt_cotZ_minus (z := -z₁) (by
    intro h
    apply two_z1_notMem
    have := squareLattice.lattice.neg_mem h
    convert this using 1; ring)
  have key := ord_comb_nonneg (w := -z₁) ((1 + I) / (4 * varpi)) hAm hB.meromorphicAt hCm hA
    hB.meromorphicOrderAt_nonneg hC
  have hG : Gk6 = fun z => (1 / φ z - 1 / (-(2 * (1 - I))) / (z - -z₁)) -
      (1 + I) / (4 * varpi) * cotZ (z / varpi - u₁) +
        (1 + I) / (4 * varpi) * (cotZ (z / varpi + u₁) - varpi / (z + varpi * u₁)) := by
    funext z
    have hr : 1 / (-(2 * (1 - I)) : ℂ) = -((1 + I) / (4 * varpi) * varpi) := by
      rw [c1_mul, one_div, one_div, inv_neg]
    simp only [Gk6, hφ]
    rw [hr]
    ring
  rw [hG]; exact key

theorem order_Gk6_nonneg (z : ℂ) : 0 ≤ meromorphicOrderAt Gk6 z := by
  by_cases hz : z ∈ squareLattice.lattice
  · rw [order_Gk6_shift (w := 0) (by simpa using hz)]
    exact order_Gk6_zero
  by_cases hP : ℘[squareLattice] z = I
  · rcases mem_of_eq_I hz hP with h | h
    · rw [order_Gk6_shift (w := z₁) h]; exact order_Gk6_z1
    · rw [order_Gk6_shift (w := -z₁) (by rwa [sub_neg_eq_add])]; exact order_Gk6_neg_z1
  · exact (analyticAt_Gk6 hz hP).meromorphicOrderAt_nonneg

/-- Roadmap K6: `1/(℘ z − i) = c₁ (cotZ(z/ϖ − u₁) − cotZ(z/ϖ + u₁)) + C` off `Λ ∪ (±z₁ + Λ)`,
with `c₁ = (1+i)/(4ϖ)`, `u₁ = 1/(2+2i)`, `z₁ = ϖ u₁`. -/
theorem exists_inv_weierstrassP_sub_I_eq :
    ∃ C : ℂ, ∀ z : ℂ, z ∉ squareLattice.lattice → z - varpi / (2 + 2 * I) ∉ squareLattice.lattice →
      z + varpi / (2 + 2 * I) ∉ squareLattice.lattice →
      1 / (℘[squareLattice] z - I) =
        (1 + I) / (4 * varpi) *
          (cotZ (z / varpi - 1 / (2 + 2 * I)) - cotZ (z / varpi + 1 / (2 + 2 * I))) + C := by
  obtain ⟨c, hc⟩ := exists_eq_const_of_periodic squareLattice meromorphic_Gk6
    (fun z l hl => Gk6_add_lattice z hl) order_Gk6_nonneg
  refine ⟨c, fun z hz h1 h2 => ?_⟩
  have hP : ℘[squareLattice] z ≠ I := fun h =>
    (mem_of_eq_I hz h).elim (fun h' => h1 h') (fun h' => h2 h')
  have := hc z (analyticAt_Gk6 hz hP)
  unfold Gk6 at this
  rw [← this]
  ring

theorem K7_aux {C : ℂ}
    (hC : ∀ z : ℂ, z ∉ squareLattice.lattice → z - varpi / (2 + 2 * I) ∉ squareLattice.lattice →
      z + varpi / (2 + 2 * I) ∉ squareLattice.lattice →
      1 / (℘[squareLattice] z - I) =
        (1 + I) / (4 * varpi) *
          (cotZ (z / varpi - 1 / (2 + 2 * I)) - cotZ (z / varpi + 1 / (2 + 2 * I))) + C) :
    (C / ((1 + I) / (4 * varpi))).re = varpi ∧ R (1 / 4) (-1 / 4) = varpi / 2 := by
  have hv : (varpi : ℂ) ≠ 0 := varpi_ne_zero
  have h1pI : (1 + I : ℂ) ≠ 0 := one_add_I_ne_zero
  have h22 : (2 + 2 * I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h1I : (1 - I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hc1 : (1 + I) / (4 * (varpi : ℂ)) ≠ 0 := div_ne_zero one_add_I_ne_zero (mul_ne_zero (by norm_num) hv)
  have hu1 : (1 : ℂ) / (2 + 2 * I) = ((1 / 4 : ℝ) : ℂ) + ((-1 / 4 : ℝ) : ℂ) * I := by
    rw [div_eq_iff h22]; push_cast; ring_nf; simp only [I_sq]; ring
  have hz1 : (varpi : ℂ) / (2 + 2 * I) = ((1 / 4 : ℝ) : ℂ) * varpi + ((-1 / 4 : ℝ) : ℂ) * (varpi * I) := by
    rw [div_eq_iff h22]; push_cast; ring_nf; simp only [I_sq]; ring
  -- general reduction
  have key : ∀ z : ℂ, ∀ A B : ℂ, z ∉ squareLattice.lattice →
      z - varpi / (2 + 2 * I) ∉ squareLattice.lattice →
      z + varpi / (2 + 2 * I) ∉ squareLattice.lattice →
      z / varpi - 1 / (2 + 2 * I) = A → z / varpi + 1 / (2 + 2 * I) = B →
      C / ((1 + I) / (4 * varpi)) =
        1 / (℘[squareLattice] z - I) / ((1 + I) / (4 * varpi)) - (cotZ A - cotZ B) := by
    intro z A B h0 h1 h2 hA hB
    have := hC z h0 h1 h2
    rw [hA, hB] at this
    have hC' : C = 1 / (℘[squareLattice] z - I) - (1 + I) / (4 * varpi) * (cotZ A - cotZ B) := by
      rw [this]; ring
    rw [hC', sub_div, mul_div_cancel_left₀ _ hc1]
  have hres : ∀ a b : ℝ, (cotZ ((a : ℂ) + b * I)).re = R a b := fun a b => (R_eq a b).symm
  have hRa : R (1 / 4) (1 / 4) = R (1 / 4) (-1 / 4) := by
    rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring, R_neg_right]
  have hRb : R (3 / 4) (-1 / 4) = - R (1 / 4) (-1 / 4) := by
    have h1 := R_neg_neg (1 / 4) (1 / 4)
    have h2 := R_add_one_left (-(1 / 4)) (-(1 / 4))
    have h3 : R (-(1 / 4) + 1) (-(1 / 4)) = R (3 / 4) (-1 / 4) := by congr 1 <;> norm_num
    rw [h3] at h2
    linarith
  have hR0 : R (1 / 2) 0 = 0 := by
    have h1 := R_neg_neg (1 / 2) 0
    have h2 := R_add_one_left (-(1 / 2)) 0
    rw [show (-(1 / 2) + 1 : ℝ) = 1 / 2 by ring] at h2
    rw [neg_zero] at h1
    linarith
  have hR1 : R 0 (1 / 2) = 0 := by
    have h1 := R_neg_neg 0 (1 / 2)
    have h2 := R_neg_right 0 (1 / 2)
    rw [neg_zero] at h1
    linarith
  have hnm : ∀ (z : ℂ) (a b : ℝ), ((∀ m : ℤ, a ≠ m) ∨ (∀ n : ℤ, b ≠ n)) →
      z = (a : ℂ) * varpi + b * (varpi * I) → z ∉ squareLattice.lattice :=
    fun z a b h hz => hz ▸ coords_notMem h
  have q2 : ∀ m : ℤ, (1 / 2 : ℝ) ≠ m := not_int_of_half ⟨0, Or.inl (by simp)⟩
  have q4 : ∀ m : ℤ, (1 / 4 : ℝ) ≠ m := not_int_of_half ⟨0, Or.inr (Or.inl (by simp))⟩
  have q34 : ∀ m : ℤ, (3 / 4 : ℝ) ≠ m := not_int_of_half ⟨0, Or.inr (Or.inr (by simp))⟩
  have nq2 : ∀ m : ℤ, (-1 / 2 : ℝ) ≠ m := not_int_of_half ⟨-1, Or.inl (by norm_num)⟩
  -- first evaluation
  have e1 := key (varpi / 2) (((1 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * I)
    (((3 / 4 : ℝ) : ℂ) + ((-1 / 4 : ℝ) : ℂ) * I)
    (hnm _ (1 / 2) 0 (Or.inl q2) (by push_cast; ring))
    (hnm _ (1 / 4) (1 / 4) (Or.inl q4) (by rw [hz1]; push_cast; ring))
    (hnm _ (3 / 4) (-1 / 4) (Or.inl q34) (by rw [hz1]; push_cast; ring))
    (by rw [hu1]; field_simp; push_cast; ring)
    (by rw [hu1]; field_simp; push_cast; ring)
  rw [weierstrassP_half] at e1
  have hval1 : 1 / ((1 : ℂ) - I) / ((1 + I) / (4 * varpi)) = ((2 * varpi : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring_nf; simp only [I_sq]; ring
  rw [hval1] at e1
  have r1 : (C / ((1 + I) / (4 * varpi))).re =
      2 * varpi - (R (1 / 4) (1 / 4) - R (3 / 4) (-1 / 4)) := by
    rw [e1, Complex.sub_re, Complex.ofReal_re, Complex.sub_re, hres, hres]
  -- second evaluation
  have hP2 : ℘[squareLattice] (varpi / (2 + 2 * I) + varpi / 2) = -I := by
    have hmem : (varpi : ℂ) ∈ squareLattice.lattice := varpi_mem_squareLattice
    have : (varpi : ℂ) / (2 + 2 * I) + varpi / 2 = I * (-(varpi / (2 + 2 * I))) + varpi := by
      field_simp; ring_nf
    rw [this, squareLattice.weierstrassP_add_coe _ ⟨_, hmem⟩, weierstrassP_I_mul,
      PeriodPair.weierstrassP_neg, weierstrassP_div_two_add_two_I]
  have e2 := key (varpi / (2 + 2 * I) + varpi / 2) (((1 / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I)
    (((1 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) * I)
    (hnm _ (3 / 4) (-1 / 4) (Or.inl q34) (by rw [hz1]; push_cast; ring))
    (hnm _ (1 / 2) 0 (Or.inl q2) (by rw [hz1]; push_cast; ring))
    (hnm _ 1 (-1 / 2) (Or.inr nq2) (by rw [hz1]; push_cast; ring))
    (by rw [hu1]; field_simp; push_cast; ring_nf; simp only [I_sq]; ring)
    (by rw [hu1]; field_simp; push_cast; ring_nf; simp only [I_sq]; ring)
  rw [hP2] at e2
  have hval2 : 1 / (-I - I : ℂ) / ((1 + I) / (4 * varpi)) = ((varpi : ℝ) : ℂ) * (1 + I) := by
    field_simp
    ring_nf; simp only [I_sq, I_pow_three]; ring
  rw [hval2] at e2
  have r2 : (C / ((1 + I) / (4 * varpi))).re = varpi - (R (1 / 2) 0 - R 1 (-1 / 2)) := by
    rw [e2, Complex.sub_re, Complex.mul_re, Complex.sub_re, hres, hres]
    simp
  have hR3 : R 1 (-1 / 2) = 0 := by
    have h1 := R_add_one_left 0 (-1 / 2)
    have h2 := R_neg_right 0 (1 / 2)
    rw [zero_add] at h1
    rw [h1, show (-1 / 2 : ℝ) = -(1 / 2) by ring, h2, hR1]
  constructor
  · linarith
  · linarith

/-- Roadmap K7: for any constant `C` as in K6, `Re (C / c₁) = ϖ` (`c₁ = (1+i)/(4ϖ)`). -/
theorem re_const_div_eq {C : ℂ}
    (hC : ∀ z : ℂ, z ∉ squareLattice.lattice → z - varpi / (2 + 2 * I) ∉ squareLattice.lattice →
      z + varpi / (2 + 2 * I) ∉ squareLattice.lattice →
      1 / (℘[squareLattice] z - I) =
        (1 + I) / (4 * varpi) *
          (cotZ (z / varpi - 1 / (2 + 2 * I)) - cotZ (z / varpi + 1 / (2 + 2 * I))) + C) :
    (C / ((1 + I) / (4 * varpi))).re = varpi :=
  (K7_aux hC).1

/-- Roadmap K7: `R(1/4, −1/4) = ϖ/2`. -/
theorem R_quarter : R (1 / 4) (-1 / 4) = varpi / 2 := by
  obtain ⟨C, hC⟩ := exists_inv_weierstrassP_sub_I_eq
  exact (K7_aux hC).2

/-- Roadmap K8: `A p` is purely imaginary, `conj (A p) = −A p`. -/
theorem conj_A (p : ℕ) [NeZero p] : starRingEnd ℂ (A p) = -A p := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have key : ∀ c : ZMod p, ∃ k : ℤ, ((-c).val : ℂ) = -(c.val : ℂ) + k * p ∧ (k = 0 ∨ k = 1) := by
    intro c
    by_cases h : c = 0
    · exact ⟨0, by simp [h], Or.inl rfl⟩
    · refine ⟨1, ?_, Or.inr rfl⟩
      rw [ZMod.neg_val, ite_eq_right_iff.2 (fun h' => absurd h' h), Nat.cast_sub (ZMod.val_lt _).le]
      push_cast; ring
  have hx : ∀ β : ZMod p × ZMod p,
      x p (-β.2, -β.1) = -starRingEnd ℂ (x p β) := by
    intro β
    obtain ⟨k, hk, hk01⟩ := key β.2
    obtain ⟨l, hl, hl01⟩ := key β.1
    have hmem : ((k * varpi + l * (varpi * I) : ℂ)) ∈ squareLattice.lattice := by
      refine PeriodPair.mem_lattice.2 ⟨k, l, ?_⟩
      simp [squareLattice_ω₁, squareLattice_ω₂]
    have hz : ((((-β.2, -β.1) : ZMod p × ZMod p).1.val + ((-β.2, -β.1) : ZMod p × ZMod p).2.val * I)
          * varpi / p : ℂ)
        = -(I * (starRingEnd ℂ) ((β.1.val + β.2.val * I) * varpi / p))
          + ((k * varpi + l * (varpi * I) : ℂ) : ℂ) := by
      simp only [map_div₀, map_mul, map_add, conj_ofReal, conj_I, map_natCast]
      rw [hk, hl]
      field_simp
      ring_nf
      simp only [I_sq]
      ring
    rw [x_eq, hz, squareLattice.weierstrassP_add_coe _ ⟨_, hmem⟩]
    rw [PeriodPair.weierstrassP_neg, weierstrassP_I_mul, weierstrassP_conj, x_eq]
  have hσ : ∀ β ∈ squares p, ((-β.2, -β.1) : ZMod p × ZMod p) ∈ squares p := by
    intro β h
    exact neg_swap_mem_squares h
  rw [A_eq_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun β _ => ((-β.2, -β.1) : ZMod p × ZMod p)) hσ ?_ ?_ ?_
  · intro a _ b _ h
    simp only [Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.2 h.1
  · intro b hb
    refine ⟨(-b.2, -b.1), hσ b hb, ?_⟩
    simp
  · intro β _
    rw [hx]
    simp only [map_div₀, map_one, map_sub, conj_I]
    rw [one_div, one_div, show (-starRingEnd ℂ (x p β) - I) = -(starRingEnd ℂ (x p β) - -I) by ring,
      inv_neg, neg_neg]

theorem R_add_int_left (x y : ℝ) (n : ℤ) : R (x + n) y = R x y := by
  have h : Function.Periodic (fun x => R x y) 1 := fun x => R_add_one_left x y
  simpa using (h.int_mul n) x

theorem R_add_int_right (x y : ℝ) (n : ℤ) : R x (y + n) = R x y := by
  have h : Function.Periodic (fun y => R x y) 1 := fun y => R_add_one_right x y
  simpa using (h.int_mul n) y

/-- Roadmap K9 (corollary): for `p ≡ 3 (mod 4)` prime,
`∑_{β ≠ 0} R(a/p − 1/4, b/p + 1/4) = (p+1)ϖ/2`, where `β = (a, b)` with `a = β.1.val`, `b = β.2.val`. -/
theorem sum_R_ne_zero (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ∑ β ∈ (Finset.univ : Finset (ZMod p × ZMod p)).erase 0,
        R ((β.1.val : ℝ) / p - 1 / 4) ((β.2.val : ℝ) / p + 1 / 4) =
      (p + 1) * varpi / 2 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p = 4 * k + 3 := ⟨p / 4, by omega⟩
  have hdist := sum_R_distribution hp0 (-1 / 4) (1 / 4) (by
    intro m h
    rw [hk] at h
    have h1 : (((4 * k + 3 : ℤ)) : ℝ) = ((4 * m : ℤ) : ℝ) := by push_cast at h ⊢; linarith
    have h2 : (4 * k + 3 : ℤ) = 4 * m := Int.cast_injective h1
    omega)
  have hR : R ((p : ℝ) * (-1 / 4)) ((p : ℝ) * (1 / 4)) = varpi / 2 := by
    have e1 : (p : ℝ) * (-1 / 4) = 1 / 4 + ((-((k : ℤ) + 1) : ℤ) : ℝ) := by
      rw [hk]; push_cast; ring
    have e2 : (p : ℝ) * (1 / 4) = -1 / 4 + ((((k : ℤ) + 1) : ℤ) : ℝ) := by
      rw [hk]; push_cast; ring
    rw [e1, e2, R_add_int_left, R_add_int_right, R_quarter]
  rw [hR] at hdist
  -- reindex the sum over `ZMod p × ZMod p`
  have hsum : ∑ β : ZMod p × ZMod p,
      R ((β.1.val : ℝ) / p - 1 / 4) ((β.2.val : ℝ) / p + 1 / 4) =
      ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range p, R (-1 / 4 + a / p) (1 / 4 + b / p) := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun β => (β.1.val, β.2.val))
      (fun ab => ((ab.1 : ZMod p), (ab.2 : ZMod p))) ?_ ?_ ?_ ?_ ?_
    · intro β _
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨ZMod.val_lt _, ZMod.val_lt _⟩
    · intro ab _
      simp
    · intro β _
      simp
    · intro ab hab
      simp only [Finset.mem_product, Finset.mem_range] at hab
      simp [ZMod.val_natCast_of_lt hab.1, ZMod.val_natCast_of_lt hab.2]
    · intro β _
      congr 1 <;> ring
  have h0 : (0 : ZMod p × ZMod p) ∈ (Finset.univ : Finset (ZMod p × ZMod p)) := Finset.mem_univ _
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun β : ZMod p × ZMod p => R ((β.1.val : ℝ) / p - 1 / 4) ((β.2.val : ℝ) / p + 1 / 4)) h0
  have hz : R (((0 : ZMod p × ZMod p).1.val : ℝ) / p - 1 / 4)
      (((0 : ZMod p × ZMod p).2.val : ℝ) / p + 1 / 4) = -(varpi / 2) := by
    simp only [Prod.fst_zero, Prod.snd_zero, ZMod.val_zero, Nat.cast_zero, zero_div, zero_sub,
      zero_add]
    have := R_neg_neg (1 / 4) (-1 / 4)
    rw [R_quarter] at this
    rw [show (-(1 / 4) : ℝ) = -1 / 4 by ring, show (-(-1 / 4) : ℝ) = 1 / 4 by ring] at this
    rw [show (-(1 / 4) : ℝ) = -1 / 4 by ring]
    exact this
  rw [hsum, hdist, hz] at hsplit
  linarith

end WeakBSD32a.TwistCentralValue
