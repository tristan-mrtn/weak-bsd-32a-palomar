/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
module

public import Mathlib
public import WeakBSD32a.SquareLattice
public import WeakBSD32a.EllipticLiouville

public section

/-!
# The identity (Q) for `℘` on the square lattice

Docs/twist-central-value.md §5quater, roadmap T4a–T4e.
-/

open Complex Filter Topology
open scoped PeriodPair

namespace WeakBSD32a.TwistCentralValue


/-- Order bookkeeping: a pole of order at most `n` times a zero of order at least `n`. -/
theorem meromorphicOrderAt_mul_analytic_nonneg {f g : ℂ → ℂ} {x : ℂ} {n : ℕ}
    (hf : MeromorphicAt f x) (hfo : ((-(n : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f x)
    (hg : AnalyticAt ℂ g x) (hgo : (n : ℕ∞) ≤ analyticOrderAt g x) :
    0 ≤ meromorphicOrderAt (f * g) x := by
  rw [meromorphicOrderAt_mul hf hg.meromorphicAt, hg.meromorphicOrderAt_eq]
  generalize meromorphicOrderAt f x = a at hfo
  generalize analyticOrderAt g x = m at hgo
  induction a using WithTop.recTopCoe with
  | top => simp
  | coe a =>
    induction m using ENat.recTopCoe with
    | top => simp
    | coe m =>
      have h1 : -(n : ℤ) ≤ a := by exact_mod_cast hfo
      have h2 : n ≤ m := by exact_mod_cast hgo
      have : (0 : ℤ) ≤ a + m := by omega
      simpa using (by exact_mod_cast this : ((0 : ℤ) : WithTop ℤ) ≤ ((a + m : ℤ) : WithTop ℤ))

/-- `f - g` has nonnegative order if `f` and `g` do. -/
theorem meromorphicOrderAt_sub_nonneg {f g : ℂ → ℂ} {x : ℂ}
    (hf : MeromorphicAt f x) (hg : MeromorphicAt g x) (hfo : 0 ≤ meromorphicOrderAt f x)
    (hgo : 0 ≤ meromorphicOrderAt g x) : 0 ≤ meromorphicOrderAt (fun u => f u - g u) x := by
  have h := meromorphicOrderAt_add hf hg.neg
  rw [← meromorphicOrderAt_neg (f := g)] at h
  have h2 : (fun u => f u - g u) = f + -g := by funext u; simp [sub_eq_add_neg]
  rw [h2]
  exact le_trans (le_min hfo (by simpa using hgo)) h

/-- Pole bound for a shifted `℘`: order `≥ -2`, and `≥ 0` off the lattice. -/
theorem order_weierstrassP_shift (s T u₀ : ℂ) :
    (((-2 : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt (fun u => ℘[squareLattice] (u + s) - T) u₀ ∧
    (u₀ + s ∉ squareLattice.lattice →
      0 ≤ meromorphicOrderAt (fun u => ℘[squareLattice] (u + s) - T) u₀) := by
  have hm : MeromorphicAt (fun u => ℘[squareLattice] (u + s)) u₀ :=
    meromorphicAt_comp_add_const_iff_meromorphicAt.2
      (squareLattice.meromorphic_weierstrassP (u₀ + s))
  have hcomp : meromorphicOrderAt (fun u => ℘[squareLattice] (u + s)) u₀ =
      meromorphicOrderAt ℘[squareLattice] (u₀ + s) :=
    meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (f := ℘[squareLattice]) (c := s)
  have hconst : 0 ≤ meromorphicOrderAt (fun _ : ℂ => -T) u₀ :=
    (analyticAt_const (v := -T)).meromorphicOrderAt_nonneg
  have hadd := meromorphicOrderAt_add hm (MeromorphicAt.const (-T) u₀)
  have hfun : (fun u => ℘[squareLattice] (u + s) - T) =
      (fun u => ℘[squareLattice] (u + s)) + fun _ => -T := by
    funext u; simp [sub_eq_add_neg]
  rw [hfun]
  constructor
  · refine le_trans (le_min ?_ ?_) hadd
    · by_cases h : u₀ + s ∈ squareLattice.lattice
      · rw [hcomp, squareLattice.order_weierstrassP _ h]; norm_num
      · rw [hcomp]
        exact le_trans (by exact_mod_cast (by norm_num : (-2 : ℤ) ≤ 0))
          (squareLattice.analyticOnNhd_weierstrassP _ h).meromorphicOrderAt_nonneg
    · exact le_trans (by exact_mod_cast (by norm_num : (-2 : ℤ) ≤ 0)) hconst
  · intro h
    refine le_trans (le_min ?_ hconst) hadd
    rw [hcomp]
    exact (squareLattice.analyticOnNhd_weierstrassP _ h).meromorphicOrderAt_nonneg


/-- The defect `F u = (℘(u+v) − T)(℘(u−v) − T)(℘u − ℘v)² − Q(℘u, ℘v, T)` of the identity (Q). -/
noncomputable def Fq (v T u : ℂ) : ℂ :=
  (℘[squareLattice] (u + v) - T) * (℘[squareLattice] (u - v) - T) *
      (℘[squareLattice] u - ℘[squareLattice] v) ^ 2 -
    ((℘[squareLattice] u - ℘[squareLattice] v) ^ 2 * T ^ 2
      - 2 * (℘[squareLattice] u + ℘[squareLattice] v) *
          (℘[squareLattice] u * ℘[squareLattice] v - 1) * T
      + (℘[squareLattice] u * ℘[squareLattice] v + 1) ^ 2)

theorem meromorphic_Fq (v T : ℂ) : Meromorphic (Fq v T) := by
  intro x
  have h1 : MeromorphicAt (fun u => ℘[squareLattice] (u + v)) x :=
    meromorphicAt_comp_add_const_iff_meromorphicAt.2 (squareLattice.meromorphic_weierstrassP _)
  have h2 : MeromorphicAt (fun u => ℘[squareLattice] (u - v)) x := by
    have : MeromorphicAt (fun u => ℘[squareLattice] (u + -v)) x :=
      meromorphicAt_comp_add_const_iff_meromorphicAt.2 (squareLattice.meromorphic_weierstrassP _)
    simpa only [sub_eq_add_neg] using this
  have h3 : MeromorphicAt ℘[squareLattice] x := squareLattice.meromorphic_weierstrassP x
  unfold Fq
  fun_prop

theorem Fq_add_lattice (v T z : ℂ) {l : ℂ} (hl : l ∈ squareLattice.lattice) :
    Fq v T (z + l) = Fq v T z := by
  have e1 : ℘[squareLattice] (z + l + v) = ℘[squareLattice] (z + v) := by
    rw [add_right_comm]; exact squareLattice.weierstrassP_add_coe _ ⟨l, hl⟩
  have e2 : ℘[squareLattice] (z + l - v) = ℘[squareLattice] (z - v) := by
    rw [add_sub_right_comm]; exact squareLattice.weierstrassP_add_coe _ ⟨l, hl⟩
  have e3 : ℘[squareLattice] (z + l) = ℘[squareLattice] z :=
    squareLattice.weierstrassP_add_coe _ ⟨l, hl⟩
  simp only [Fq, e1, e2, e3]

/-- Case (A): `F` is analytic away from the poles. -/
theorem analyticAt_Fq {v T u₀ : ℂ} (hu : u₀ ∉ squareLattice.lattice)
    (h1 : u₀ + v ∉ squareLattice.lattice) (h2 : u₀ - v ∉ squareLattice.lattice) :
    AnalyticAt ℂ (Fq v T) u₀ := by
  have a1 : AnalyticAt ℂ (fun u => ℘[squareLattice] (u + v)) u₀ :=
    (squareLattice.analyticOnNhd_weierstrassP _ h1).comp (f := fun u => u + v) (by fun_prop)
  have a2 : AnalyticAt ℂ (fun u => ℘[squareLattice] (u - v)) u₀ :=
    (squareLattice.analyticOnNhd_weierstrassP _ h2).comp (f := fun u => u - v) (by fun_prop)
  have a3 : AnalyticAt ℂ ℘[squareLattice] u₀ := squareLattice.analyticOnNhd_weierstrassP _ hu
  have a4 : AnalyticAt ℂ (fun _ : ℂ => ℘[squareLattice] v) u₀ := analyticAt_const
  unfold Fq
  fun_prop

/-- Bookkeeping for cases (B): a pole of order `≤ n` of the first factors against a zero of
order `≥ n` of `(℘u − ℘v)²` at a point off the lattice. -/
theorem order_Fq_of_pole {v T u₀ : ℂ} {n : ℕ} (hu : u₀ ∉ squareLattice.lattice)
    (hM : ((-(n : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt
      (fun u => (℘[squareLattice] (u + v) - T) * (℘[squareLattice] (u - v) - T)) u₀)
    (hG : (n : ℕ∞) ≤ analyticOrderAt (fun u => (℘[squareLattice] u - ℘[squareLattice] v) ^ 2) u₀) :
    0 ≤ meromorphicOrderAt (Fq v T) u₀ := by
  have a3 : AnalyticAt ℂ ℘[squareLattice] u₀ := squareLattice.analyticOnNhd_weierstrassP _ hu
  have a4 : AnalyticAt ℂ (fun _ : ℂ => ℘[squareLattice] v) u₀ := analyticAt_const
  have hGa : AnalyticAt ℂ (fun u => (℘[squareLattice] u - ℘[squareLattice] v) ^ 2) u₀ := by
    fun_prop
  have hYa : AnalyticAt ℂ (fun u => (℘[squareLattice] u - ℘[squareLattice] v) ^ 2 * T ^ 2
      - 2 * (℘[squareLattice] u + ℘[squareLattice] v) *
          (℘[squareLattice] u * ℘[squareLattice] v - 1) * T
      + (℘[squareLattice] u * ℘[squareLattice] v + 1) ^ 2) u₀ := by fun_prop
  have h1 : MeromorphicAt (fun u => ℘[squareLattice] (u + v)) u₀ :=
    meromorphicAt_comp_add_const_iff_meromorphicAt.2 (squareLattice.meromorphic_weierstrassP _)
  have h2 : MeromorphicAt (fun u => ℘[squareLattice] (u - v)) u₀ := by
    have : MeromorphicAt (fun u => ℘[squareLattice] (u + -v)) u₀ :=
      meromorphicAt_comp_add_const_iff_meromorphicAt.2 (squareLattice.meromorphic_weierstrassP _)
    simpa only [sub_eq_add_neg] using this
  have hMm : MeromorphicAt
      (fun u => (℘[squareLattice] (u + v) - T) * (℘[squareLattice] (u - v) - T)) u₀ := by
    fun_prop
  have := meromorphicOrderAt_mul_analytic_nonneg hMm hM hGa hG
  have hfun : Fq v T = fun u =>
      ((fun u => (℘[squareLattice] (u + v) - T) * (℘[squareLattice] (u - v) - T)) *
        (fun u => (℘[squareLattice] u - ℘[squareLattice] v) ^ 2)) u - 
      ((℘[squareLattice] u - ℘[squareLattice] v) ^ 2 * T ^ 2
      - 2 * (℘[squareLattice] u + ℘[squareLattice] v) *
          (℘[squareLattice] u * ℘[squareLattice] v - 1) * T
      + (℘[squareLattice] u * ℘[squareLattice] v + 1) ^ 2) := by
    funext u; simp [Fq]
  rw [hfun]
  exact meromorphicOrderAt_sub_nonneg (hMm.mul hGa.meromorphicAt) hYa.meromorphicAt this
    hYa.meromorphicOrderAt_nonneg


/-- Case (B): `u₀ ∉ Λ` with `u₀ + v ∈ Λ` or `u₀ - v ∈ Λ`. -/
theorem order_Fq_nonneg_B {v : ℂ} (T : ℂ) {u₀ : ℂ} (hu : u₀ ∉ squareLattice.lattice)
    (h : u₀ + v ∈ squareLattice.lattice ∨ u₀ - v ∈ squareLattice.lattice) :
    0 ≤ meromorphicOrderAt (Fq v T) u₀ := by
  have a3 : AnalyticAt ℂ ℘[squareLattice] u₀ := squareLattice.analyticOnNhd_weierstrassP _ hu
  have hga : AnalyticAt ℂ (fun u => ℘[squareLattice] u - ℘[squareLattice] v) u₀ := by fun_prop
  have hg0 : ℘[squareLattice] u₀ = ℘[squareLattice] v := by
    rcases h with h | h
    · have : u₀ = -v + (u₀ + v) := by ring
      rw [this, squareLattice.weierstrassP_add_coe (-v) ⟨_, h⟩, squareLattice.weierstrassP_neg]
    · have : u₀ = v + (u₀ - v) := by ring
      rw [this, squareLattice.weierstrassP_add_coe v ⟨_, h⟩]
  have hGa : AnalyticAt ℂ (fun u => (℘[squareLattice] u - ℘[squareLattice] v) ^ 2) u₀ := by
    fun_prop
  have hg1 : (1 : ℕ∞) ≤ analyticOrderAt (fun u => ℘[squareLattice] u - ℘[squareLattice] v) u₀ := by
    have := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := 1) hga).2 (by
      intro i hi
      obtain rfl : i = 0 := by omega
      simp [hg0])
    exact_mod_cast this
  have hpow : ∀ m : ℕ, (m : ℕ∞) ≤
      analyticOrderAt (fun u => ℘[squareLattice] u - ℘[squareLattice] v) u₀ →
      ((2 * m : ℕ) : ℕ∞) ≤
        analyticOrderAt (fun u => (℘[squareLattice] u - ℘[squareLattice] v) ^ 2) u₀ := by
    intro m hm
    have := analyticOrderAt_pow hga 2
    have e : (fun u => (℘[squareLattice] u - ℘[squareLattice] v) ^ 2) =
        (fun u => ℘[squareLattice] u - ℘[squareLattice] v) ^ 2 := by funext u; simp
    rw [e, this, nsmul_eq_mul]
    push_cast
    gcongr
  have m1 := order_weierstrassP_shift v T u₀
  have m2 := order_weierstrassP_shift (-v) T u₀
  have e2 : (fun u => ℘[squareLattice] (u + -v) - T) = fun u => ℘[squareLattice] (u - v) - T := by
    funext u; simp [sub_eq_add_neg]
  rw [e2] at m2
  have hAm : MeromorphicAt (fun u => ℘[squareLattice] (u + v) - T) u₀ := by
    refine MeromorphicAt.sub ?_ (MeromorphicAt.const _ _)
    exact meromorphicAt_comp_add_const_iff_meromorphicAt.2 (squareLattice.meromorphic_weierstrassP _)
  have hBm : MeromorphicAt (fun u => ℘[squareLattice] (u - v) - T) u₀ := by
    refine MeromorphicAt.sub ?_ (MeromorphicAt.const _ _)
    have : MeromorphicAt (fun u => ℘[squareLattice] (u + -v)) u₀ :=
      meromorphicAt_comp_add_const_iff_meromorphicAt.2 (squareLattice.meromorphic_weierstrassP _)
    simpa only [sub_eq_add_neg] using this
  have hMo : meromorphicOrderAt
      (fun u => (℘[squareLattice] (u + v) - T) * (℘[squareLattice] (u - v) - T)) u₀ =
      meromorphicOrderAt (fun u => ℘[squareLattice] (u + v) - T) u₀ +
        meromorphicOrderAt (fun u => ℘[squareLattice] (u - v) - T) u₀ :=
    meromorphicOrderAt_mul hAm hBm
  by_cases hb : u₀ + v ∈ squareLattice.lattice ∧ u₀ - v ∈ squareLattice.lattice
  · -- both poles: `2v ∈ Λ`, `℘'(v) = 0`
    obtain ⟨hb1, hb2⟩ := hb
    have hd : ℘'[squareLattice] v = 0 := by
      have e : v = -v + ((u₀ + v) - (u₀ - v)) := by ring
      have := squareLattice.derivWeierstrassP_add_coe (-v)
        ⟨_, squareLattice.lattice.sub_mem hb1 hb2⟩
      rw [← e, squareLattice.derivWeierstrassP_neg] at this
      linear_combination (1 / 2 : ℂ) * this
    have hd0 : ℘'[squareLattice] u₀ = 0 := by
      have : u₀ = v + (u₀ - v) := by ring
      rw [this, squareLattice.derivWeierstrassP_add_coe v ⟨_, hb2⟩, hd]
    have hg2 : (2 : ℕ∞) ≤ analyticOrderAt (fun u => ℘[squareLattice] u - ℘[squareLattice] v) u₀ := by
      have := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := 2) hga).2 (by
        intro i hi
        interval_cases i
        · simp [hg0]
        · simp [iteratedDeriv_one, deriv_sub_const, hd0])
      exact_mod_cast this
    refine order_Fq_of_pole (n := 4) hu ?_ (by simpa using hpow 2 hg2)
    rw [hMo]
    have := add_le_add m1.1 m2.1
    refine le_trans ?_ this
    exact_mod_cast (by norm_num : (-((4 : ℕ) : ℤ)) ≤ -2 + -2)
  · have hG := hpow 1 hg1
    refine order_Fq_of_pole (n := 2) hu ?_ (by simpa using hG)
    rw [hMo]
    by_cases h1 : u₀ + v ∈ squareLattice.lattice
    · have h2 : u₀ - v ∉ squareLattice.lattice := fun h2 => hb ⟨h1, h2⟩
      have := add_le_add m1.1 (m2.2 (by simpa [sub_eq_add_neg] using h2))
      refine le_trans ?_ this
      norm_num
    · have := add_le_add (m1.2 h1) m2.1
      refine le_trans ?_ this
      norm_num


/-- The second derivative at `0` of `M u = (℘(u+v) − T)(℘(u−v) − T)`. -/
theorem iteratedDeriv_two_M {v : ℂ} (hv : v ∉ squareLattice.lattice) (T : ℂ) :
    iteratedDeriv 2 (fun u => (℘[squareLattice] (u + v) - T) * (℘[squareLattice] (u - v) - T)) 0 =
      2 * (℘[squareLattice] v - T) * (6 * ℘[squareLattice] v ^ 2 - 2) -
        2 * ℘'[squareLattice] v ^ 2 := by
  have hP : ∀ w, w ∉ squareLattice.lattice → HasDerivAt ℘[squareLattice] (℘'[squareLattice] w) w :=
    fun w hw => by
      have := ((squareLattice.analyticOnNhd_weierstrassP w hw).differentiableAt).hasDerivAt
      rwa [PeriodPair.deriv_weierstrassP] at this
  have hD : ∀ w, w ∉ squareLattice.lattice →
      HasDerivAt ℘'[squareLattice] (deriv ℘'[squareLattice] w) w := fun w hw =>
    ((squareLattice.analyticOnNhd_derivWeierstrassP w hw).differentiableAt).hasDerivAt
  set M' : ℂ → ℂ := fun u => ℘'[squareLattice] (u + v) * (℘[squareLattice] (u - v) - T) +
    (℘[squareLattice] (u + v) - T) * ℘'[squareLattice] (u - v) with hM'
  have hU : ∀ᶠ u in 𝓝 (0 : ℂ), u + v ∉ squareLattice.lattice ∧ u - v ∉ squareLattice.lattice := by
    have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), u + v ∉ squareLattice.lattice := by
      have hc : ContinuousAt (fun u : ℂ => u + v) 0 := by fun_prop
      exact hc.eventually (squareLattice.isClosed_lattice.isOpen_compl.mem_nhds (by simpa using hv))
    have h2 : ∀ᶠ u in 𝓝 (0 : ℂ), u - v ∉ squareLattice.lattice := by
      have hc : ContinuousAt (fun u : ℂ => u - v) 0 := by fun_prop
      refine hc.eventually (squareLattice.isClosed_lattice.isOpen_compl.mem_nhds ?_)
      intro h
      apply hv
      have := squareLattice.lattice.neg_mem (by simpa using h)
      simpa using this
    exact h1.and h2
  have hderiv : deriv (fun u => (℘[squareLattice] (u + v) - T) * (℘[squareLattice] (u - v) - T)) =ᶠ[𝓝 0] M' := by
    filter_upwards [hU] with u ⟨h1, h2⟩
    have ha : HasDerivAt (fun u => ℘[squareLattice] (u + v) - T) (℘'[squareLattice] (u + v)) u :=
      ((hP _ h1).comp_add_const u v).sub_const T
    have hb : HasDerivAt (fun u => ℘[squareLattice] (u - v) - T) (℘'[squareLattice] (u - v)) u :=
      ((hP _ h2).comp_sub_const u v).sub_const T
    exact (ha.mul hb).deriv
  have hv' : -v ∉ squareLattice.lattice := fun h => hv (by simpa using squareLattice.lattice.neg_mem h)
  have d1 : HasDerivAt (fun u => ℘'[squareLattice] (u + v)) (deriv ℘'[squareLattice] v) 0 := by
    have := (hD (0 + v) (by simpa using hv)).comp_add_const 0 v
    simpa using this
  have d2 : HasDerivAt (fun u => ℘'[squareLattice] (u - v)) (deriv ℘'[squareLattice] (-v)) 0 := by
    have := (hD (0 - v) (by simpa using hv')).comp_sub_const 0 v
    simpa using this
  have e1 : HasDerivAt (fun u => ℘[squareLattice] (u + v) - T) (℘'[squareLattice] v) 0 := by
    have := ((hP (0 + v) (by simpa using hv)).comp_add_const 0 v).sub_const T
    simpa using this
  have e2 : HasDerivAt (fun u => ℘[squareLattice] (u - v) - T) (℘'[squareLattice] (-v)) 0 := by
    have := ((hP (0 - v) (by simpa using hv')).comp_sub_const 0 v).sub_const T
    simpa using this
  have h3 := ((d1.mul e2).add (e1.mul d2)).deriv
  have hL3 := deriv_derivWeierstrassP squareLattice hv
  have hL3' := deriv_derivWeierstrassP squareLattice hv'
  rw [g₂_squareLattice] at hL3 hL3'
  have : iteratedDeriv 2 (fun u => (℘[squareLattice] (u + v) - T) * (℘[squareLattice] (u - v) - T)) 0
      = deriv M' 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hderiv.deriv_eq
  rw [this]
  have h4 : deriv M' 0 = _ := h3
  rw [h4, hL3, hL3', squareLattice.weierstrassP_neg, squareLattice.derivWeierstrassP_neg]
  simp only [zero_add, zero_sub, squareLattice.weierstrassP_neg, squareLattice.derivWeierstrassP_neg]
  ring


/-- Case (C) at the origin, via L4. -/
theorem order_Fq_nonneg_zero {v : ℂ} (hv : v ∉ squareLattice.lattice) (T : ℂ) :
    0 ≤ meromorphicOrderAt (Fq v T) 0 := by
  set b : ℂ := ℘[squareLattice] v with hb
  set M : ℂ → ℂ := fun u => (℘[squareLattice] (u + v) - T) * (℘[squareLattice] (u - v) - T)
    with hM
  have hv' : -v ∉ squareLattice.lattice := fun h => hv (by simpa using squareLattice.lattice.neg_mem h)
  have hMa : AnalyticAt ℂ M 0 := by
    have a1 : AnalyticAt ℂ (fun u => ℘[squareLattice] (u + v)) 0 :=
      (squareLattice.analyticOnNhd_weierstrassP (0 + v) (by simpa using hv)).comp
        (f := fun u => u + v) (by fun_prop)
    have a2 : AnalyticAt ℂ (fun u => ℘[squareLattice] (u - v)) 0 :=
      (squareLattice.analyticOnNhd_weierstrassP (0 - v) (by simpa using hv')).comp
        (f := fun u => u - v) (by fun_prop)
    simp only [hM]
    fun_prop
  have hMe : ∀ u, M (-u) = M u := by
    intro u
    have e1 : -u + v = -(u - v) := by ring
    have e2 : -u - v = -(u + v) := by ring
    simp only [hM, e1, e2, squareLattice.weierstrassP_neg]
    ring
  have hM0 : M 0 = (b - T) ^ 2 := by
    simp [hM, hb, squareLattice.weierstrassP_neg]
    ring
  have hode : ℘'[squareLattice] v ^ 2 = 4 * b ^ 3 - 4 * b := by
    have := squareLattice.derivWeierstrassP_sq v hv
    rw [g₂_squareLattice, g₃_squareLattice] at this
    rw [this]; ring
  have hM2 := iteratedDeriv_two_M hv T
  set c₂ : ℂ → ℂ := fun u => M u - (T - b) ^ 2 with hc₂
  set c₁ : ℂ → ℂ := fun u => -2 * b * M u + 2 * b * T ^ 2 + 2 * b ^ 2 * T - 2 * T - 2 * b
    with hc₁
  set c₀ : ℂ → ℂ := fun u => b ^ 2 * M u - b ^ 2 * T ^ 2 - 2 * b * T - 1 with hc₀
  have h2 : AnalyticAt ℂ c₂ 0 := by simp only [hc₂]; fun_prop
  have h1 : AnalyticAt ℂ c₁ 0 := by simp only [hc₁]; fun_prop
  have h0 : AnalyticAt ℂ c₀ 0 := by simp only [hc₀]; fun_prop
  have e₂ : ∀ u, c₂ (-u) = c₂ u := fun u => by simp only [hc₂, hMe]
  have e₁ : ∀ u, c₁ (-u) = c₁ u := fun u => by simp only [hc₁, hMe]
  have z₂ : c₂ 0 = 0 := by simp only [hc₂, hM0]; ring
  have hic : iteratedDeriv 2 c₂ 0 = iteratedDeriv 2 M 0 := by
    have : deriv c₂ = deriv M := by
      funext u; simp only [hc₂, deriv_sub_const]
    have e : ∀ f : ℂ → ℂ, iteratedDeriv 2 f 0 = deriv (deriv f) 0 := fun f => by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [e, e, this]
  have d₂ : iteratedDeriv 2 c₂ 0 + 2 * c₁ 0 = 0 := by
    rw [hic, hM2]
    simp only [hc₁, hM0]
    linear_combination (-2 : ℂ) * hode
  have key := meromorphicOrderAt_quadratic_weierstrassP_nonneg squareLattice h2 h1 h0 e₂ e₁ z₂ d₂
  have hfun : Fq v T = fun u => c₂ u * ℘[squareLattice] u ^ 2 + c₁ u * ℘[squareLattice] u + c₀ u := by
    funext u
    simp only [Fq, hc₂, hc₁, hc₀, hM, hb]
    ring
  rw [hfun]
  exact key

/-- **L5**: (Q) up to a constant. -/
theorem exists_Q_const {v : ℂ} (hv : v ∉ squareLattice.lattice) (T : ℂ) :
    ∃ c, ∀ u, u ∉ squareLattice.lattice → u + v ∉ squareLattice.lattice →
      u - v ∉ squareLattice.lattice →
      (℘[squareLattice] (u + v) - T) * (℘[squareLattice] (u - v) - T) *
          (℘[squareLattice] u - ℘[squareLattice] v) ^ 2 -
        ((℘[squareLattice] u - ℘[squareLattice] v) ^ 2 * T ^ 2
          - 2 * (℘[squareLattice] u + ℘[squareLattice] v) *
              (℘[squareLattice] u * ℘[squareLattice] v - 1) * T
          + (℘[squareLattice] u * ℘[squareLattice] v + 1) ^ 2) = c := by
  have hord : ∀ z, 0 ≤ meromorphicOrderAt (Fq v T) z := by
    intro z
    by_cases hz : z ∈ squareLattice.lattice
    · have hc := meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (x := (0 : ℂ))
        (f := Fq v T) (c := z)
      have hfun : (Fq v T ∘ (· + z)) = Fq v T := by
        funext u; exact Fq_add_lattice v T u hz
      rw [hfun, zero_add] at hc
      rw [← hc]
      exact order_Fq_nonneg_zero hv T
    · by_cases h : z + v ∈ squareLattice.lattice ∨ z - v ∈ squareLattice.lattice
      · exact order_Fq_nonneg_B T hz h
      · have h' := not_or.1 h
        exact (analyticAt_Fq hz h'.1 h'.2).meromorphicOrderAt_nonneg
  obtain ⟨c, hc⟩ := exists_eq_const_of_periodic squareLattice (meromorphic_Fq v T)
    (fun z l hl => Fq_add_lattice v T z hl) hord
  exact ⟨c, fun u hu h1 h2 => hc u (analyticAt_Fq hu h1 h2)⟩

/-- The defect `F(u; v, T)` of identity (Q). -/
noncomputable def Dq (T u v : ℂ) : ℂ :=
  (℘[squareLattice] (u + v) - T) * (℘[squareLattice] (u - v) - T) *
      (℘[squareLattice] u - ℘[squareLattice] v) ^ 2 -
    ((℘[squareLattice] u - ℘[squareLattice] v) ^ 2 * T ^ 2
      - 2 * (℘[squareLattice] u + ℘[squareLattice] v) *
          (℘[squareLattice] u * ℘[squareLattice] v - 1) * T
      + (℘[squareLattice] u * ℘[squareLattice] v + 1) ^ 2)

theorem Dq_symm (T u v : ℂ) : Dq T u v = Dq T v u := by
  have e1 : u - v = -(v - u) := by ring
  simp only [Dq, add_comm u v, e1, squareLattice.weierstrassP_neg]
  ring

theorem coords_mem {a b : ℝ}
    (h : (a : ℂ) * varpi + b * (varpi * I) ∈ squareLattice.lattice) :
    (∃ m : ℤ, a = m) ∧ ∃ n : ℤ, b = n := by
  rw [PeriodPair.mem_lattice] at h
  obtain ⟨m, n, e⟩ := h
  rw [squareLattice_ω₁, squareLattice_ω₂] at e
  have := coords_eq (a := (m : ℝ)) (b := (n : ℝ)) (c := a) (d := b) (by push_cast; exact e)
  exact ⟨⟨m, this.1.symm⟩, ⟨n, this.2.symm⟩⟩

theorem half_notMem {a b : ℝ} (ha : ¬ ∃ m : ℤ, a = m) :
    (a : ℂ) * varpi + b * (varpi * I) ∉ squareLattice.lattice :=
  fun h => ha (coords_mem h).1

theorem half_notMem' {a b : ℝ} (hb : ¬ ∃ n : ℤ, b = n) :
    (a : ℂ) * varpi + b * (varpi * I) ∉ squareLattice.lattice :=
  fun h => hb (coords_mem h).2

theorem not_int_half : ¬ ∃ m : ℤ, ((1 : ℝ) / 2) = m := by
  rintro ⟨m, hm⟩
  have h1 : (1 : ℝ) = 2 * m := by linarith
  have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast h1
  omega

theorem not_int_neg_half : ¬ ∃ m : ℤ, (-(1 : ℝ) / 2) = m := by
  rintro ⟨m, hm⟩
  have h1 : (-1 : ℝ) = 2 * m := by linarith
  have h2 : (-1 : ℤ) = 2 * m := by exact_mod_cast h1
  omega

theorem Dq_half (T : ℂ) :
    Dq T (varpi / 2) (varpi / 2 * I) = 0 := by
  have hl2 : (varpi : ℂ) * I ∈ squareLattice.lattice := by
    have := squareLattice.ω₂_mem_lattice
    rwa [squareLattice_ω₂] at this
  have p1 : ℘[squareLattice] (varpi / 2) = 1 := weierstrassP_half
  have p2 : ℘[squareLattice] (varpi / 2 * I) = -1 := by
    rw [mul_comm, weierstrassP_I_mul, p1]
  have p3 : ℘[squareLattice] (varpi / 2 - varpi / 2 * I) = 0 := by
    rw [← varpi_div_one_add_I]; exact weierstrassP_varpi_div_one_add_I
  have p4 : ℘[squareLattice] (varpi / 2 + varpi / 2 * I) = 0 := by
    have := squareLattice.weierstrassP_add_coe (varpi / 2 - varpi / 2 * I) ⟨_, hl2⟩
    have e : varpi / 2 - varpi / 2 * I + ((⟨_, hl2⟩ : squareLattice.lattice) : ℂ)
        = varpi / 2 + varpi / 2 * I := by simp only; ring
    rw [e] at this
    rw [this, p3]
  simp only [Dq, p1, p2, p3, p4]
  ring

/-- **L6 core**: the defect vanishes. -/
theorem Dq_eq_zero {u v : ℂ} (hu : u ∉ squareLattice.lattice) (hv : v ∉ squareLattice.lattice)
    (huv : u + v ∉ squareLattice.lattice) (huv' : u - v ∉ squareLattice.lattice) (T : ℂ) :
    Dq T u v = 0 := by
  have hl1 : (varpi : ℂ) ∈ squareLattice.lattice := by
    have := squareLattice.ω₁_mem_lattice
    rwa [squareLattice_ω₁] at this
  have hl2 : (varpi : ℂ) * I ∈ squareLattice.lattice := by
    have := squareLattice.ω₂_mem_lattice
    rwa [squareLattice_ω₂] at this
  have c1 : (((1 : ℝ) / 2 : ℝ) : ℂ) * varpi + ((0 : ℝ) : ℂ) * (varpi * I) = varpi / 2 := by
    push_cast; ring
  have c2 : (((0 : ℝ)) : ℂ) * varpi + ((1 / 2 : ℝ) : ℂ) * (varpi * I) = varpi / 2 * I := by
    push_cast; ring
  have c3 : (((1 : ℝ) / 2 : ℝ) : ℂ) * varpi + ((1 / 2 : ℝ) : ℂ) * (varpi * I)
      = varpi / 2 + varpi / 2 * I := by push_cast; ring
  have c4 : (((1 : ℝ) / 2 : ℝ) : ℂ) * varpi + ((-1 / 2 : ℝ) : ℂ) * (varpi * I)
      = varpi / 2 - varpi / 2 * I := by push_cast; ring
  have n1 : (varpi : ℂ) / 2 ∉ squareLattice.lattice := by
    rw [← c1]; exact half_notMem not_int_half
  have n2 : (varpi : ℂ) / 2 * I ∉ squareLattice.lattice := by
    rw [← c2]; exact half_notMem' (by simpa using not_int_half)
  have n3 : (varpi : ℂ) / 2 + varpi / 2 * I ∉ squareLattice.lattice := by
    rw [← c3]; exact half_notMem not_int_half
  have n4 : (varpi : ℂ) / 2 - varpi / 2 * I ∉ squareLattice.lattice := by
    rw [← c4]; exact half_notMem not_int_half
  have hsub := fun {x y : ℂ} (hx : x ∈ squareLattice.lattice) (hy : y ∈ squareLattice.lattice) =>
    sub_mem hx hy
  -- Step A: the constant for `h₂` vanishes.
  have hA : ∀ w : ℂ, w ∉ squareLattice.lattice → w + varpi / 2 * I ∉ squareLattice.lattice →
      w - varpi / 2 * I ∉ squareLattice.lattice → Dq T w (varpi / 2 * I) = 0 := by
    intro w hw h1 h2
    obtain ⟨c, hc⟩ := exists_Q_const n2 T
    have e1 := hc w hw h1 h2
    have e2 := hc (varpi / 2) n1 n3 n4
    have e0 := Dq_half T
    simp only [Dq] at e0 ⊢
    rw [e1, ← e2]; exact e0
  have key : ∀ v : ℂ, v ∉ squareLattice.lattice → ∀ u : ℂ, u ∉ squareLattice.lattice →
      u + v ∉ squareLattice.lattice → u - v ∉ squareLattice.lattice → Dq T u v = 0 := by
    intro v hv u hu huv huv'
    by_cases hcase : v + varpi / 2 * I ∉ squareLattice.lattice ∧
        v - varpi / 2 * I ∉ squareLattice.lattice
    · obtain ⟨h1, h2⟩ := hcase
      obtain ⟨c, hc⟩ := exists_Q_const hv T
      have e1 := hc u hu huv huv'
      have hh : varpi / 2 * I + v ∉ squareLattice.lattice := by rwa [add_comm]
      have hh' : varpi / 2 * I - v ∉ squareLattice.lattice := by
        intro h; apply h2
        have := neg_mem h
        simpa using this
      have e2 := hc (varpi / 2 * I) n2 hh hh'
      have := hA v hv h1 h2
      rw [Dq_symm] at this
      simp only [Dq] at this ⊢
      rw [e1, ← e2]; exact this
    · have hl : v - varpi / 2 * I ∈ squareLattice.lattice := by
        by_contra hn
        apply hcase
        refine ⟨?_, hn⟩
        intro hm
        apply hn
        have := sub_mem hm hl2
        have e : v + varpi / 2 * I - varpi * I = v - varpi / 2 * I := by ring
        rwa [e] at this
      set l : ℂ := v - varpi / 2 * I with hlv
      have hvl : v = varpi / 2 * I + l := by rw [hlv]; ring
      have q1 : ℘[squareLattice] v = ℘[squareLattice] (varpi / 2 * I) := by
        rw [hvl]; exact squareLattice.weierstrassP_add_coe _ ⟨l, hl⟩
      have q2 : ℘[squareLattice] (u + v) = ℘[squareLattice] (u + varpi / 2 * I) := by
        have e : u + v = u + varpi / 2 * I + l := by rw [hvl]; ring
        rw [e]; exact squareLattice.weierstrassP_add_coe _ ⟨l, hl⟩
      have q3 : ℘[squareLattice] (u - v) = ℘[squareLattice] (u - varpi / 2 * I) := by
        have e : u - v = u - varpi / 2 * I + (-l) := by rw [hvl]; ring
        rw [e]; exact squareLattice.weierstrassP_add_coe _ ⟨-l, neg_mem hl⟩
      have m1 : u + varpi / 2 * I ∉ squareLattice.lattice := by
        intro h; apply huv'
        have e : u - v = u + varpi / 2 * I - varpi * I - l := by rw [hvl]; ring
        rw [e]; exact sub_mem (sub_mem h hl2) hl
      have m2 : u - varpi / 2 * I ∉ squareLattice.lattice := by
        intro h; apply huv
        have e : u + v = u - varpi / 2 * I + varpi * I + l := by rw [hvl]; ring
        rw [e]; exact add_mem (add_mem h hl2) hl
      have := hA u hu m1 m2
      simp only [Dq] at this ⊢
      rw [q1, q2, q3]; exact this
  exact key v hv u hu huv huv'

/-- Identity (Q) (§5quater, L5–L6): for the square lattice,
`(℘(u+v) − T)(℘(u−v) − T)(℘u − ℘v)² = Q(℘u, ℘v, T)`.
To be proved by Liouville (roadmap T4a–T4e). -/
theorem weierstrassP_Q {u v : ℂ} (hu : u ∉ squareLattice.lattice) (hv : v ∉ squareLattice.lattice)
    (huv : u + v ∉ squareLattice.lattice) (huv' : u - v ∉ squareLattice.lattice) (T : ℂ) :
    (℘[squareLattice] (u + v) - T) * (℘[squareLattice] (u - v) - T) *
        (℘[squareLattice] u - ℘[squareLattice] v) ^ 2 =
      (℘[squareLattice] u - ℘[squareLattice] v) ^ 2 * T ^ 2
        - 2 * (℘[squareLattice] u + ℘[squareLattice] v) *
            (℘[squareLattice] u * ℘[squareLattice] v - 1) * T
        + (℘[squareLattice] u * ℘[squareLattice] v + 1) ^ 2 := by
  have := Dq_eq_zero hu hv huv huv' T
  simp only [Dq] at this
  linear_combination this

end WeakBSD32a.TwistCentralValue
