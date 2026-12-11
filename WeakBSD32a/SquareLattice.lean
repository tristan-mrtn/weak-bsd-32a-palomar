/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
module

public import Mathlib

public section

/-!
# The square lattice `ϖ ℤ[i]`

§1 of `docs/twist-central-value.md`. We need a real `ϖ > 0` such that the Weierstrass function
of `ϖ ℤ[i]` satisfies `℘'² = 4℘³ - 4℘`, i.e. `g₂ = 4` and `g₃ = 0`.

`ϖ` is *defined* by this normalisation: `ϖ⁴ = 15 G₄(ℤ[i])`, which makes sense because
`G₄(ℤ[i]) > 0`. That follows from the `q`-expansion of the Eisenstein series at `τ = i`
(Mathlib's `tsum_eisSummand_eq_tsum_sigma_mul_cexp_pow`):
`G₄(ℤ[i]) = 2ζ(4) + (16π⁴/3) ∑ σ₃(n) e^{-2πn}`.
Classically `ϖ = Γ(1/4)² / (2√(2π)) = 2.622…`, the lemniscate constant; this is checked
numerically (`scripts/`) but not needed here.

* `G_eq_of_mul`, `weierstrassP_mul`: if `l ↦ c l` maps the lattice of `L` onto that of `L'`, then
  `G_n(L') = c⁻ⁿ G_n(L)` and `℘_{L'}(c z) = c⁻² ℘_L(z)`;
* `g₂_squareLattice : g₂ = 4`, `g₃_squareLattice : g₃ = 0`;
* `weierstrassP_I_mul : ℘(i z) = -℘(z)`;
* `weierstrassP_half : ℘(ϖ/2) = 1`, `weierstrassP_div_two_add_two_I : ℘(ϖ/(2+2i)) = i`.
-/

open Complex
open scoped PeriodPair ArithmeticFunction.sigma

namespace WeakBSD32a.TwistCentralValue

/-! ### Multiplying a lattice by a constant -/

section Scaling

variable {L L' : PeriodPair} {c : ℂ}

/-- Multiplication by `c`, from the lattice of `L` onto that of `L'`. -/
noncomputable def mulEquiv (hc : c ≠ 0) (h : ∀ x, x ∈ L'.lattice ↔ c⁻¹ * x ∈ L.lattice) :
    L.lattice ≃ L'.lattice where
  toFun l := ⟨c * l, (h _).2 (by simp [hc])⟩
  invFun x := ⟨c⁻¹ * x, (h x).1 x.2⟩
  left_inv l := by ext; simp [hc]
  right_inv x := by ext; simp [hc]

theorem G_eq_of_mul (hc : c ≠ 0) (h : ∀ x, x ∈ L'.lattice ↔ c⁻¹ * x ∈ L.lattice) (n : ℕ) :
    L'.G n = (c ^ n)⁻¹ * L.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (mulEquiv hc h).tsum_eq, ← tsum_mul_left]
  congr 1
  ext l
  simp [mulEquiv, mul_pow]
  ring

theorem weierstrassP_mul (hc : c ≠ 0) (h : ∀ x, x ∈ L'.lattice ↔ c⁻¹ * x ∈ L.lattice) (z : ℂ) :
    ℘[L'] (c * z) = (c ^ 2)⁻¹ * ℘[L] z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (mulEquiv hc h).tsum_eq,
    ← tsum_mul_left]
  congr 1
  ext l
  simp only [mulEquiv, Equiv.coe_fn_mk, ← mul_sub, mul_pow, one_div, mul_inv]

end Scaling

/-! ### The lattice `ℤ[i]` and `G₄(ℤ[i]) > 0` -/

/-- The lattice `ℤ + ℤ i`. -/
noncomputable def unitSquare : PeriodPair where
  ω₁ := 1
  ω₂ := I
  indep := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have hre := congrArg re h
    have him := congrArg im h
    simp at hre him
    exact ⟨hre, him⟩

theorem mem_unitSquare_iff_I (x : ℂ) :
    x ∈ unitSquare.lattice ↔ I⁻¹ * x ∈ unitSquare.lattice := by
  simp only [PeriodPair.mem_lattice, unitSquare]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨n, -m, ?_⟩
    push_cast
    rw [inv_I]
    linear_combination (n : ℂ) * I_sq
  · rintro ⟨m, n, e⟩
    refine ⟨-n, m, ?_⟩
    rw [inv_I] at e
    push_cast
    linear_combination I * e - (n + x) * I_sq

/-- The `q`-expansion of `G₄(ℤ[i])`. -/
theorem G_four_unitSquare :
    unitSquare.G 4 = ((2 * (Real.pi ^ 4 / 90) + 2 * (16 * Real.pi ^ 4 / 6) *
      ∑' n : ℕ+, (σ 3 n : ℝ) * Real.exp (-2 * Real.pi) ^ (n : ℕ) : ℝ) : ℂ) := by
  have hsum : unitSquare.G 4 = ∑' v : Fin 2 → ℤ,
      EisensteinSeries.eisSummand 4 v UpperHalfPlane.I := by
    rw [PeriodPair.G, ← unitSquare.latticeEquivProd.symm.toEquiv.tsum_eq,
      ← ((finTwoArrowEquiv ℤ).trans (Equiv.prodComm ℤ ℤ)).tsum_eq]
    congr 1
    ext v
    simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv, PeriodPair.latticeEquiv_symm_apply,
      EisensteinSeries.eisSummand]
    simp [unitSquare]
    ring_nf
  have hq := tsum_eisSummand_eq_tsum_sigma_mul_cexp_pow (k := 4) (by norm_num) (by decide)
    UpperHalfPlane.I
  push_cast at hq
  rw [hsum, hq]
  have hexp : cexp (2 * Real.pi * I * I) = cexp (-2 * Real.pi) := by
    congr 1
    linear_combination 2 * (Real.pi : ℂ) * I_sq
  push_cast
  rw [hexp, riemannZeta_four]
  norm_num [Nat.factorial]
  left
  rw [mul_pow, I_pow_four]
  ring

/-- `G₄(ℤ[i])`, a positive real number. -/
noncomputable def G4 : ℝ :=
  2 * (Real.pi ^ 4 / 90) + 2 * (16 * Real.pi ^ 4 / 6) *
    ∑' n : ℕ+, (σ 3 n : ℝ) * Real.exp (-2 * Real.pi) ^ (n : ℕ)

theorem G4_pos : 0 < G4 := by
  have : 0 ≤ ∑' n : ℕ+, (σ 3 n : ℝ) * Real.exp (-2 * Real.pi) ^ (n : ℕ) :=
    tsum_nonneg fun n => by positivity
  have := Real.pi_pos
  unfold G4
  positivity

/-! ### `ϖ` and the lattice `ϖ ℤ[i]` -/

/-- The real period `ϖ = (15 G₄(ℤ[i]))^{1/4}` (`= Γ(1/4)² / (2√(2π)) = 2.622…`). -/
noncomputable def varpi : ℝ := (15 * G4) ^ (4⁻¹ : ℝ)

theorem varpi_pos : 0 < varpi := Real.rpow_pos_of_pos (by linarith [G4_pos]) _

theorem varpi_pow_four : varpi ^ 4 = 15 * G4 := by
  unfold varpi
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [G4_pos])]
  norm_num

/-- The square lattice `ϖ ℤ + ϖ i ℤ`. -/
noncomputable def squareLattice : PeriodPair where
  ω₁ := varpi
  ω₂ := varpi * I
  indep := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have h0 := varpi_pos.ne'
    have hre := congrArg re h
    have him := congrArg im h
    simp at hre him
    exact ⟨hre.resolve_right h0, him.resolve_right h0⟩

theorem squareLattice_ω₁ : squareLattice.ω₁ = varpi := by simp [squareLattice]

theorem squareLattice_ω₂ : squareLattice.ω₂ = varpi * I := by simp [squareLattice]

theorem varpi_ne_zero : (varpi : ℂ) ≠ 0 := ofReal_ne_zero.2 varpi_pos.ne'

theorem mem_squareLattice (x : ℂ) :
    x ∈ squareLattice.lattice ↔ (varpi : ℂ)⁻¹ * x ∈ unitSquare.lattice := by
  simp only [PeriodPair.mem_lattice, squareLattice, unitSquare]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨m, n, by rw [eq_inv_mul_iff_mul_eq₀ varpi_ne_zero]; ring⟩
  · rintro ⟨m, n, e⟩
    exact ⟨m, n, by rw [← mul_inv_cancel_left₀ varpi_ne_zero x, ← e]; ring⟩

theorem mem_squareLattice_iff_I (x : ℂ) :
    x ∈ squareLattice.lattice ↔ I⁻¹ * x ∈ squareLattice.lattice := by
  rw [mem_squareLattice, mem_squareLattice, mem_unitSquare_iff_I, mul_left_comm]

/-! ### `g₂ = 4`, `g₃ = 0`, `℘(iz) = -℘(z)` -/

theorem g₂_squareLattice : squareLattice.g₂ = 4 := by
  have h4 : ((varpi : ℂ) ^ 4) = 15 * G4 := by exact_mod_cast varpi_pow_four
  have hG : (G4 : ℂ) ≠ 0 := ofReal_ne_zero.2 G4_pos.ne'
  rw [PeriodPair.g₂, G_eq_of_mul varpi_ne_zero mem_squareLattice, h4, G_four_unitSquare]
  change 60 * ((15 * (G4 : ℂ))⁻¹ * (G4 : ℂ)) = 4
  field_simp
  norm_num

theorem G_six_unitSquare : unitSquare.G 6 = 0 := by
  have h := G_eq_of_mul I_ne_zero mem_unitSquare_iff_I 6
  have hI : (I ^ 6)⁻¹ = (-1 : ℂ) := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, I_sq]; norm_num
  rw [hI] at h
  linear_combination h / 2

theorem g₃_squareLattice : squareLattice.g₃ = 0 := by
  rw [PeriodPair.g₃, G_eq_of_mul varpi_ne_zero mem_squareLattice, G_six_unitSquare]
  simp

theorem weierstrassP_I_mul (z : ℂ) : ℘[squareLattice] (I * z) = -℘[squareLattice] z := by
  rw [weierstrassP_mul I_ne_zero mem_squareLattice_iff_I, I_sq]
  simp

/-! ### `℘` is real on the real axis -/

section Real

open ComplexConjugate Filter Set Topology

theorem conj_mem_squareLattice {x : ℂ} (hx : x ∈ squareLattice.lattice) :
    conj x ∈ squareLattice.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hx
  refine PeriodPair.mem_lattice.2 ⟨m, -n, ?_⟩
  simp [squareLattice]

/-- Complex conjugation, on the lattice. -/
noncomputable def conjEquiv : squareLattice.lattice ≃ squareLattice.lattice where
  toFun l := ⟨conj l, conj_mem_squareLattice l.2⟩
  invFun l := ⟨conj l, conj_mem_squareLattice l.2⟩
  left_inv l := by ext; simp
  right_inv l := by ext; simp

theorem weierstrassP_conj (z : ℂ) : ℘[squareLattice] (conj z) = conj (℘[squareLattice] z) := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, Complex.conj_tsum, ← conjEquiv.tsum_eq]
  congr 1
  ext l
  simp [conjEquiv]

theorem derivWeierstrassP_conj (z : ℂ) :
    ℘'[squareLattice] (conj z) = conj (℘'[squareLattice] z) := by
  rw [PeriodPair.derivWeierstrassP, PeriodPair.derivWeierstrassP, map_neg, Complex.conj_tsum,
    ← conjEquiv.tsum_eq]
  congr 2
  ext l
  simp [conjEquiv, map_ofNat]

theorem weierstrassP_ofReal (t : ℝ) : (((℘[squareLattice] t).re : ℝ) : ℂ) = ℘[squareLattice] t :=
  Complex.conj_eq_iff_re.1 (by rw [← weierstrassP_conj, conj_ofReal])

theorem derivWeierstrassP_ofReal (t : ℝ) :
    (((℘'[squareLattice] t).re : ℝ) : ℂ) = ℘'[squareLattice] t :=
  Complex.conj_eq_iff_re.1 (by rw [← derivWeierstrassP_conj, conj_ofReal])

/-- The only lattice points on `(0, ϖ)`: none. -/
theorem ofReal_notMem_squareLattice {t : ℝ} (h0 : 0 < t) (h1 : t < varpi) :
    (t : ℂ) ∉ squareLattice.lattice := by
  intro h
  obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.1 h
  have hre := congrArg re e
  simp [squareLattice] at hre
  have hv := varpi_pos
  have h2 : (0 : ℝ) < m := by nlinarith
  have h3 : (m : ℝ) < 1 := by nlinarith
  have : (0 : ℤ) < m := by exact_mod_cast h2
  have : m < (1 : ℤ) := by exact_mod_cast h3
  omega

/-- On `(0, ϖ)`, `℘ ∉ (0, 1)`, because `℘'² = 4℘(℘² - 1) ≥ 0` there. -/
theorem weierstrassP_re_notMem_Ioo {t : ℝ} (h0 : 0 < t) (h1 : t < varpi) :
    (℘[squareLattice] t).re ∉ Ioo (0 : ℝ) 1 := by
  rintro ⟨ha, hb⟩
  have hode := squareLattice.derivWeierstrassP_sq t (ofReal_notMem_squareLattice h0 h1)
  rw [g₂_squareLattice, g₃_squareLattice, sub_zero, ← weierstrassP_ofReal,
    ← derivWeierstrassP_ofReal] at hode
  have : (℘'[squareLattice] t).re ^ 2 =
      4 * (℘[squareLattice] t).re ^ 3 - 4 * (℘[squareLattice] t).re := by
    exact_mod_cast hode
  have h2 : 0 < 1 - (℘[squareLattice] t).re ^ 2 := by nlinarith
  nlinarith [sq_nonneg (℘'[squareLattice] t).re, mul_pos ha h2]

/-- `℘(t) → +∞` as `t → 0⁺`. -/
theorem tendsto_weierstrassP_re :
    Tendsto (fun t : ℝ => (℘[squareLattice] t).re) (𝓝[>] 0) atTop := by
  have hcont : ContinuousAt (squareLattice.weierstrassPExcept 0) 0 :=
    (squareLattice.analyticAt_weierstrassPExcept 0).continuousAt
  have hlim : Tendsto (fun t : ℝ => (squareLattice.weierstrassPExcept 0 t).re) (𝓝[>] 0)
      (𝓝 (squareLattice.weierstrassPExcept 0 0).re) := by
    refine (Complex.continuous_re.continuousAt.comp ?_).tendsto.mono_left nhdsWithin_le_nhds
    have h0 : ContinuousAt (fun t : ℝ => (t : ℂ)) 0 := Complex.continuous_ofReal.continuousAt
    exact ContinuousAt.comp (g := squareLattice.weierstrassPExcept 0) (by simpa using hcont) h0
  have hinv : Tendsto (fun t : ℝ => t⁻¹ ^ 2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero
  refine (hinv.atTop_add hlim).congr fun t => ?_
  have := squareLattice.weierstrassPExcept_add 0 t
  simp only [ZeroMemClass.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero] at this
  rw [← this, add_re, add_comm]
  congr 1
  rw [one_div, ← ofReal_pow, ← ofReal_inv, ofReal_re, inv_pow]

theorem derivWeierstrassP_half : ℘'[squareLattice] (varpi / 2) = 0 := by
  have h := squareLattice.derivWeierstrassP_add_coe (-(varpi / 2))
    ⟨squareLattice.ω₁, squareLattice.ω₁_mem_lattice⟩
  rw [squareLattice.derivWeierstrassP_neg] at h
  have : -((varpi : ℂ) / 2) + squareLattice.ω₁ = varpi / 2 := by
    simp only [squareLattice]; ring
  rw [this] at h
  linear_combination h / 2

/-- `℘(ϖ/2) = 1` (§1.2). -/
theorem weierstrassP_half : ℘[squareLattice] (varpi / 2) = 1 := by
  have hv := varpi_pos
  have hnot : (varpi : ℂ) / 2 ∉ squareLattice.lattice := squareLattice.ω₁_div_two_notMem_lattice
  have hode := squareLattice.derivWeierstrassP_sq _ hnot
  rw [derivWeierstrassP_half, g₂_squareLattice, g₃_squareLattice, sub_zero] at hode
  have hr : ((varpi / 2 : ℝ) : ℂ) = (varpi : ℂ) / 2 := by push_cast; ring
  set e := (℘[squareLattice] ((varpi / 2 : ℝ) : ℂ)).re with he
  have he' : (e : ℂ) = ℘[squareLattice] ((varpi : ℂ) / 2) := by rw [he, weierstrassP_ofReal, hr]
  rw [← he'] at hode ⊢
  have hroot : e * (e - 1) * (e + 1) = 0 := by
    have : ((0 : ℝ) : ℂ) = ((4 * e ^ 3 - 4 * e : ℝ) : ℂ) := by push_cast; rw [← hode]; ring
    have : (0 : ℝ) = 4 * e ^ 3 - 4 * e := by exact_mod_cast this
    linear_combination -this / 4
  -- `e ≤ 0` is impossible: `℘` would take the value `1/2` between `t₀` and `ϖ/2`
  by_contra hne
  have hle : e ≤ 0 := by
    rcases mul_eq_zero.1 hroot with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact h.le
      · exact absurd (by linarith : e = 1) (fun h' => hne (by rw [h']; simp))
    · linarith
  obtain ⟨t₀, ht₀, ht₀'⟩ := ((tendsto_weierstrassP_re.eventually (eventually_ge_atTop 1)).and
    (Ioo_mem_nhdsGT (half_pos hv))).exists
  have hcont : ContinuousOn (fun t : ℝ => (℘[squareLattice] t).re) (Icc t₀ (varpi / 2)) := by
    refine Complex.continuous_re.comp_continuousOn
      (squareLattice.differentiableOn_weierstrassP.continuousOn.comp
        Complex.continuous_ofReal.continuousOn fun t ht => ?_)
    exact ofReal_notMem_squareLattice (by linarith [ht.1, ht₀'.1]) (by linarith [ht.2])
  obtain ⟨c, hc, hc'⟩ := intermediate_value_Icc' ht₀'.2.le hcont
    (show (1 / 2 : ℝ) ∈ Icc e (℘[squareLattice] (t₀ : ℂ)).re from
      ⟨by linarith, by linarith⟩)
  simp only at hc'
  exact weierstrassP_re_notMem_Ioo (t := c) (by linarith [hc.1, ht₀'.1]) (by linarith [hc.2])
    (by rw [hc']; norm_num)

end Real

/-! ### `℘(ϖ/(2+2i)) = i`

Mathlib has no addition formula, so we split `ϖ ℤ[i]` into the two cosets of its index-2
sublattice `(1+i) ϖ ℤ[i]`. This gives `℘(z) = ℘'(z) + ℘'(z - ϖ) - ℘'(ϖ)`, where `℘'` is the
Weierstrass function of the sublattice, i.e. `℘'(w) = (2i)⁻¹ ℘(w/(1+i))`. At `z = ϖ/2`, together
with `℘(ϖ/(1+i)) = 0`, this gives `℘(ϖ/(2+2i)) = i`. -/

section Quarter

open ComplexConjugate

/-- Integer coordinates in the basis `ϖ, ϖ i` are unique. -/
theorem coords_eq {a b c d : ℝ} (h : (a : ℂ) * varpi + b * (varpi * I) = c * varpi + d * (varpi * I)) :
    a = c ∧ b = d := by
  have hre := congrArg re h
  have him := congrArg im h
  simp at hre him
  have h0 := varpi_pos.ne'
  exact ⟨hre.resolve_right h0, him.resolve_right h0⟩

/-- The sublattice `(1+i) ϖ ℤ[i]`. -/
noncomputable def subLattice : PeriodPair where
  ω₁ := (1 + I) * varpi
  ω₂ := (1 + I) * (varpi * I)
  indep := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have h0 := varpi_pos
    have hre := congrArg re h
    have him := congrArg im h
    simp at hre him
    constructor <;> nlinarith [mul_pos h0 h0]

theorem one_add_I_ne_zero : (1 + I : ℂ) ≠ 0 := by
  intro h; simpa using congrArg im h

theorem mem_subLattice (x : ℂ) :
    x ∈ subLattice.lattice ↔ (1 + I)⁻¹ * x ∈ squareLattice.lattice := by
  simp only [PeriodPair.mem_lattice, subLattice, squareLattice]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨m, n, by field_simp [one_add_I_ne_zero]⟩
  · rintro ⟨m, n, e⟩
    exact ⟨m, n, by rw [← mul_inv_cancel_left₀ one_add_I_ne_zero x, ← e]; ring⟩

/-- The coordinates of a point of the sublattice. -/
theorem mem_subLattice_iff' (x : ℂ) : x ∈ subLattice.lattice ↔
    ∃ a b : ℤ, x = ((a - b : ℤ) : ℂ) * varpi + ((a + b : ℤ) : ℂ) * (varpi * I) := by
  simp only [PeriodPair.mem_lattice, subLattice]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, b, by push_cast; linear_combination (b : ℂ) * varpi * I_sq⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, b, by push_cast; linear_combination (b : ℂ) * varpi * I_sq⟩

theorem subLattice_le {x : ℂ} (hx : x ∈ subLattice.lattice) : x ∈ squareLattice.lattice := by
  obtain ⟨a, b, rfl⟩ := (mem_subLattice_iff' x).1 hx
  exact PeriodPair.mem_lattice.2 ⟨a - b, a + b, rfl⟩

theorem varpi_mem_squareLattice : (varpi : ℂ) ∈ squareLattice.lattice :=
  squareLattice.ω₁_mem_lattice

/-- `ϖ ℤ[i]` is the union of the cosets `Λ'` and `ϖ + Λ'` of the sublattice `Λ'`. -/
noncomputable def cosetEquiv : subLattice.lattice ⊕ subLattice.lattice ≃ squareLattice.lattice :=
  Equiv.ofBijective
    (Sum.elim (fun m => ⟨m, subLattice_le m.2⟩)
      (fun m => ⟨m + varpi, add_mem (subLattice_le m.2) varpi_mem_squareLattice⟩)) <| by
    have key : ∀ m m' : subLattice.lattice, (m : ℂ) ≠ m' + varpi := by
      rintro ⟨m, hm⟩ ⟨m', hm'⟩ e
      obtain ⟨a, b, rfl⟩ := (mem_subLattice_iff' m).1 hm
      obtain ⟨c, d, rfl⟩ := (mem_subLattice_iff' m').1 hm'
      have := coords_eq (a := (a - b : ℤ)) (b := (a + b : ℤ)) (c := (c - d : ℤ) + 1)
        (d := (c + d : ℤ)) (by push_cast at e ⊢; linear_combination e)
      have h1 : a - b = c - d + 1 := by exact_mod_cast this.1
      have h2 : a + b = c + d := by exact_mod_cast this.2
      omega
    constructor
    · rintro (m | m) (m' | m') e <;> simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at e
      · exact congrArg _ (Subtype.ext e)
      · exact absurd e (key m m')
      · exact absurd e.symm (key m' m)
      · exact congrArg _ (Subtype.ext (add_right_cancel e))
    · rintro ⟨x, hx⟩
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hx
      simp only [squareLattice] at *
      obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Int.even_or_odd (m + n)
      · refine ⟨Sum.inl ⟨_, (mem_subLattice_iff' _).2 ⟨k, k - m, rfl⟩⟩, Subtype.ext ?_⟩
        simp only [Sum.elim_inl]
        congr 2 <;> [congr 1; congr 2] <;> omega
      · refine ⟨Sum.inr ⟨_, (mem_subLattice_iff' _).2 ⟨k, k - m + 1, rfl⟩⟩, Subtype.ext ?_⟩
        simp only [Sum.elim_inr]
        have h1 : k - (k - m + 1) = m - 1 := by ring
        have h2 : k + (k - m + 1) = n := by omega
        rw [h1, h2]
        push_cast
        ring

/-- `℘(z) = ℘'(z) + ℘'(z - ϖ) - ℘'(ϖ)`, with `℘'` the Weierstrass function of the sublattice. -/
theorem weierstrassP_eq_subLattice (z : ℂ) :
    ℘[squareLattice] z = ℘[subLattice] z + (℘[subLattice] (z - varpi) - ℘[subLattice] varpi) := by
  have h := (cosetEquiv.hasSum_iff).2 (squareLattice.hasSum_weierstrassP z)
  refine h.unique (HasSum.sum ?_ ?_)
  · convert subLattice.hasSum_weierstrassP z using 1
    ext m
    rfl
  · rw [← subLattice.weierstrassP_neg varpi]
    convert (subLattice.hasSum_weierstrassP (z - varpi)).sub
      (subLattice.hasSum_weierstrassP (-varpi)) using 1
    ext m
    change 1 / (z - (m + varpi)) ^ 2 - 1 / ((m : ℂ) + varpi) ^ 2 = _
    ring

/-- `℘'(w) = (2i)⁻¹ ℘(w/(1+i))`. -/
theorem weierstrassP_subLattice (w : ℂ) :
    ℘[subLattice] w = (2 * I)⁻¹ * ℘[squareLattice] (w / (1 + I)) := by
  have h := weierstrassP_mul one_add_I_ne_zero mem_subLattice (w / (1 + I))
  rw [mul_div_cancel₀ _ one_add_I_ne_zero] at h
  rw [h]
  congr 2
  linear_combination I_sq

/-- `ϖ/(1+i) = ϖ/2 - ϖ i/2`, a half-period. -/
theorem varpi_div_one_add_I : (varpi : ℂ) / (1 + I) = varpi / 2 - varpi / 2 * I := by
  rw [div_eq_iff one_add_I_ne_zero]
  linear_combination (varpi : ℂ) / 2 * I_sq

theorem weierstrassP_varpi_div_one_add_I : ℘[squareLattice] (varpi / (1 + I)) = 0 := by
  rw [varpi_div_one_add_I]
  set w : ℂ := varpi / 2 - varpi / 2 * I
  have hnot : w ∉ squareLattice.lattice := by
    intro h
    obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.1 h
    have := coords_eq (a := m) (b := n) (c := 1 / 2) (d := -1 / 2)
      (by simp only [squareLattice, w] at e; push_cast; linear_combination e)
    have h1 : (2 : ℝ) * m = 1 := by linarith [this.1]
    have h2 : (2 * m : ℤ) = 1 := by exact_mod_cast h1
    omega
  -- `℘'(w) = 0`
  have hd : ℘'[squareLattice] w = 0 := by
    have h := squareLattice.derivWeierstrassP_add_coe (-w)
      ⟨varpi - varpi * I, PeriodPair.mem_lattice.2 ⟨1, -1, by simp [squareLattice]; ring⟩⟩
    rw [squareLattice.derivWeierstrassP_neg, show -w + (varpi - varpi * I : ℂ) = w by
      simp only [w]; ring] at h
    linear_combination h / 2
  -- `℘(w)` is purely imaginary: `conj w = i w`
  have hc : conj w = I * w := by
    simp only [w, map_sub, map_div₀, map_mul, conj_ofReal, conj_I, map_ofNat]
    linear_combination (varpi : ℂ) / 2 * I_sq
  have hre : (℘[squareLattice] w).re = 0 := by
    have h := weierstrassP_conj w
    rw [hc, weierstrassP_I_mul] at h
    have := congrArg re h
    simp at this
    linarith
  have hode := squareLattice.derivWeierstrassP_sq w hnot
  rw [hd, g₂_squareLattice, g₃_squareLattice, sub_zero] at hode
  have hroot : ℘[squareLattice] w * (℘[squareLattice] w - 1) * (℘[squareLattice] w + 1) = 0 := by
    linear_combination -hode / 4
  rcases mul_eq_zero.1 hroot with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact h
    · have := congrArg re (sub_eq_zero.1 h); simp [hre] at this
  · have := congrArg re (eq_neg_of_add_eq_zero_left h); simp [hre] at this

/-- `℘(ϖ/(2+2i)) = i` (§1.2). -/
theorem weierstrassP_div_two_add_two_I : ℘[squareLattice] (varpi / (2 + 2 * I)) = I := by
  have h := weierstrassP_eq_subLattice (varpi / 2)
  rw [weierstrassP_half, show (varpi : ℂ) / 2 - varpi = -(varpi / 2) by ring,
    subLattice.weierstrassP_neg, weierstrassP_subLattice, weierstrassP_subLattice varpi,
    weierstrassP_varpi_div_one_add_I,
    show (varpi : ℂ) / 2 / (1 + I) = varpi / (2 + 2 * I) by
      rw [div_div]; ring_nf] at h
  have hI : (2 * I)⁻¹ = -I / 2 := by
    exact inv_eq_of_mul_eq_one_right (by linear_combination -I_sq)
  rw [hI] at h
  linear_combination (-I) * h + (℘[squareLattice] (varpi / (2 + 2 * I))) * I_sq

end Quarter

end WeakBSD32a.TwistCentralValue
