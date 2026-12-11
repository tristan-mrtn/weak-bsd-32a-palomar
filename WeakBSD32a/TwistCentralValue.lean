/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
module

public import WeakBSD32a.Basic
public import WeakBSD32a.SquareLattice
public import WeakBSD32a.DivisionValues
public import WeakBSD32a.TwoIntegral
public import WeakBSD32a.DivisionPolyChange
public import WeakBSD32a.DivisionRoot
public import WeakBSD32a.TwistContinuation
public import WeakBSD32a.CotSeries
public import WeakBSD32a.DivisionValueSum
public import WeakBSD32a.TwistValue

@[expose] public section

/-!
# Non-vanishing of the central value of the twists `E_p`

For a prime `p ≡ 3 (mod 4)`, let `E_p : y² = x³ - p²x`, the twist of `y² = x³ - x` by `ℚ(√p)`.
Then the central value `S = √p · L(E_p, 1) / ϖ` (`centralValue`) is non-zero when `p ≡ 3 (mod 8)`.
The paper proof is in `docs/twist-central-value.md` (§ numbers below refer to it).

## Modelling choices

* `L(E_p, s)` is the Dirichlet series with coefficients `(p/n) aₙ` (§2), and `L(E_p, 1)` is the
  value at `1` of *any* entire function that agrees with it on `3/2 < re s` (it is unique).
  `exists_continuation` says there is one.
* `℘` is the Weierstrass function of the lattice `ϖ ℤ[i]`, where `ϖ > 0` is normalised by
  `g₂ = 4` (§1, `WeakBSD32a.SquareLattice`); classically `ϖ = Γ(1/4)² / (2√(2π))`.

## Strategy

`A p = ∑_{(β/p)₂ = 1} 1 / (℘(βϖ/p) - i)`, over the squares `β` of `(ℤ[i]/p)ˣ`. Then
* (K) `A = i (p(p+1)/4 + ε √p S)`, with `ε = (-1)^((p+1)/4)` (§3);
* `A` is algebraic and `A² / 2` is integral at `2` (§5ter: `v(A) = 1/2`).

For `p ≡ 3 (mod 8)`, `S = 0` would give `A = i m` with `m = p(p+1)/4` odd, so `A²/2 = -m²/2` is a
rational number whose odd multiple `d m²/2` would be an algebraic integer, hence an integer: but
`d m²` is odd. So `S ≠ 0` (`centralValue_ne_zero`).

`exists_int_of_mul_sq` (§4) is no longer used by this proof; it is kept because `Verify.lean`
lists it.
-/

open Complex
open scoped PeriodPair

namespace WeakBSD32a.TwistCentralValue

/-! ### The objects -/

/-- The `n`-th coefficient of `L(E_p, s)`: `(p/n) aₙ`. -/
def twistCoeff (p n : ℕ) : ℤ := jacobiSym p n * coeff n

/-- `L` is the `L`-function of `E_p`: entire, and equal to its Dirichlet series on `3/2 < re s`. -/
def IsLFunction (p : ℕ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries (fun n => (twistCoeff p n : ℂ)) s

/-- The central value `√p · L(E_p, 1) / ϖ`. -/
noncomputable def centralValue (p : ℕ) (L : ℂ → ℂ) : ℂ := Real.sqrt p * L 1 / varpi

/-! ### §1: the square lattice -/

/-! ### §2–3: the `L`-function -/

/-- `WeakBSD32a.TwistContinuation`: `2p (2π)ˢ Λ(s) / Γ(s)`, with `Λ` the Mellin transform of a
strong FE-pair of theta kernels. -/
theorem exists_continuation (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ∃ L, IsLFunction p L :=
  TwistContinuation.exists_continuation p Fact.out hp

/-! ### K15: assembly -/

/-- `R(a/p − 1/4, b/p + 1/4)` for `β = (a, b)`. -/
noncomputable def FR (p : ℕ) (β : ZMod p × ZMod p) : ℝ :=
  R ((β.1.val : ℝ) / p - 1 / 4) ((β.2.val : ℝ) / p + 1 / 4)

/-- `R(a/p + 1/4, b/p − 1/4)` for `β = (a, b)`. -/
noncomputable def GR (p : ℕ) (β : ZMod p × ZMod p) : ℝ :=
  R ((β.1.val : ℝ) / p + 1 / 4) ((β.2.val : ℝ) / p - 1 / 4)

private lemma neg_val_div (p : ℕ) [NeZero p] (c : ZMod p) :
    ∃ k : ℤ, ((-c).val : ℝ) / p = -((c.val : ℝ) / p) + k := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  by_cases h : c = 0
  · exact ⟨0, by simp [h]⟩
  · refine ⟨1, ?_⟩
    rw [ZMod.neg_val, ite_eq_right_iff.2 (fun h' => absurd h' h), Nat.cast_sub (ZMod.val_lt _).le]
    push_cast
    field_simp
    ring

private lemma GR_neg (p : ℕ) [NeZero p] (β : ZMod p × ZMod p) : GR p (-β) = -FR p β := by
  obtain ⟨k, hk⟩ := neg_val_div p β.1
  obtain ⟨l, hl⟩ := neg_val_div p β.2
  unfold GR FR
  simp only [Prod.fst_neg, Prod.snd_neg]
  rw [hk, hl]
  have e1 : -((β.1.val : ℝ) / p) + k + 1 / 4 = -((β.1.val : ℝ) / p - 1 / 4) + (k : ℝ) := by ring
  have e2 : -((β.2.val : ℝ) / p) + l - 1 / 4 = -((β.2.val : ℝ) / p + 1 / 4) + (l : ℝ) := by ring
  rw [e1, e2, R_add_int_left, R_add_int_right, R_neg_neg]

private lemma sum_GR_eq (p : ℕ) [NeZero p] :
    ∑ β ∈ squares p, GR p β = -∑ β ∈ squares p, FR p β := by
  rw [← Finset.sum_neg_distrib]
  refine (Finset.sum_equiv (Equiv.neg (ZMod p × ZMod p)) ?_ ?_).symm
  · intro β
    simp [squares]
  · intro β _
    simp only [Equiv.neg_apply]
    rw [GR_neg]

private lemma sub_quarter_notInt (p : ℕ) (hp : p % 4 = 3) (a : ℕ) (m : ℤ) :
    (a : ℝ) / p - 1 / 4 ≠ m := by
  intro h
  have hp0 : (p : ℝ) ≠ 0 := by
    have : 0 < p := by omega
    exact_mod_cast this.ne'
  have h1 : (4 * (a : ℝ) - p) = 4 * (p * m) := by
    field_simp at h
    linarith
  have h2 : (4 * (a : ℤ) - p) = 4 * (p * m) := by exact_mod_cast h1
  generalize (p : ℤ) * m = q at h2
  omega

private lemma add_quarter_notInt (p : ℕ) (hp : p % 4 = 3) (a : ℕ) (m : ℤ) :
    (a : ℝ) / p + 1 / 4 ≠ m := by
  intro h
  have hp0 : (p : ℝ) ≠ 0 := by
    have : 0 < p := by omega
    exact_mod_cast this.ne'
  have h1 : (4 * (a : ℝ) + p) = 4 * (p * m) := by
    field_simp at h
    linarith
  have h2 : (4 * (a : ℤ) + p) = 4 * (p * m) := by exact_mod_cast h1
  generalize (p : ℤ) * m = q at h2
  omega

private lemma re_term (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) {C : ℂ}
    (hC : ∀ z : ℂ, z ∉ squareLattice.lattice → z - varpi / (2 + 2 * I) ∉ squareLattice.lattice →
      z + varpi / (2 + 2 * I) ∉ squareLattice.lattice →
      1 / (℘[squareLattice] z - I) =
        (1 + I) / (4 * varpi) *
          (cotZ (z / varpi - 1 / (2 + 2 * I)) - cotZ (z / varpi + 1 / (2 + 2 * I))) + C)
    {β : ZMod p × ZMod p} (hβ : β ∈ squares p) :
    ((1 / (x p β - I)) / ((1 + I) / (4 * varpi))).re = FR p β - GR p β + varpi := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hv : (varpi : ℂ) ≠ 0 := varpi_ne_zero
  have hnz : β ≠ 0 := fun h => by subst h; exact zero_notMem_squares p hp hβ
  have hc1 : (1 + I) / (4 * (varpi : ℂ)) ≠ 0 :=
    div_ne_zero one_add_I_ne_zero (mul_ne_zero (by norm_num) hv)
  have h22 : (2 + 2 * I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hu : (1 : ℂ) / (2 + 2 * I) = ((1 / 4 : ℝ) : ℂ) + ((-1 / 4 : ℝ) : ℂ) * I := by
    rw [div_eq_iff h22]; push_cast; ring_nf; simp only [I_sq]; ring
  have hz : ((β.1.val + β.2.val * I) * varpi / p : ℂ)
      = (((β.1.val : ℝ) / p : ℝ) : ℂ) * varpi + (((β.2.val : ℝ) / p : ℝ) : ℂ) * (varpi * I) := by
    push_cast; ring
  have hz1 : ((β.1.val + β.2.val * I) * varpi / p : ℂ) - varpi / (2 + 2 * I)
      = ((((β.1.val : ℝ) / p - 1 / 4 : ℝ)) : ℂ) * varpi
        + ((((β.2.val : ℝ) / p + 1 / 4 : ℝ)) : ℂ) * (varpi * I) := by
    rw [z1_eq]; push_cast; ring
  have hz2 : ((β.1.val + β.2.val * I) * varpi / p : ℂ) + varpi / (2 + 2 * I)
      = ((((β.1.val : ℝ) / p + 1 / 4 : ℝ)) : ℂ) * varpi
        + ((((β.2.val : ℝ) / p - 1 / 4 : ℝ)) : ℂ) * (varpi * I) := by
    rw [z1_eq]; push_cast; ring
  have h0 : ((β.1.val + β.2.val * I) * varpi / p : ℂ) ∉ squareLattice.lattice := by
    rw [hz]
    refine coords_notMem ?_
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := hcon
    apply hnz
    have hpp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have ha : β.1.val = 0 := by
      have h1 : (β.1.val : ℝ) = p * m := by field_simp at hm; linarith
      have h2 : (0 : ℝ) ≤ β.1.val := Nat.cast_nonneg _
      have h3 : (β.1.val : ℝ) < p := by exact_mod_cast ZMod.val_lt β.1
      have h4 : (0 : ℝ) ≤ m := by
        by_contra hneg; push Not at hneg; nlinarith
      have h5 : (m : ℝ) < 1 := by
        by_contra hneg; push Not at hneg; nlinarith
      have h6 : m = 0 := by
        have : (0 : ℤ) ≤ m := by exact_mod_cast h4
        have : m < 1 := by exact_mod_cast h5
        omega
      rw [h6] at h1
      exact_mod_cast (by simpa using h1 : (β.1.val : ℝ) = 0)
    have hb : β.2.val = 0 := by
      have h1 : (β.2.val : ℝ) = p * n := by field_simp at hn; linarith
      have h2 : (0 : ℝ) ≤ β.2.val := Nat.cast_nonneg _
      have h3 : (β.2.val : ℝ) < p := by exact_mod_cast ZMod.val_lt β.2
      have h4 : (0 : ℝ) ≤ n := by
        by_contra hneg; push Not at hneg; nlinarith
      have h5 : (n : ℝ) < 1 := by
        by_contra hneg; push Not at hneg; nlinarith
      have h6 : n = 0 := by
        have : (0 : ℤ) ≤ n := by exact_mod_cast h4
        have : n < 1 := by exact_mod_cast h5
        omega
      rw [h6] at h1
      exact_mod_cast (by simpa using h1 : (β.2.val : ℝ) = 0)
    exact Prod.ext ((ZMod.val_eq_zero _).1 ha) ((ZMod.val_eq_zero _).1 hb)
  have h1 : ((β.1.val + β.2.val * I) * varpi / p : ℂ) - varpi / (2 + 2 * I)
      ∉ squareLattice.lattice := by
    rw [hz1]
    exact coords_notMem (Or.inl (sub_quarter_notInt p hp _))
  have h2 : ((β.1.val + β.2.val * I) * varpi / p : ℂ) + varpi / (2 + 2 * I)
      ∉ squareLattice.lattice := by
    rw [hz2]
    exact coords_notMem (Or.inl (add_quarter_notInt p hp _))
  rw [x_eq, hC _ h0 h1 h2, add_div, mul_div_cancel_left₀ _ hc1, Complex.add_re,
    re_const_div_eq hC, Complex.sub_re]
  have ea : ((β.1.val + β.2.val * I) * varpi / p : ℂ) / varpi - 1 / (2 + 2 * I)
      = ((((β.1.val : ℝ) / p - 1 / 4 : ℝ)) : ℂ)
        + ((((β.2.val : ℝ) / p + 1 / 4 : ℝ)) : ℂ) * I := by
    rw [hu]; push_cast; field_simp; ring
  have eb : ((β.1.val + β.2.val * I) * varpi / p : ℂ) / varpi + 1 / (2 + 2 * I)
      = ((((β.1.val : ℝ) / p + 1 / 4 : ℝ)) : ℂ)
        + ((((β.2.val : ℝ) / p - 1 / 4 : ℝ)) : ℂ) * I := by
    rw [hu]; push_cast; field_simp; ring
  rw [ea, eb, ← R_eq, ← R_eq]
  unfold FR GR
  ring

private lemma psi_eq_neg_one (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) {β : ZMod p × ZMod p}
    (h0 : β ≠ 0) (hn : β ∉ squares p) : psi p β = -1 := by
  have h3 : psi p β ≠ 1 := fun h => hn ((psi_eq_one_iff p hp β).mp h)
  have h4 : psi p β ≠ 0 := fun h => h0 ((psi_eq_zero_iff p hp β).mp h)
  rw [psi_eq_char] at h3 h4 ⊢
  have := quadraticChar_dichotomy (F := ZMod p) (a := β.1 ^ 2 + β.2 ^ 2)
    (fun h => h4 (by rw [h]; simp))
  rcases this with h | h
  · exact absurd h h3
  · exact h

private lemma sum_squares_FR (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ∑ β ∈ squares p, FR p β =
      (p + 1) * varpi / 4 + (1 / 2) * ∑ β : ZMod p × ZMod p, (psi p β : ℝ) * FR p β := by
  have hsq0 : squares p ⊆ Finset.univ.erase (0 : ZMod p × ZMod p) := fun β hβ =>
    Finset.mem_erase.2 ⟨fun h => by subst h; exact zero_notMem_squares p hp hβ, Finset.mem_univ _⟩
  have h1 : ∑ β ∈ squares p, (1 + (psi p β : ℝ)) / 2 * FR p β =
      ∑ β ∈ Finset.univ.erase (0 : ZMod p × ZMod p), (1 + (psi p β : ℝ)) / 2 * FR p β := by
    refine Finset.sum_subset hsq0 ?_
    intro β hβ hn
    rw [psi_eq_neg_one p hp (Finset.mem_erase.1 hβ).1 hn]
    simp
  have h2 : ∑ β ∈ squares p, FR p β = ∑ β ∈ squares p, (1 + (psi p β : ℝ)) / 2 * FR p β := by
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [(psi_eq_one_iff p hp β).2 hβ]
    push_cast
    ring
  have h3 : ∀ β : ZMod p × ZMod p, (1 + (psi p β : ℝ)) / 2 * FR p β =
      (1 / 2) * FR p β + (1 / 2) * ((psi p β : ℝ) * FR p β) := fun β => by ring
  have hS : ∑ β ∈ Finset.univ.erase (0 : ZMod p × ZMod p), FR p β = (p + 1) * varpi / 2 :=
    sum_R_ne_zero p hp
  have hψ0 : ((psi p (0 : ZMod p × ZMod p) : ℤ) : ℝ) * FR p 0 = 0 := by
    rw [(psi_eq_zero_iff p hp 0).2 rfl]; simp
  have hE := Finset.sum_erase (Finset.univ : Finset (ZMod p × ZMod p))
    (f := fun β => (psi p β : ℝ) * FR p β) hψ0
  rw [h2, h1]
  simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hS, hE]
  ring

private lemma card_squares_real (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    (2 * (squares p).card : ℝ) = (p : ℝ) ^ 2 - 1 := by
  have h := card_squares p hp
  have hodd : p % 2 = 1 := by omega
  have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have h2 : p ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hodd]
  have h3 : 2 * (squares p).card = p ^ 2 - 1 := by omega
  have h4 : ((2 * (squares p).card : ℕ) : ℝ) = ((p ^ 2 - 1 : ℕ) : ℝ) := by rw [h3]
  rw [Nat.cast_sub h1] at h4
  push_cast at h4
  exact h4

/-- Roadmap K15 (assembly, `docs/twist-central-value.md` §3bis.3): `A = i (p(p+1)/4 + ε √p S)`,
from K1–K14 (`exists_inv_weierstrassP_sub_I_eq`, `re_const_div_eq`, `conj_A`, `sum_R_ne_zero`,
`L_one_eq_sum_R`, `sum_weight_R_eq`, `psi_eq_one_iff`, `card_squares`, `sum_psi`). -/
theorem A_eq_assembly (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) {L : ℂ → ℂ}
    (hL : IsLFunction p L) :
    A p = I * (p * (p + 1) / 4 + (-1) ^ ((p + 1) / 4) * Real.sqrt p * centralValue p L) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h1pI : (1 + I : ℂ) ≠ 0 := one_add_I_ne_zero
  have hv : (varpi : ℂ) ≠ 0 := varpi_ne_zero
  obtain ⟨C, hC⟩ := exists_inv_weierstrassP_sub_I_eq
  have hc1 : (1 + I) / (4 * (varpi : ℂ)) ≠ 0 :=
    div_ne_zero one_add_I_ne_zero (mul_ne_zero (by norm_num) hv)
  -- real part of `A / c₁`
  have hRe : (A p / ((1 + I) / (4 * varpi))).re =
      ∑ β ∈ squares p, FR p β - ∑ β ∈ squares p, GR p β + (squares p).card * varpi := by
    rw [A_eq_sum, Finset.sum_div, Complex.re_sum,
      Finset.sum_congr rfl (fun β hβ => re_term p hp hC hβ), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [sum_GR_eq, sub_neg_eq_add, ← two_mul] at hRe
  -- `A` is purely imaginary
  have hAre : (A p).re = 0 := by
    have := congrArg Complex.re (conj_A p)
    simp at this
    linarith
  have hA : A p = I * ((A p).im : ℂ) := by
    apply Complex.ext <;> simp [hAre]
  have hAc : A p / ((1 + I) / (4 * varpi)) = ((2 * varpi * (A p).im : ℝ) : ℂ) * (1 + I) := by
    conv_lhs => rw [hA]
    field_simp
    push_cast
    linear_combination (-(2 : ℂ) * varpi * ((A p).im : ℂ)) * I_sq
  rw [hAc] at hRe
  simp at hRe
  -- the `L`-value
  have hK13 := L_one_eq_sum_R p hp hL.1 hL.2
  have hK14 := sum_weight_R_eq p hp
  have hW : (4 * p : ℂ) * L 1 =
      ((2 * (-1) ^ ((p + 1) / 4) * ∑ β : ZMod p × ZMod p, (psi p β : ℝ) * FR p β : ℝ) : ℂ) := by
    change _ = 2 * _ * ∑ β : ZMod p × ZMod p, (psi p β : ℝ) * FR p β at hK14
    rw [← hK14, hK13]
    push_cast
    field_simp
  have hε : (((-1 : ℝ) ^ ((p + 1) / 4) : ℝ) : ℂ) ^ 2 = 1 := by
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hSF := sum_squares_FR p hp
  have hN := card_squares_real p hp
  have hsq : (Real.sqrt p : ℂ) * Real.sqrt p = p := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
  unfold centralValue
  set ε : ℂ := (((-1 : ℝ) ^ ((p + 1) / 4) : ℝ) : ℂ) with hεdef
  set T : ℝ := ∑ β : ZMod p × ZMod p, (psi p β : ℝ) * FR p β with hT
  have hεc : ((-1 : ℂ)) ^ ((p + 1) / 4) = ε := by simp [hεdef]
  rw [hεc]
  push_cast at hW
  rw [hεc] at hW
  have hRe' : (2 * (varpi : ℂ) * (A p).im) =
      2 * (((p : ℂ) + 1) * varpi / 4 + (1 / 2) * (T : ℂ)) + ((p : ℂ) ^ 2 - 1) / 2 * varpi := by
    have := congrArg (fun r : ℝ => (r : ℂ)) hRe
    rw [hSF] at this
    push_cast at this
    have hN' : ((squares p).card : ℂ) = ((p : ℂ) ^ 2 - 1) / 2 := by
      have := congrArg (fun r : ℝ => (r : ℂ)) hN
      push_cast at this
      linear_combination this / 2
    rw [hN'] at this
    linear_combination this
  have hT' : (T : ℂ) = 2 * p * ε * L 1 := by
    linear_combination (-(ε / 2)) * hW + (-(T : ℂ)) * hε
  have e1 : ε * Real.sqrt p * (Real.sqrt p * L 1 / varpi) = ε * p * L 1 / varpi := by
    rw [← hsq]; ring
  rw [e1, hA]
  congr 1
  apply mul_left_cancel₀ (show (2 * (varpi : ℂ)) ≠ 0 from mul_ne_zero two_ne_zero hv)
  have e2 : 2 * (varpi : ℂ) * ((p : ℂ) * (p + 1) / 4 + ε * p * L 1 / varpi) =
      varpi * p * (p + 1) / 2 + 2 * ε * p * L 1 := by
    field_simp
    ring
  rw [e2]
  linear_combination hRe' + hT'

/-- The identity (K): `A = i (p(p+1)/4 + ε √p S)`. -/
theorem A_eq (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) {L : ℂ → ℂ} (hL : IsLFunction p L) :
    A p = I * (p * (p + 1) / 4 + (-1) ^ ((p + 1) / 4) * Real.sqrt p * centralValue p L) :=
  A_eq_assembly p hp hL

/-! ### §4–5: integrality -/

/-- Roadmap T4: `x_β` is the `x`-coordinate of a point of order `p` of `y² = x³ - x`, so a root of
the `p`-division polynomial. Needs the addition formula for `℘`. -/
theorem isRoot_preΨ'_x (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) {β : ZMod p × ZMod p}
    (hβ : β ∈ squares p) : ((W₁.map (Int.castRingHom ℂ)).preΨ' p).eval (x p β) = 0 :=
  isRoot_preΨ'_x_aux p hp hβ

/-- Roadmap T4 + T5 (§5ter): with `r = 1/s`, `v(x_β − r) ≥ 1` at every prime above `2`. Needs `x_β`
to be a root of the `p`-division polynomial and the change of variable `x = μX + r`. -/
theorem twoIntegral_x_sub_div_two (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) {s : ℂ}
    (hs : s ^ 2 = 1 - 2 * I) {β : ZMod p × ZMod p} (hβ : β ∈ squares p) :
    TwoIntegral ((x p β - s⁻¹) / 2) :=
  twoIntegral_sub_div_two_of_isRoot p (by omega) hs (isRoot_preΨ'_x p hp hβ)

private lemma sq_add_one_eq {s : ℂ} (hs : s ^ 2 = 1 - 2 * I) (z : ℂ) :
    z ^ 2 + 1 = (s⁻¹ ^ 2 + 1) *
      (1 + (1 + I) * ((1 - 2 * I) * ((z - s⁻¹) / 2) * ((z - s⁻¹) / 2 + s⁻¹))) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    have := congrArg Complex.re hs
    simp at this
  have hr : s⁻¹ ^ 2 * (1 - 2 * I) = 1 := by
    rw [inv_pow, hs]
    have : (1 - 2 * I) ≠ 0 := by
      rw [← hs]; exact pow_ne_zero 2 hs0
    field_simp
  have hI : I ^ 2 = -1 := I_sq
  generalize s⁻¹ = r at hr
  have hz : z = 2 * ((z - r) / 2) + r := by ring
  generalize (z - r) / 2 = Y at hz
  subst hz
  linear_combination (-Y * (Y + r) * (1 + I)) * hr + (2 * Y * (Y + r)) * hI

private lemma one_add_mul_ne_zero {T : ℂ} (hT : TwoIntegral T) : 1 + (1 + I) * T ≠ 0 := by
  intro h
  have h1I : (1 + I) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
  have : T = -(1 + I)⁻¹ := by
    field_simp
    linear_combination h
  apply not_twoIntegral_inv_one_add_I
  have h2 : (1 + I)⁻¹ = -T := by rw [this]; ring
  rw [h2]; exact hT.neg

private lemma A_eq_sum_inv_sq_add_one (p : ℕ) [Fact p.Prime]
    (hne : ∀ β ∈ squares p, x p β ^ 2 + 1 ≠ 0) :
    A p = ∑ β ∈ squares p, I / (x p β ^ 2 + 1) := by
  have h1 : ∑ β ∈ squares p, 1 / (x p β - I) = ∑ β ∈ squares p, 1 / (-x p β - I) := by
    refine Finset.sum_nbij' rot (fun β => rot (rot (rot β))) ?_ ?_ ?_ ?_ ?_
    · intro a ha; exact rot_mem_squares ha
    · intro a ha; exact rot_mem_squares (rot_mem_squares (rot_mem_squares ha))
    · intro a _; exact rot_four a
    · intro a _; exact rot_four a
    · intro a _; rw [x_rot]; simp
  have h2 : 2 * A p = ∑ β ∈ squares p, 2 * (I / (x p β ^ 2 + 1)) := by
    rw [A_eq_sum, two_mul]
    nth_rewrite 2 [h1]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β hβ => ?_
    have h0 := hne β hβ
    have ha : x p β - I ≠ 0 := by
      intro h; apply h0
      have : x p β = I := by linear_combination h
      rw [this]; simp
    have hb : -x p β - I ≠ 0 := by
      intro h; apply h0
      have : x p β = -I := by linear_combination -h
      rw [this]; simp
    field_simp
    ring_nf
    linear_combination (-2 * I) * I_sq
  rw [← Finset.mul_sum] at h2
  exact mul_left_cancel₀ two_ne_zero h2

private lemma I_div_mul_eq {κ w : ℂ} (hκ : κ ≠ 0) (hw : w ≠ 0) (h : κ * (1 + 3 * I) = 4 * I) :
    I / (κ * w) = (1 + 3 * I) / 4 * w⁻¹ := by
  rw [div_eq_iff (mul_ne_zero hκ hw)]
  field_simp
  linear_combination -h

/-- `A` is algebraic and `v(A²/2) ≥ 0` at every prime above `2` (§5ter: `v(A) = 1/2`), encoded
without valuations: an odd multiple of `A²/2` is an algebraic integer. -/
theorem exists_odd_mul_isIntegral_A_sq_div_two (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3) :
    ∃ d : ℤ, Odd d ∧ IsIntegral ℤ ((d : ℂ) * (A p ^ 2 / 2)) := by
  have hp4 : p % 4 = 3 := by omega
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1 - 2 * I) (by norm_num : 0 < 2)
  have hs0 : s ≠ 0 := by
    rintro rfl
    have := congrArg Complex.re hs
    simp at this
  have hr : s⁻¹ ^ 2 * (1 - 2 * I) = 1 := by
    rw [inv_pow, hs]
    have : (1 - 2 * I) ≠ 0 := by
      rw [← hs]; exact pow_ne_zero 2 hs0
    field_simp
  have hI : I ^ 2 = -1 := I_sq
  have h12 : (1 - 2 * I) ≠ 0 := by
    intro h; rw [h, mul_zero] at hr; exact zero_ne_one hr
  have hκ : (s⁻¹ ^ 2 + 1) ≠ 0 := by
    intro h
    have : s⁻¹ ^ 2 = -1 := by linear_combination h
    rw [this] at hr
    have h2 : (2 : ℂ) = 0 := by linear_combination hI - ((I + 1) / 2) * hr
    norm_num at h2
  have hκI : (s⁻¹ ^ 2 + 1) * (1 + 3 * I) = 4 * I := by
    apply mul_right_cancel₀ h12
    linear_combination (1 + 3 * I) * hr + 2 * hI
  have h12T : TwoIntegral (1 - 2 * I) :=
    twoIntegral_one.sub ((twoIntegral_natCast 2).mul twoIntegral_I)
  have hrT : TwoIntegral s⁻¹ := twoIntegral_inv_of_sq_eq hs
  -- the quantities `T β` and `w β`
  set T : ZMod p × ZMod p → ℂ := fun β =>
    (1 - 2 * I) * ((x p β - s⁻¹) / 2) * ((x p β - s⁻¹) / 2 + s⁻¹) with hTdef
  have hT : ∀ β ∈ squares p, TwoIntegral (T β) := fun β hβ => by
    have hY := twoIntegral_x_sub_div_two p hp4 hs hβ
    exact (h12T.mul hY).mul (hY.add hrT)
  have hw : ∀ β ∈ squares p, 1 + (1 + I) * T β ≠ 0 := fun β hβ =>
    one_add_mul_ne_zero (hT β hβ)
  have hsq : ∀ β, x p β ^ 2 + 1 = (s⁻¹ ^ 2 + 1) * (1 + (1 + I) * T β) :=
    fun β => sq_add_one_eq hs (x p β)
  have hne : ∀ β ∈ squares p, x p β ^ 2 + 1 ≠ 0 := fun β hβ => by
    rw [hsq]; exact mul_ne_zero hκ (hw β hβ)
  have hAg := A_eq_sum_inv_sq_add_one p hne
  obtain ⟨D, hDS, hD⟩ := exists_sum_eq_four_mul p hp4 (squares p)
    (fun β hβ => rot_mem_squares hβ) (zero_notMem_squares p hp4)
    (fun β => I / (x p β ^ 2 + 1)) (fun β => by simp only [x_rot, neg_sq])
  have hgu : ∀ β ∈ squares p, I / (x p β ^ 2 + 1) =
      (1 + 3 * I) / 4 * (1 + (1 + I) * T β)⁻¹ := fun β hβ => by
    have := hw β hβ
    rw [hsq]
    exact I_div_mul_eq hκ this hκI
  have hsum : A p = (1 + 3 * I) *
      ∑ β ∈ D, (1 + (1 + I) * T β)⁻¹ := by
    rw [hAg, hD, Finset.sum_congr rfl fun β hβ => hgu β (hDS hβ), ← Finset.mul_sum]
    ring
  have hW : TwoIntegral (∑ β ∈ D, (1 + (1 + I) * T β)⁻¹) :=
    TwoIntegral.sum _ _ fun β hβ =>
      ((hT β (hDS hβ)).inv_one_add_one_add_I_mul (hw β (hDS hβ)))
  have key : A p ^ 2 / 2 = (-4 + 3 * I) * (∑ β ∈ D, (1 + (1 + I) * T β)⁻¹) ^ 2 := by
    rw [hsum]
    linear_combination (9 / 2 * (∑ β ∈ D, (1 + (1 + I) * T β)⁻¹) ^ 2) * hI
  have hfin : TwoIntegral (A p ^ 2 / 2) := by
    rw [key]
    have h3 : TwoIntegral (-4 + 3 * I) := by
      have := (twoIntegral_intCast (-4)).add ((twoIntegral_natCast 3).mul twoIntegral_I)
      simpa using this
    exact h3.mul (hW.pow 2)
  exact hfin

/-! ### Non-vanishing -/


/-- A rational `q` with `p q² ∈ ℤ`, `p` prime, is an integer (its denominator `d` has `d² ∣ p`).
Not used by the main proof any more; kept because `Verify.lean` lists it. -/
theorem exists_int_of_mul_sq {p : ℕ} (hp : p.Prime) {q : ℚ} {z : ℤ} (h : (p : ℚ) * q ^ 2 = z) :
    ∃ n : ℤ, q = n := by
  refine ⟨q.num, ((Rat.den_eq_one_iff q).1 ?_).symm⟩
  have hd : (q.den : ℚ) ≠ 0 := by positivity
  have h1 : (p : ℤ) * q.num ^ 2 = z * q.den ^ 2 := by
    have : (p : ℚ) * q.num ^ 2 = z * q.den ^ 2 := by
      rw [← Rat.mul_den_eq_num, mul_pow, ← mul_assoc, h]
    exact_mod_cast this
  have h2 : q.den ^ 2 ∣ p * q.num.natAbs ^ 2 :=
    ⟨z.natAbs, by simpa [Int.natAbs_mul, Int.natAbs_pow, mul_comm] using congrArg Int.natAbs h1⟩
  have h3 : q.den ^ 2 ∣ p := (Nat.Coprime.pow 2 2 q.reduced.symm).dvd_of_dvd_mul_right h2
  rcases hp.eq_one_or_self_of_dvd _ ((dvd_pow_self _ two_ne_zero).trans h3) with h4 | h4
  · exact h4
  · rw [h4] at h3
    have := Nat.le_of_dvd hp.pos h3
    nlinarith [hp.two_le]


/-- The central value does not vanish for `p ≡ 3 (mod 8)`. -/
theorem centralValue_ne_zero (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3) {L : ℂ → ℂ}
    (hL : IsLFunction p L) : centralValue p L ≠ 0 := by
  intro h0
  have hK := A_eq p (by omega) hL
  rw [h0, mul_zero, add_zero] at hK
  obtain ⟨d, hd, hdint⟩ := exists_odd_mul_isIntegral_A_sq_div_two p hp
  set k := (p + 1) / 4 with hk
  have hk4 : p + 1 = 4 * k := by omega
  have hkodd : k % 2 = 1 := by omega
  have hm : (p : ℂ) * (p + 1) / 4 = ((p * k : ℕ) : ℂ) := by
    have : (p : ℂ) + 1 = ((4 * k : ℕ) : ℂ) := by rw [← hk4]; push_cast; ring
    rw [this]; push_cast; ring
  rw [hm] at hK
  have hq : (d : ℂ) * (A p ^ 2 / 2) = ((-((d : ℚ) * ((p * k : ℕ) : ℚ) ^ 2) / 2 : ℚ) : ℂ) := by
    rw [hK]; push_cast; ring_nf; simp only [I_sq]; ring
  rw [hq] at hdint
  have hint' := (isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).1 hdint
  obtain ⟨N, hN⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint'
  simp only [algebraMap_int_eq, eq_intCast] at hN
  have hZ : (d : ℤ) * ((p : ℤ) * k) ^ 2 = -2 * N := by
    have : (((d : ℤ) * ((p : ℤ) * k) ^ 2 : ℤ) : ℚ) = ((-2 * N : ℤ) : ℚ) := by
      push_cast at hN ⊢; linarith
    exact_mod_cast this
  have hpodd : Odd (p : ℤ) := by rw [Int.odd_iff]; omega
  have hkodd' : Odd (k : ℤ) := by rw [Int.odd_iff]; omega
  have hodd : Odd ((d : ℤ) * ((p : ℤ) * k) ^ 2) := hd.mul ((hpodd.mul hkodd').pow)
  rw [hZ] at hodd
  exact (Int.not_even_iff_odd.2 hodd) ⟨-N, by ring⟩

end WeakBSD32a.TwistCentralValue
