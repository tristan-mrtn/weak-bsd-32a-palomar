/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
module

public import Mathlib
public import WeakBSD32a.SquareLattice

@[expose] public section

/-!
# Division values of `℘` and the rotation sum

The sum `A p` over the squares of `(ℤ[i]/p)ˣ` of `1 / (℘(βϖ/p) - i)` (docs/twist-central-value.md,
roadmap T7a, T7b), the rotation `β ↦ iβ` and the fact that a rotation-invariant sum is four
times a sum over a set of orbit representatives.
-/

open Complex
open scoped PeriodPair

namespace WeakBSD32a.TwistCentralValue

/-- The squares of `(ℤ[i]/p)ˣ`, as pairs `(a, b)` for `a + bi`: `(a² + b²)^((p-1)/2) = 1`. -/
def squares (p : ℕ) [NeZero p] : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun β => (β.1 ^ 2 + β.2 ^ 2) ^ ((p - 1) / 2) = 1

/-- `A p = ∑_{(β/p)₂ = 1} 1 / (℘(βϖ/p) - i)`. -/
noncomputable def A (p : ℕ) [NeZero p] : ℂ :=
  ∑ β ∈ squares p,
    1 / (℘[squareLattice] ((β.1.val + β.2.val * I) * varpi / p) - I)

/-- `x β = ℘(βϖ/p)` for `β = a + bi`, `(a, b) ∈ (ZMod p)²`. -/
noncomputable def x (p : ℕ) [NeZero p] (β : ZMod p × ZMod p) : ℂ :=
  ℘[squareLattice] ((β.1.val + β.2.val * I) * varpi / p)

theorem x_eq (p : ℕ) [NeZero p] (β : ZMod p × ZMod p) :
    x p β = ℘[squareLattice] ((β.1.val + β.2.val * I) * varpi / p) := by
  unfold x
  rfl

theorem A_eq_sum (p : ℕ) [NeZero p] : A p = ∑ β ∈ squares p, 1 / (x p β - I) := by
  unfold A x
  rfl

/-- Multiplication by `i`: `a + bi ↦ -b + ai`. -/
def rot {p : ℕ} (β : ZMod p × ZMod p) : ZMod p × ZMod p := (-β.2, β.1)

theorem x_rot (p : ℕ) [NeZero p] (β : ZMod p × ZMod p) : x p (rot β) = -x p β := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have key : ∃ k : ℤ, ((-β.2).val : ℂ) = -(β.2.val : ℂ) + k * p ∧ (k = 0 ∨ k = 1) := by
    by_cases h : β.2 = 0
    · exact ⟨0, by simp [h], Or.inl rfl⟩
    · refine ⟨1, ?_, Or.inr rfl⟩
      rw [ZMod.neg_val, ite_eq_right_iff.2 (fun h' => absurd h' h), Nat.cast_sub (ZMod.val_lt _).le]
      push_cast; ring
  obtain ⟨k, hk, hk01⟩ := key
  have hmem : (k * varpi : ℂ) ∈ squareLattice.lattice := by
    rcases hk01 with rfl | rfl
    · simp
    · simpa using varpi_mem_squareLattice
  have : (((rot β).1.val + (rot β).2.val * I) * varpi / p : ℂ)
      = I * ((β.1.val + β.2.val * I) * varpi / p) + ((k * varpi : ℂ) : ℂ) := by
    simp only [rot]
    rw [hk]
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  unfold x
  rw [this]
  have := squareLattice.weierstrassP_add_coe (I * ((β.1.val + β.2.val * I) * varpi / p))
    ⟨_, hmem⟩
  simp only at this
  rw [this, weierstrassP_I_mul]

theorem rot_mem_squares {p : ℕ} [NeZero p] {β : ZMod p × ZMod p} (h : β ∈ squares p) :
    rot β ∈ squares p := by
  simp only [squares, Finset.mem_filter, Finset.mem_univ, true_and, rot] at h ⊢
  rw [neg_sq, add_comm]; exact h

theorem neg_swap_mem_squares {p : ℕ} [NeZero p] {β : ZMod p × ZMod p} (h : β ∈ squares p) :
    ((-β.2, -β.1) : ZMod p × ZMod p) ∈ squares p := by
  simp only [squares, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  rw [neg_sq, neg_sq, add_comm]; exact h

theorem zero_notMem_squares (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    ((0, 0) : ZMod p × ZMod p) ∉ squares p := by
  simp only [squares, Finset.mem_filter, Finset.mem_univ, true_and]
  have : (p - 1) / 2 ≠ 0 := by
    have := (Fact.out : p.Prime).two_le
    omega
  simp [this]

theorem rot_rot {p : ℕ} (β : ZMod p × ZMod p) : rot (rot β) = -β := by
  ext <;> simp [rot]

theorem rot_four {p : ℕ} (β : ZMod p × ZMod p) : rot (rot (rot (rot β))) = β := by
  simp [rot]

/-- A sum over a rotation-stable set, of a rotation-invariant function, is four times a sum. -/
theorem exists_sum_eq_four_mul (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (S : Finset (ZMod p × ZMod p)) (hS : ∀ β ∈ S, rot β ∈ S)
    (h0 : ((0, 0) : ZMod p × ZMod p) ∉ S)
    (g : ZMod p × ZMod p → ℂ) (hg : ∀ β, g (rot β) = g β) :
    ∃ D ⊆ S, ∑ β ∈ S, g β = 4 * ∑ β ∈ D, g β := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    have := (Fact.out : p.Prime).two_le
    omega
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨β, hβ⟩
    · exact ⟨∅, by simp, by simp⟩
    have hβ0 : β ≠ (0, 0) := fun h => h0 (h ▸ hβ)
    set O : Finset (ZMod p × ZMod p) := {β, rot β, rot (rot β), rot (rot (rot β))} with hO
    have hh : ∀ c : ZMod p, c = -c → c = 0 := by
      intro c h
      have : (2 : ZMod p) * c = 0 := by linear_combination h
      exact (mul_eq_zero.1 this).resolve_left h2
    have hmemO : ∀ γ, γ ∈ O ↔ γ = β ∨ γ = rot β ∨ γ = rot (rot β) ∨ γ = rot (rot (rot β)) := by
      intro γ; simp [hO]
    have hinj : ∀ x y : ZMod p × ZMod p, rot x = rot y → x = y := by
      intro x y h
      calc x = rot (rot (rot (rot x))) := (rot_four x).symm
        _ = rot (rot (rot (rot y))) := by rw [h]
        _ = y := rot_four y
    have n1 : rot β ≠ β := by
      intro h
      obtain ⟨a, b⟩ := β
      simp only [rot, Prod.mk.injEq] at h
      apply hβ0
      have ha : a = 0 := hh a (by linear_combination h.2 - h.1)
      exact Prod.ext ha (by simp [← h.2, ha])
    have n2 : rot (rot β) ≠ β := by
      intro h
      rw [rot_rot] at h
      apply hβ0
      obtain ⟨a, b⟩ := β
      simp only [Prod.neg_mk, Prod.mk.injEq] at h
      exact Prod.ext (hh a h.1.symm) (hh b h.2.symm)
    have n3 : rot (rot (rot β)) ≠ β := fun h => n1 (by have := congrArg rot h; rw [rot_four] at this; exact this.symm)
    have n4 : rot β ≠ rot (rot β) := fun h => n1 (hinj _ _ h).symm
    have n5 : rot β ≠ rot (rot (rot β)) := fun h => n2 (hinj _ _ h).symm
    have n6 : rot (rot β) ≠ rot (rot (rot β)) := fun h => n4 (hinj _ _ h)
    have hOsum : ∑ γ ∈ O, g γ = 4 * g β := by
      rw [hO, Finset.sum_insert (by simp [n1.symm, n2.symm, n3.symm]),
        Finset.sum_insert (by simp [n4, n5]), Finset.sum_pair n6, hg, hg, hg, hg, hg, hg]
      ring
    have hOS : O ⊆ S := by
      intro γ hγ
      rw [hmemO] at hγ
      have h1 := hS _ hβ
      have h2' := hS _ h1
      have h3 := hS _ h2'
      rcases hγ with rfl | rfl | rfl | rfl <;> assumption
    have hβO : β ∈ O := (hmemO _).2 (Or.inl rfl)
    have hOstable : ∀ γ, rot γ ∈ O → γ ∈ O := by
      intro γ hγ
      have e := rot_four γ
      rw [hmemO] at hγ ⊢
      rcases hγ with h | h | h | h <;> rw [h] at e <;> try simp only [rot_four] at e
      · exact Or.inr (Or.inr (Or.inr e.symm))
      · exact Or.inl e.symm
      · exact Or.inr (Or.inl e.symm)
      · exact Or.inr (Or.inr (Or.inl e.symm))
    have hlt : S \ O ⊂ S := Finset.sdiff_ssubset hOS ⟨β, hβO⟩
    obtain ⟨D, hDS, hD⟩ := ih (S \ O) hlt
      (fun γ hγ => by
        rw [Finset.mem_sdiff] at hγ ⊢
        exact ⟨hS _ hγ.1, fun h => hγ.2 (hOstable _ h)⟩)
      (fun h => h0 (Finset.mem_sdiff.1 h).1)
    have hβD : β ∉ D := fun h => (Finset.mem_sdiff.1 (hDS h)).2 hβO
    refine ⟨insert β D, ?_, ?_⟩
    · intro γ hγ
      rcases Finset.mem_insert.1 hγ with rfl | h
      · exact hβ
      · exact (Finset.mem_sdiff.1 (hDS h)).1
    · rw [Finset.sum_insert hβD, ← Finset.sum_sdiff hOS, hD, hOsum]
      ring
