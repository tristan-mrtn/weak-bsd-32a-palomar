/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
module

public import WeakBSD32a.LSeriesBridge
public import WeakBSD32a.Descent

@[expose] public section

/-!
# Weak BSD for infinitely many curves

For every prime `p ≡ 3 (mod 8)`, the curve `E_p : y² = x³ - p²x` has `L(E_p, 1) ≠ 0` and
finitely many rational points, and there are infinitely many such primes (`docs/roadmap.md`).

`L` is Mathlib's `WeierstrassCurve.LSeries`. Its value at `1` is that of any entire function
equal to it on `3/2 < re s`.

## Inputs (all proved)

`finite_point` is proved (`WeakBSD32a.Descent`, `docs/descent.md`). Mathlib's `L`-series of `E_p`
is the twisted series `∑ (p/n) aₙ n⁻ˢ` (`WeakBSD32a.LSeriesBridge`, `docs/lseries-bridge.md`), and
`L(E_p, 1) ≠ 0` is `WeakBSD32a.TwistCentralValue.centralValue_ne_zero`
(`docs/twist-central-value.md`, identity (K) included).
-/

open Complex WeakBSD32a.TwistCentralValue

namespace WeakBSD32a.InfiniteFamily

/-- `L` continues the `L`-series of `W` to an entire function. -/
def IsContinuation (W : WeierstrassCurve ℚ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = W.LSeries s

/-- The weak BSD statement in rank `0`: the `L`-series continues to an entire function, it does
not vanish at `1`, and `W(ℚ)` is finite. -/
def WeakBSDRankZero (W : WeierstrassCurve ℚ) : Prop :=
  (∃ L, IsContinuation W L) ∧ (∀ L, IsContinuation W L → L 1 ≠ 0) ∧ Finite W.toAffine.Point

/-! ### Inputs -/

/-- `E_p(ℚ) = {O, (0,0), (±p, 0)}` for `p ≡ 3 (mod 8)`, by `2`-isogeny descent
(`WeakBSD32a.Descent`). -/
theorem finite_point (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3) :
    Finite (curve p).toAffine.Point := by
  classical
  let f : (curve p).toAffine.Point → Option (ℚ × ℚ)
    | .zero => none
    | @WeierstrassCurve.Affine.Point.some _ _ _ x y _ => some (x, y)
  have hf : Function.Injective f := by
    rintro (_ | ⟨_⟩) (_ | ⟨_⟩) e <;> simp_all [f]
  have hrange : Set.range f ⊆ {none, some (0, 0), some ((p : ℚ), 0), some (-(p : ℚ), 0)} := by
    rintro _ ⟨_ | @⟨x, y, h⟩, rfl⟩
    · simp [f]
    have heq := (WeierstrassCurve.Affine.equation_iff ..).1 h.1
    simp only [curve] at heq
    have hy : y = 0 := Descent.eq_zero_of_sq_eq (x := x) (Fact.out) hp (by linear_combination heq)
    subst hy
    have : x * (x - p) * (x + p) = 0 := by linear_combination -heq
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · simp [f, h]
      · simp [f, show x = p by linear_combination h]
    · simp [f, show x = -p by linear_combination h]
  have : Finite (Set.range f) := ((Set.toFinite _).subset hrange).to_subtype
  exact Finite.of_injective_finite_range hf

/-! ### The analytic side -/

theorem isLFunction_iff (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (L : ℂ → ℂ) :
    IsContinuation (curve p) L ↔ IsLFunction p L := by
  refine and_congr_right fun _ => forall_congr' fun s => imp_congr_right fun hs => ?_
  rw [LSeries_curve_eq p (by omega) s]

theorem L_one_ne_zero (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3) {L : ℂ → ℂ}
    (hL : IsContinuation (curve p) L) : L 1 ≠ 0 := by
  have hp4 : p % 4 = 3 := by omega
  intro h
  exact centralValue_ne_zero p hp ((isLFunction_iff p hp4 L).1 hL) (by simp [centralValue, h])

/-! ### The theorem -/

theorem weakBSDRankZero (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3) : WeakBSDRankZero (curve p) :=
  have hp4 : p % 4 = 3 := by omega
  ⟨(exists_continuation p hp4).imp fun L hL => (isLFunction_iff p hp4 L).2 hL,
    fun _ hL => L_one_ne_zero p hp hL, finite_point p hp⟩

/-- **Weak BSD for infinitely many curves.** There are infinitely many primes `p` such that
`E_p : y² = x³ - p²x` satisfies the weak BSD statement in rank `0`. -/
theorem infinite_setOf_weakBSDRankZero :
    {p : ℕ | p.Prime ∧ WeakBSDRankZero (curve p)}.Infinite := by
  have h3 : IsUnit (3 : ZMod 8) := by decide
  refine (Nat.infinite_setOfPred_prime_and_eq_mod h3).mono ?_
  rintro p ⟨hp, h⟩
  refine ⟨hp, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have h8 : p % 8 = 3 := by
    have h3v : ZMod.val (3 : ZMod 8) = 3 := by decide
    simpa [ZMod.val_natCast] using (congrArg ZMod.val h).trans h3v
  exact weakBSDRankZero p h8

end WeakBSD32a.InfiniteFamily
