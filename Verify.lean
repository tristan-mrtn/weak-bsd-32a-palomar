module

import WeakBSD32a
import Solution

/-!
# Finished theorems and the frozen main statement

Every declaration listed here must be proved without `sorry` and use only the axioms `propext`,
`Classical.choice` and `Quot.sound`. Otherwise `scripts/check_axioms.sh` (run by the CI) fails.
-/

open WeakBSD32a

-- §1 of docs/twist-central-value.md: the square lattice
#print axioms TwistCentralValue.varpi_pos
#print axioms TwistCentralValue.squareLattice

-- docs/continuation.md: `L(E_p, s)` continues to an entire function
#print axioms TwistCentralValue.exists_continuation

-- docs/hecke-gauss.md: Hecke relations for `coeff`, and Gauss's count of points on `y² = x³ - x`
#print axioms InfiniteFamily.coeff_mul
#print axioms InfiniteFamily.coeff_prime_pow
#print axioms InfiniteFamily.coeff_two_pow
#print axioms InfiniteFamily.trace_eq_coeff

-- §4: a rational `q` with `p q² ∈ ℤ` is an integer
#print axioms TwistCentralValue.exists_int_of_mul_sq

-- docs/twist-central-value.md §5bis–5quater: the 2-adic estimate of `A` (an odd multiple of `A²/2` is integral)
#print axioms TwistCentralValue.exists_odd_mul_isIntegral_A_sq_div_two
#print axioms TwistCentralValue.weierstrassP_Q

-- docs/twist-central-value.md §3, §3bis: identity (K) and the non-vanishing of L(E_p, 1)
#print axioms TwistCentralValue.A_eq
#print axioms TwistCentralValue.centralValue_ne_zero

-- the main theorem
#print axioms InfiniteFamily.infinite_setOf_weakBSDRankZero
#print axioms WeakBSD32a.weak_bsd_32a

/-! ### The main statement has not changed

The expected type is written out in full, with every definition of this project unfolded:
changing `curve`, `IsContinuation`, `WeakBSDRankZero` or the theorem breaks this check. -/

example :
    {p : ℕ | p.Prime ∧
      ((∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re →
          L s = (⟨0, 0, 0, -(p : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LSeries s) ∧
        (∀ L : ℂ → ℂ, (Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re →
          L s = (⟨0, 0, 0, -(p : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LSeries s) → L 1 ≠ 0) ∧
        Finite (⟨0, 0, 0, -(p : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).toAffine.Point)}.Infinite :=
  InfiniteFamily.infinite_setOf_weakBSDRankZero

/-- The statement compared by Palomar (`Challenge.lean`): the same, restricted to `p ≡ 3 (mod 8)`. -/
example :
    {p : ℕ | p.Prime ∧ p % 8 = 3 ∧
      ((∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re →
          L s = (⟨0, 0, 0, -(p : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LSeries s) ∧
        (∀ L : ℂ → ℂ, (Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re →
          L s = (⟨0, 0, 0, -(p : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LSeries s) → L 1 ≠ 0) ∧
        Finite (⟨0, 0, 0, -(p : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).toAffine.Point)}.Infinite :=
  WeakBSD32a.weak_bsd_32a
