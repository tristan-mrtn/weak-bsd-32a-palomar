module

public import Mathlib

/-!
# Challenge: weak BSD for `y² = x³ - p²x`
-/

/-- **Weak BSD for the curves `E_p : y² = x³ - p²x`, for infinitely many primes `p ≡ 3 (mod 8)`.**

For a prime `p`, let `E_p` be the elliptic curve `y² = x³ - p²x` over `ℚ`, given by the Weierstrass
data `⟨0, 0, 0, -p², 0⟩`. The statement says that the set of primes `p` with `p ≡ 3 (mod 8)` such that all
of the following hold is infinite:

* there is an entire function `L : ℂ → ℂ` agreeing with Mathlib's `WeierstrassCurve.LSeries` of
  `E_p` on the half-plane `Re s > 3/2` (an analytic continuation of the L-series to all of `ℂ`);
* every such entire function has `L 1 ≠ 0`, that is, the central value of the L-function does not
  vanish (this is independent of the choice of the continuation, which is unique anyway);
* the group of rational points of `E_p` is finite (so its rank is `0`).

Thus the rank-zero direction of the weak BSD conjecture (`L(E, 1) ≠ 0 → rank 0`) holds for
infinitely many members of the family, in the congruence class `p ≡ 3 (mod 8)`. -/
public theorem WeakBSD32a.weak_bsd_32a :
    {p : ℕ | p.Prime ∧ p % 8 = 3 ∧
      ((∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re →
          L s = (⟨0, 0, 0, -(p : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LSeries s) ∧
        (∀ L : ℂ → ℂ, (Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re →
          L s = (⟨0, 0, 0, -(p : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LSeries s) → L 1 ≠ 0) ∧
        Finite (⟨0, 0, 0, -(p : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).toAffine.Point)}.Infinite := by
  sorry
