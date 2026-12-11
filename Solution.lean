module

public import WeakBSD32a

/-- **Weak BSD for the curves `E_p : y² = x³ - p²x`, for infinitely many primes `p`.**
See `Challenge.lean` for the statement in plain English; the proof is
`WeakBSD32a.InfiniteFamily.infinite_setOf_weakBSDRankZero`. -/
public theorem WeakBSD32a.weak_bsd_32a :
    {p : ℕ | p.Prime ∧
      ((∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re →
          L s = (⟨0, 0, 0, -(p : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LSeries s) ∧
        (∀ L : ℂ → ℂ, (Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re →
          L s = (⟨0, 0, 0, -(p : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LSeries s) → L 1 ≠ 0) ∧
        Finite (⟨0, 0, 0, -(p : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).toAffine.Point)}.Infinite :=
  WeakBSD32a.InfiniteFamily.infinite_setOf_weakBSDRankZero
