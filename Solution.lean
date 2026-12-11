module

public import WeakBSD32a

/-- **Weak BSD for the curves `E_p : y² = x³ - p²x`, for infinitely many primes `p ≡ 3 (mod 8)`.**
See `Challenge.lean` for the statement in plain English; the proof applies
`WeakBSD32a.InfiniteFamily.weakBSDRankZero` to the primes `p ≡ 3 (mod 8)`, which are infinitely
many by Dirichlet's theorem. -/
public theorem WeakBSD32a.weak_bsd_32a :
    {p : ℕ | p.Prime ∧ p % 8 = 3 ∧
      ((∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re →
          L s = (⟨0, 0, 0, -(p : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LSeries s) ∧
        (∀ L : ℂ → ℂ, (Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re →
          L s = (⟨0, 0, 0, -(p : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LSeries s) → L 1 ≠ 0) ∧
        Finite (⟨0, 0, 0, -(p : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).toAffine.Point)}.Infinite := by
  have h3 : IsUnit (3 : ZMod 8) := by decide
  refine (Nat.infinite_setOfPred_prime_and_eq_mod h3).mono ?_
  rintro p ⟨hp, h⟩
  have : Fact p.Prime := ⟨hp⟩
  have h8 : p % 8 = 3 := by
    have h3v : ZMod.val (3 : ZMod 8) = 3 := by decide
    simpa [ZMod.val_natCast] using (congrArg ZMod.val h).trans h3v
  exact ⟨hp, h8, WeakBSD32a.InfiniteFamily.weakBSDRankZero p h8⟩
