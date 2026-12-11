/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
module

public import Mathlib

@[expose] public section

/-!
# The theta kernel of `y² = x³ - x`

The curve `E : y² = x³ - x` (LMFDB 32.a3) has complex multiplication by `ℤ[i]`, and its
`L`-function is a Hecke `L`-function. Its theta series factors as a product of two
one-variable theta series that Mathlib already has, as Hurwitz zeta kernels:

* `F t = oddKernel (1/4) (16 t) * evenKernel (1/2) (4 t)`,
* `G t = sinKernel (1/4) (t / 16) * cosKernel (1/2) (t / 4)`.

Expanding the product, `F t = ½ ∑ aₙ exp (-2πnt)`, where `aₙ` is `coeff n`, half the sum of
`a` over the pairs `(a, b)` with `a ≡ 1 (mod 4)`, `b` odd and `a² + b² = 2n`.
Then `aₚ = p + 1 - #E(𝔽ₚ)`; this is checked numerically in `scripts/check_kernels.py`.
-/

open HurwitzZeta

namespace WeakBSD32a

/-- The theta kernel of `y² = x³ - x`: `F t = ½ ∑ aₙ exp (-2πnt)`. -/
noncomputable def F (t : ℝ) : ℝ :=
  oddKernel ((1 / 4 : ℝ) : UnitAddCircle) (16 * t) *
    evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (4 * t)

/-- The dual kernel, with `F (1 / t) = t ^ 2 / 128 * G t`. -/
noncomputable def G (t : ℝ) : ℝ :=
  sinKernel ((1 / 4 : ℝ) : UnitAddCircle) (t / 16) *
    cosKernel ((1 / 2 : ℝ) : UnitAddCircle) (t / 4)

/-- The pairs `(a, b)` with `a ≡ 1 (mod 4)`, `b` odd and `a² + b² = 2n`. -/
def reps (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(2 * n : ℤ)) (2 * n)) ×ˢ (Finset.Icc (-(2 * n : ℤ)) (2 * n))).filter
    fun p => p.1 % 4 = 1 ∧ p.2 % 2 = 1 ∧ p.1 ^ 2 + p.2 ^ 2 = 2 * n

/-- The `n`-th coefficient of the `L`-series of `y² = x³ - x`. -/
def coeff (n : ℕ) : ℤ := (∑ p ∈ reps n, p.1) / 2

-- sanity checks against LMFDB 32.a3: a₅ = -2, a₁₃ = 6, a₁₇ = 2, a₂₉ = -10, a₃ = a₇ = 0
example : coeff 1 = 1 ∧ coeff 3 = 0 ∧ coeff 5 = -2 ∧ coeff 7 = 0 ∧ coeff 9 = -3 ∧
    coeff 13 = 6 ∧ coeff 17 = 2 ∧ coeff 29 = -10 := by decide +kernel

end WeakBSD32a
