/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
module

public import WeakBSD32a.Basic

@[expose] public section

/-!
# Analytic continuation of `L(E_p, s)`

The twisted series `L(E_p, s) = ∑ (p/n) aₙ n⁻ˢ` continues to an entire function
(`exists_continuation`). The paper proof is `docs/continuation.md`.

The theta kernel of `E` is `oddKernel (1/4) (16t) · evenKernel (1/2) (4t)` (`WeakBSD32a.F`).
For `E_p` we split `a ≡ 1 (mod 4)` and `b` odd into classes mod `4p` and `2p`, and weight each
class by `((a² + b²)/2 / p)`, which only depends on `a, b mod p`:
`theta p t = ∑ᵢⱼ wᵢⱼ oddKernel ((4i+1)/4p) (16p²t) · evenKernel ((2j+1)/2p) (4p²t)`.
Mathlib's functional equations of the four Hurwitz kernels give, term by term,
`theta p (1/t) = t² / (128 p⁴) · dual p t`, with `dual` the same sum of `sinKernel · cosKernel`,
and all terms decay exponentially. So `(theta p, dual p)` is a strong FE-pair, its Mellin transform
`Λ` is entire, and `L = 2p (2π)ˢ Λ / Γ` is entire.

Expanding the product as a sum over pairs `(a, b)` and grouping by `n = (a² + b²)/2` gives
`2p · theta p t = ∑ (p/n) aₙ e^{-2πnt}` (`hasSum_theta`; quadratic reciprocity, since
`n ≡ 1 (mod 4)`). The series converges absolutely for `re s > 3/2` (`summable_twist`, by
comparison with `∑ ‖x‖^{-k}` over `ℤ²`), so `Λ` is `(2p)⁻¹ (2π)⁻ˢ Γ(s) L(E_p, s)` there
(`mellin_theta`). The file is `sorry`-free.
-/

open HurwitzZeta Complex Set Filter Asymptotics

namespace WeakBSD32a.TwistContinuation

variable (p : ℕ)

/-- The weight `((a² + b²)/2 / p)` of the class `a ≡ 4i+1 (mod 4p)`, `b ≡ 2j+1 (mod 2p)`. -/
def weight (i j : ℕ) : ℤ := jacobiSym (((4 * i + 1) ^ 2 + (2 * j + 1) ^ 2 : ℤ) / 2) p

/-- The theta kernel of `E_p`: `2p · theta p t = ∑ (p/n) aₙ e^{-2πnt}`. -/
noncomputable def theta (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p, (weight p i j : ℝ) *
    (oddKernel (((4 * i + 1 : ℝ) / (4 * p) : ℝ) : UnitAddCircle) (16 * p ^ 2 * t) *
      evenKernel (((2 * j + 1 : ℝ) / (2 * p) : ℝ) : UnitAddCircle) (4 * p ^ 2 * t))

/-- The dual kernel: `theta p (1/t) = t² / (128 p⁴) · dual p t`. -/
noncomputable def dual (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p, (weight p i j : ℝ) *
    (sinKernel (((4 * i + 1 : ℝ) / (4 * p) : ℝ) : UnitAddCircle) (t / (16 * p ^ 2)) *
      cosKernel (((2 * j + 1 : ℝ) / (2 * p) : ℝ) : UnitAddCircle) (t / (4 * p ^ 2)))

/-! ### The functional equation -/

theorem rpow_key {y : ℝ} (hy : 0 < y) :
    1 / (4 * y) ^ (3 / 2 : ℝ) * (1 / y ^ (1 / 2 : ℝ)) = 1 / (8 * y ^ 2) := by
  have h4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hy2 : y ^ (3 / 2 : ℝ) * y ^ (1 / 2 : ℝ) = y ^ 2 := by
    rw [← Real.rpow_add hy]
    norm_num
  rw [Real.mul_rpow (by norm_num) hy.le, h4, div_mul_div_comm, one_mul, mul_assoc, hy2]

theorem theta_one_div {p : ℕ} (hp : p ≠ 0) {t : ℝ} (ht : 0 < t) :
    theta p (1 / t) = t ^ 2 / (128 * p ^ 4) * dual p t := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have hy : 0 < 4 * (p : ℝ) ^ 2 / t := by positivity
  unfold theta dual
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [oddKernel_functional_equation, evenKernel_functional_equation]
  have e1 : 1 / (16 * (p : ℝ) ^ 2 * (1 / t)) = t / (16 * p ^ 2) := by field_simp
  have e2 : 1 / (4 * (p : ℝ) ^ 2 * (1 / t)) = t / (4 * p ^ 2) := by field_simp
  have e3 : 16 * (p : ℝ) ^ 2 * (1 / t) = 4 * (4 * p ^ 2 / t) := by ring
  have e4 : 4 * (p : ℝ) ^ 2 * (1 / t) = 4 * p ^ 2 / t := by ring
  rw [e1, e2, e3, e4]
  have k := rpow_key hy
  calc _ = (weight p i j : ℝ) * (sinKernel (((4 * i + 1 : ℝ) / (4 * p) : ℝ) : UnitAddCircle)
          (t / (16 * p ^ 2)) * cosKernel (((2 * j + 1 : ℝ) / (2 * p) : ℝ) : UnitAddCircle)
          (t / (4 * p ^ 2))) * (1 / (4 * (4 * p ^ 2 / t)) ^ (3 / 2 : ℝ) *
          (1 / (4 * p ^ 2 / t) ^ (1 / 2 : ℝ))) := by ring
    _ = _ := by
      rw [k]
      field_simp
      ring

/-! ### Decay and continuity -/

theorem isBigO_one_of_sub {f : ℝ → ℝ} {c q : ℝ} (hq : 0 < q)
    (h : (f · - c) =O[atTop] (fun x => Real.exp (-q * x))) : f =O[atTop] (fun _ => (1 : ℝ)) := by
  have h1 : (fun x => Real.exp (-q * x)) =O[atTop] (fun _ => (1 : ℝ)) := by
    simpa using (isLittleO_exp_neg_mul_rpow_atTop hq 0).isBigO
  simpa using (h.trans h1).add (isBigO_const_one ℝ c atTop)

theorem isBigO_prod {K₁ K₂ : ℝ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h₁ : ∃ q, 0 < q ∧ K₁ =O[atTop] fun x => Real.exp (-q * x))
    (h₂ : K₂ =O[atTop] fun _ => (1 : ℝ)) (r : ℝ) :
    (fun t => K₁ (c₁ * t) * K₂ (c₂ * t)) =O[atTop] (· ^ r) := by
  obtain ⟨q, hq, h₁⟩ := h₁
  have t₁ : (fun t => K₁ (c₁ * t)) =O[atTop] fun t => Real.exp (-(q * c₁) * t) :=
    (h₁.comp_tendsto (tendsto_id.const_mul_atTop hc₁)).congr_right fun t => by
      simp only [Function.comp_apply, id]; ring_nf
  have t₂ : (fun t => K₂ (c₂ * t)) =O[atTop] fun _ => (1 : ℝ) :=
    h₂.comp_tendsto (tendsto_id.const_mul_atTop hc₂)
  simpa using (t₁.mul t₂).trans
    (by simpa using (isLittleO_exp_neg_mul_rpow_atTop (mul_pos hq hc₁) r).isBigO)

theorem isBigO_theta {p : ℕ} (hp : p ≠ 0) (r : ℝ) : theta p =O[atTop] (· ^ r) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  unfold theta
  refine IsBigO.fun_sum fun i _ => IsBigO.fun_sum fun j _ => ?_
  refine IsBigO.const_mul_left ?_ _
  obtain ⟨q, hq, h⟩ := isBigO_atTop_evenKernel_sub (((2 * j + 1 : ℝ) / (2 * p) : ℝ) : UnitAddCircle)
  exact isBigO_prod (by positivity) (by positivity) (isBigO_atTop_oddKernel _)
    (isBigO_one_of_sub hq h) r

theorem isBigO_dual {p : ℕ} (hp : p ≠ 0) (r : ℝ) : dual p =O[atTop] (· ^ r) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  unfold dual
  refine IsBigO.fun_sum fun i _ => IsBigO.fun_sum fun j _ => ?_
  refine IsBigO.const_mul_left ?_ _
  obtain ⟨q, hq, h⟩ := isBigO_atTop_cosKernel_sub (((2 * j + 1 : ℝ) / (2 * p) : ℝ) : UnitAddCircle)
  have := isBigO_prod (c₁ := 1 / (16 * p ^ 2)) (c₂ := 1 / (4 * p ^ 2)) (by positivity)
    (by positivity) (isBigO_atTop_sinKernel (((4 * i + 1 : ℝ) / (4 * p) : ℝ) : UnitAddCircle))
    (isBigO_one_of_sub hq h) r
  refine this.congr_left fun t => ?_
  congr 2 <;> ring

theorem continuousOn_comp_mul {K : ℝ → ℝ} (hK : ContinuousOn K (Ioi 0)) {c : ℝ} (hc : 0 < c) :
    ContinuousOn (fun t => K (c * t)) (Ioi 0) :=
  hK.comp (continuousOn_const.mul continuousOn_id) fun t (ht : 0 < t) => (mul_pos hc ht : 0 < c * t)

theorem continuousOn_theta {p : ℕ} (hp : p ≠ 0) : ContinuousOn (theta p) (Ioi 0) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  unfold theta
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    continuousOn_const.mul ((continuousOn_comp_mul (continuousOn_oddKernel _) (by positivity)).mul
      (continuousOn_comp_mul (continuousOn_evenKernel _) (by positivity)))

theorem continuousOn_dual {p : ℕ} (hp : p ≠ 0) : ContinuousOn (dual p) (Ioi 0) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have e (a : ℝ) (t : ℝ) : t / a = a⁻¹ * t := by ring
  unfold dual
  simp only [e]
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    continuousOn_const.mul ((continuousOn_comp_mul (continuousOn_sinKernel _) (by positivity)).mul
      (continuousOn_comp_mul (continuousOn_cosKernel _) (by positivity)))

theorem isBigO_ofReal {f : ℝ → ℝ} {g : ℝ → ℝ} (h : f =O[atTop] g) :
    (fun t => ((f t : ℝ) : ℂ) - 0) =O[atTop] g := by
  rw [← isBigO_norm_left] at h ⊢
  simpa [Complex.norm_real] using h

/-! ### The FE-pair -/

/-- The strong FE-pair `(theta p, dual p)` of weight `2` and root number `1/(128p⁴)`. -/
noncomputable def fePair {p : ℕ} (hp : p ≠ 0) : WeakFEPair ℂ where
  f t := (theta p t : ℂ)
  g t := (dual p t : ℂ)
  k := 2
  ε := 1 / (128 * p ^ 4)
  f₀ := 0
  g₀ := 0
  hf_int := (continuous_ofReal.comp_continuousOn (continuousOn_theta hp)).locallyIntegrableOn
    measurableSet_Ioi
  hg_int := (continuous_ofReal.comp_continuousOn (continuousOn_dual hp)).locallyIntegrableOn
    measurableSet_Ioi
  hk := by norm_num
  hε := by
    have : (p : ℂ) ≠ 0 := by exact_mod_cast hp
    simpa using this
  h_feq x hx := by
    rw [theta_one_div hp hx, Real.rpow_two, smul_eq_mul]
    push_cast
    ring
  hf_top r := isBigO_ofReal (isBigO_theta hp r)
  hg_top r := isBigO_ofReal (isBigO_dual hp r)

theorem isStrongFEPair {p : ℕ} (hp : p ≠ 0) : IsStrongFEPair (fePair hp) := ⟨rfl, rfl⟩

/-! ### Absolute convergence for `re s > 3/2` -/

/-- The series converges absolutely for `σ > 3/2`: each pair `(a, b) ∈ reps n` contributes
`|a| n^{-σ} ≤ 2^σ ‖(a, b)‖^{1-2σ}`, and `∑ ‖x‖^{-k}` over `ℤ²` converges for `k > 2`. -/
theorem summable_twist {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable fun n : ℕ => ‖((jacobiSym p n * coeff n : ℤ) : ℂ)‖ / (n : ℝ) ^ σ := by
  set r : ℤ × ℤ → ℝ := fun x => ‖(finTwoArrowEquiv ℤ).symm x‖ with hr
  set H : ℤ × ℤ → ℝ := fun x => 2 ^ σ * r x ^ (-(2 * σ - 1)) with hH_def
  have hH : Summable H :=
    ((EisensteinSeries.summable_one_div_norm_rpow (by linarith : 2 < 2 * σ - 1)).comp_injective
      (finTwoArrowEquiv ℤ).symm.injective).mul_left _
  have hH0 (x : ℤ × ℤ) : 0 ≤ H x := by positivity
  have key (n : ℕ) (x : ℤ × ℤ) (hx : x ∈ reps n) : |(x.1 : ℝ)| / (n : ℝ) ^ σ ≤ H x := by
    simp only [reps, Finset.mem_filter] at hx
    obtain ⟨-, h4, -, hsq⟩ := hx
    have hn : (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 = 2 * n := by exact_mod_cast hsq
    have h1 : |(x.1 : ℝ)| ≤ r x := by
      simpa [hr, Int.norm_eq_abs] using norm_le_pi_norm ((finTwoArrowEquiv ℤ).symm x) 0
    have ha : (1 : ℝ) ≤ |(x.1 : ℝ)| := by
      have : x.1 ≠ 0 := by omega
      exact_mod_cast Int.one_le_abs this
    have hr0 : 0 < r x := by linarith
    have hr2 : r x ^ 2 ≤ 2 * n := by
      set M := √(2 * (n : ℝ)) with hM
      have : r x ≤ M := by
        refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, finTwoArrowEquiv_symm_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Int.norm_eq_abs] <;>
          exact Real.abs_le_sqrt (by nlinarith)
      calc r x ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hr0.le this 2
        _ = 2 * n := Real.sq_sqrt (by positivity)
    have hn0 : (0 : ℝ) < n := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    calc |(x.1 : ℝ)| ≤ r x := h1
      _ = 2 ^ σ * r x ^ (-(2 * σ - 1)) * (r x ^ 2 / 2) ^ σ := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast,
          ← Real.rpow_mul hr0.le]
        have h2 : (2 : ℝ) ^ σ ≠ 0 := by positivity
        field_simp
        rw [← Real.rpow_add hr0, show (-(2 * σ - 1) + σ * ((2 : ℕ) : ℝ)) = 1 by push_cast; ring,
          Real.rpow_one]
      _ ≤ 2 ^ σ * r x ^ (-(2 * σ - 1)) * (n : ℝ) ^ σ := by gcongr; linarith
  have hb (n : ℕ) :
      ‖((jacobiSym p n * coeff n : ℤ) : ℂ)‖ / (n : ℝ) ^ σ ≤ ∑ x ∈ reps n, H x := by
    have hj : |(jacobiSym p n : ℝ)| ≤ 1 := by
      rcases jacobiSym.trichotomy p n with h | h | h <;> simp [h]
    have hc : |coeff n| ≤ ∑ x ∈ reps n, |x.1| :=
      (Int.abs_ediv_le_abs _ _).trans (Finset.abs_sum_le_sum_abs _ _)
    have hc' : |(coeff n : ℝ)| ≤ ∑ x ∈ reps n, |(x.1 : ℝ)| := by exact_mod_cast hc
    calc _ = |(jacobiSym p n : ℝ)| * |(coeff n : ℝ)| / (n : ℝ) ^ σ := by
          rw [Complex.norm_intCast]; push_cast; rw [abs_mul]
      _ ≤ (∑ x ∈ reps n, |(x.1 : ℝ)|) / (n : ℝ) ^ σ := by
          gcongr
          calc _ ≤ 1 * |(coeff n : ℝ)| := by gcongr
            _ ≤ _ := by rw [one_mul]; exact hc'
      _ = ∑ x ∈ reps n, |(x.1 : ℝ)| / (n : ℝ) ^ σ := Finset.sum_div ..
      _ ≤ _ := Finset.sum_le_sum fun x hx => key n x hx
  refine Summable.of_nonneg_of_le (fun n => by positivity) hb ?_
  refine summable_of_sum_range_le (c := ∑' x, H x) (fun n => Finset.sum_nonneg fun x _ => hH0 x)
    fun M => ?_
  rw [← Finset.sum_biUnion]
  · exact hH.sum_le_tsum _ fun x _ => hH0 x
  · intro n _ n' _ hne
    refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
    simp only [reps, Finset.mem_filter] at hx hx'
    exact_mod_cast (by linarith [hx.2.2.2, hx'.2.2.2] : (n : ℤ) = n')

/-! ### The theta series as a sum over pairs `(a, b)` -/

/-- The summand of `4p · theta p t` at `(a, b)`: `(N/p) a e^{-π(a²+b²)t}` for `a ≡ 1 (mod 4)` and
`b` odd, where `N = (a² + b²)/2`; zero otherwise. -/
noncomputable def pairTerm (t : ℝ) (x : ℤ × ℤ) : ℝ :=
  if x.1 % 4 = 1 ∧ x.2 % 2 = 1 then
    (jacobiSym ((x.1 ^ 2 + x.2 ^ 2) / 2) p : ℝ) * x.1 *
      Real.exp (-Real.pi * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * t)
  else 0

theorem abs_pairTerm_le (t : ℝ) (x : ℤ × ℤ) :
    |pairTerm p t x| ≤ ‖(x.1 : ℝ) * Real.exp (-Real.pi * (x.1 : ℝ) ^ 2 * t)‖ *
      ‖Real.exp (-Real.pi * (x.2 : ℝ) ^ 2 * t)‖ := by
  unfold pairTerm
  split_ifs
  · have hJ : |(jacobiSym ((x.1 ^ 2 + x.2 ^ 2) / 2) p : ℝ)| ≤ 1 := by
      rcases jacobiSym.trichotomy ((x.1 ^ 2 + x.2 ^ 2) / 2) p with h | h | h <;> simp [h]
    have he : Real.exp (-Real.pi * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * t) =
        Real.exp (-Real.pi * (x.1 : ℝ) ^ 2 * t) * Real.exp (-Real.pi * (x.2 : ℝ) ^ 2 * t) := by
      rw [← Real.exp_add]; ring_nf
    rw [he, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← mul_assoc (x.1 : ℝ), abs_mul,
      abs_mul (_ * _)]
    exact (mul_le_mul_of_nonneg_right hJ (by positivity)).trans (one_mul _).le
  · simp only [abs_zero]; positivity

theorem summable_pairTerm {t : ℝ} (ht : 0 < t) : Summable (pairTerm p t) := by
  have h1 : Summable fun a : ℤ => ‖(a : ℝ) * Real.exp (-Real.pi * (a : ℝ) ^ 2 * t)‖ := by
    simpa using summable_norm_iff.2 (hasSum_int_oddKernel 0 ht).summable
  have h2 : Summable fun b : ℤ => ‖Real.exp (-Real.pi * (b : ℝ) ^ 2 * t)‖ := by
    simpa using summable_norm_iff.2 (hasSum_int_evenKernel 0 ht).summable
  refine Summable.of_norm_bounded (summable_mul_of_summable_norm (f := fun a : ℤ => ‖(a : ℝ) *
    Real.exp (-Real.pi * (a : ℝ) ^ 2 * t)‖) (g := fun b : ℤ => ‖Real.exp (-Real.pi * (b : ℝ) ^ 2 * t)‖)
    (by simpa using h1) (by simpa using h2)) fun x => ?_
  rw [Real.norm_eq_abs]
  exact abs_pairTerm_le p t x

/-- The pair `(4(pm+i)+1, 2(pk+j)+1)` of the class `(i, j)`. -/
def classPair (y : (Fin p × Fin p) × (ℤ × ℤ)) : ℤ × ℤ :=
  (4 * (p * y.2.1 + (y.1.1 : ℕ)) + 1, 2 * (p * y.2.2 + (y.1.2 : ℕ)) + 1)

theorem classPair_injective (hp0 : p ≠ 0) : Function.Injective (classPair p) := by
  rintro ⟨⟨i, j⟩, m, k⟩ ⟨⟨i', j'⟩, m', k'⟩ h
  simp only [classPair, Prod.mk.injEq] at h
  have hp' : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
  have u (q r : ℤ) (hr : 0 ≤ r) (hr' : r < p) : (p * q + r) / p = q ∧ (p * q + r) % p = r :=
    (Int.ediv_emod_unique hp').2 ⟨by ring, hr, hr'⟩
  have e1 : (p : ℤ) * m + i = p * m' + i' := by linarith
  have e2 : (p : ℤ) * k + j = p * k' + j' := by linarith
  have a1 := u m i (by positivity) (by exact_mod_cast i.2)
  have a1' := u m' i' (by positivity) (by exact_mod_cast i'.2)
  have a2 := u k j (by positivity) (by exact_mod_cast j.2)
  have a2' := u k' j' (by positivity) (by exact_mod_cast j'.2)
  rw [e1] at a1
  rw [e2] at a2
  have hi : (i : ℤ) = i' := a1.2.symm.trans a1'.2
  have hj : (j : ℤ) = j' := a2.2.symm.trans a2'.2
  simp only [Prod.mk.injEq, Fin.ext_iff]
  exact ⟨⟨by exact_mod_cast hi, by exact_mod_cast hj⟩, a1.1.symm.trans a1'.1,
    a2.1.symm.trans a2'.1⟩

theorem support_pairTerm_subset (hp0 : p ≠ 0) (t : ℝ) :
    Function.support (pairTerm p t) ⊆ Set.range (classPair p) := by
  intro x hx
  have hc : x.1 % 4 = 1 ∧ x.2 % 2 = 1 := by
    by_contra h
    exact hx (by simp [pairTerm, h])
  have hp' : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
  have l1 := Int.emod_lt_of_pos ((x.1 - 1) / 4) hp'
  have l2 := Int.emod_lt_of_pos ((x.2 - 1) / 2) hp'
  have n1 := Int.emod_nonneg ((x.1 - 1) / 4) hp'.ne'
  have n2 := Int.emod_nonneg ((x.2 - 1) / 2) hp'.ne'
  refine ⟨((⟨((x.1 - 1) / 4 % p).toNat, by omega⟩, ⟨((x.2 - 1) / 2 % p).toNat, by omega⟩),
    ((x.1 - 1) / 4 / p, (x.2 - 1) / 2 / p)), ?_⟩
  have d1 := Int.mul_ediv_add_emod ((x.1 - 1) / 4) p
  have d2 := Int.mul_ediv_add_emod ((x.2 - 1) / 2) p
  simp only [classPair, Int.toNat_of_nonneg n1, Int.toNat_of_nonneg n2]
  ext <;> simp only <;> omega

/-- The class `(i, j)` sums to `4p wᵢⱼ · oddKernel(αᵢ, 16p²t) · evenKernel(βⱼ, 4p²t)`. -/
theorem hasSum_class (hp0 : p ≠ 0) {t : ℝ} (ht : 0 < t) (i j : Fin p) :
    HasSum (fun y : ℤ × ℤ => pairTerm p t (classPair p ((i, j), y)))
      (4 * p * weight p i j *
        (oddKernel (((4 * (i : ℕ) + 1 : ℝ) / (4 * p) : ℝ) : UnitAddCircle) (16 * p ^ 2 * t) *
          evenKernel (((2 * (j : ℕ) + 1 : ℝ) / (2 * p) : ℝ) : UnitAddCircle) (4 * p ^ 2 * t))) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
  have hO := hasSum_int_oddKernel ((4 * (i : ℕ) + 1 : ℝ) / (4 * p)) (x := 16 * p ^ 2 * t)
    (by positivity)
  have hE := hasSum_int_evenKernel ((2 * (j : ℕ) + 1 : ℝ) / (2 * p)) (t := 4 * p ^ 2 * t)
    (by positivity)
  have hS := summable_mul_of_summable_norm (summable_norm_iff.2 hO.summable)
    (summable_norm_iff.2 hE.summable)
  convert (hO.mul hE hS).mul_left (4 * p * weight p i j : ℝ) using 1
  funext ⟨m, k⟩
  have hc : (classPair p ((i, j), (m, k))).1 % 4 = 1 ∧ (classPair p ((i, j), (m, k))).2 % 2 = 1 := by
    simp only [classPair]
    omega
  rw [pairTerm, ite_eq_left hc]
  simp only [classPair]
  have hJ : jacobiSym (((4 * (p * m + (i : ℕ)) + 1) ^ 2 + (2 * (p * k + (j : ℕ)) + 1) ^ 2) / 2) p =
      weight p i j := by
    rw [show ((4 * ((p : ℤ) * m + (i : ℕ)) + 1) ^ 2 + (2 * (p * k + (j : ℕ)) + 1) ^ 2) =
        ((4 * (i : ℕ) + 1) ^ 2 + (2 * (j : ℕ) + 1) ^ 2) + p * (8 * p * m ^ 2 +
          4 * m * (4 * (i : ℕ) + 1) + 2 * p * k ^ 2 + 2 * k * (2 * (j : ℕ) + 1)) * 2 by ring,
      Int.add_mul_ediv_right _ _ two_ne_zero, jacobiSym.mod_left, Int.add_mul_emod_self_left,
      ← jacobiSym.mod_left]
    rfl
  rw [hJ]
  have hexp : Real.exp (-Real.pi * ((m : ℝ) + (4 * (i : ℕ) + 1) / (4 * p)) ^ 2 * (16 * p ^ 2 * t)) *
      Real.exp (-Real.pi * ((k : ℝ) + (2 * (j : ℕ) + 1) / (2 * p)) ^ 2 * (4 * p ^ 2 * t)) =
      Real.exp (-Real.pi * (((4 * (p * m + (i : ℕ)) + 1 : ℤ) : ℝ) ^ 2 +
        ((2 * (p * k + (j : ℕ)) + 1 : ℤ) : ℝ) ^ 2) * t) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  rw [← hexp]
  push_cast
  field_simp
  ring

theorem tsum_pairTerm (hp0 : p ≠ 0) {t : ℝ} (ht : 0 < t) :
    ∑' x, pairTerm p t x = 4 * p * theta p t := by
  rw [← (classPair_injective p hp0).tsum_eq (support_pairTerm_subset p hp0 t)]
  have H := ((summable_pairTerm p ht).comp_injective (classPair_injective p hp0)).hasSum.prod_fiberwise
    fun ij => hasSum_class p hp0 ht ij.1 ij.2
  refine (H.unique (hasSum_fintype _)).trans ?_
  rw [Fintype.sum_prod_type, theta, Finset.mul_sum, Finset.sum_range]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [Finset.mul_sum, Finset.sum_range]
  refine Fintype.sum_congr _ _ fun j => ?_
  ring

/-- `∑_{reps n} a` is even: `(a, b) ↦ (a, -b)` is a fixed-point-free involution of `reps n`. -/
theorem two_dvd_sum_reps (n : ℕ) : (2 : ℤ) ∣ ∑ x ∈ reps n, x.1 := by
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
  push_cast
  refine Finset.sum_involution (fun x _ => (x.1, -x.2)) (fun x _ => ?_) (fun x hx _ => ?_)
    (fun x hx => ?_) (fun x _ => by simp)
  · generalize (x.1 : ZMod 2) = z
    revert z
    decide
  · simp only [reps, Finset.mem_filter] at hx
    intro h
    have := congrArg Prod.snd h
    simp only at this
    omega
  · simp only [reps, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx ⊢
    refine ⟨⟨hx.1.1, by omega, by omega⟩, hx.2.1, by omega, by rw [neg_sq]; exact hx.2.2.2⟩

theorem mod_four_of_mem_reps {n : ℕ} {x : ℤ × ℤ} (hx : x ∈ reps n) : n % 4 = 1 := by
  simp only [reps, Finset.mem_filter] at hx
  obtain ⟨-, ha, hb, hsq⟩ := hx
  obtain ⟨u, hu⟩ : ∃ u, x.1 = 4 * u + 1 := ⟨x.1 / 4, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, x.2 = 2 * v + 1 := ⟨x.2 / 2, by omega⟩
  obtain ⟨w, hw⟩ := Int.even_mul_succ_self v
  rw [hu, hv] at hsq
  have : 2 * (n : ℤ) = 2 * (4 * (2 * u ^ 2 + u + w) + 1) := by
    linear_combination -hsq + 4 * hw
  omega

/-- On `reps n`, the summands are `(n/p) a e^{-2πnt}`; they add up to `2 (p/n) aₙ e^{-2πnt}`. -/
theorem sum_reps_pairTerm (h4 : p % 4 = 3) (t : ℝ) (n : ℕ) :
    ∑ x ∈ reps n, pairTerm p t x =
      2 * ((jacobiSym p n * coeff n : ℤ) : ℝ) * Real.exp (-(2 * Real.pi * n) * t) := by
  have hodd : Odd p := Nat.odd_iff.2 (by omega)
  have h1 : ∀ x ∈ reps n,
      pairTerm p t x = (jacobiSym n p : ℝ) * x.1 * Real.exp (-(2 * Real.pi * n) * t) := by
    intro x hx
    simp only [reps, Finset.mem_filter] at hx
    obtain ⟨-, ha, hb, hsq⟩ := hx
    have hsqR : (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 = 2 * n := by exact_mod_cast hsq
    simp only [pairTerm, ite_eq_left (And.intro ha hb), hsq, Int.mul_ediv_cancel_left _ two_ne_zero,
      hsqR]
    ring_nf
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.mul_sum]
  have hsum : ∑ x ∈ reps n, ((x.1 : ℤ) : ℝ) = 2 * coeff n := by
    exact_mod_cast (Int.mul_ediv_cancel' (two_dvd_sum_reps n)).symm
  rw [hsum]
  rcases (reps n).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · have : coeff n = 0 := by simp [coeff, he]
    simp [this]
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four (mod_four_of_mem_reps hx) hodd]
    push_cast
    ring

/-- `2p · theta p t = ∑ (p/n) aₙ e^{-2πnt}`. -/
theorem hasSum_theta (hp : p.Prime) (h4 : p % 4 = 3) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => ((jacobiSym p n * coeff n : ℤ) : ℂ) * Real.exp (-(2 * Real.pi * n) * t))
      (2 * p * theta p t) := by
  have hp0 := hp.ne_zero
  let g : ℤ × ℤ → ℕ := fun x => ((x.1 ^ 2 + x.2 ^ 2) / 2).toNat
  have H := (summable_pairTerm p ht).hasSum.tsum_fiberwise g
  rw [tsum_pairTerm p hp0 ht] at H
  have hfib (n : ℕ) : ∑' x : g ⁻¹' {n}, pairTerm p t x = ∑ x ∈ reps n, pairTerm p t x := by
    rw [tsum_subtype (g ⁻¹' {n}) (pairTerm p t), tsum_eq_sum (s := reps n)]
    · refine Finset.sum_congr rfl fun x hx => Set.indicator_of_mem ?_ _
      simp only [reps, Finset.mem_filter] at hx
      simp [g, hx.2.2.2]
    · intro x hx
      refine Set.indicator_apply_eq_zero.2 fun hg => ?_
      by_contra hne
      have hc : x.1 % 4 = 1 ∧ x.2 % 2 = 1 := by
        by_contra h
        exact hne (by simp [pairTerm, h])
      have hg' : ((x.1 ^ 2 + x.2 ^ 2) / 2).toNat = n := hg
      have hev : (x.1 ^ 2 + x.2 ^ 2) % 2 = 0 := by
        have : x.1 % 2 = 1 := by omega
        simp [pow_two, Int.add_emod, Int.mul_emod, this, hc.2]
      have h0 : 0 ≤ x.1 ^ 2 + x.2 ^ 2 := by positivity
      have hS : x.1 ^ 2 + x.2 ^ 2 = 2 * n := by omega
      have s1 := Int.le_self_sq x.1
      have s2 := Int.le_self_sq (-x.1)
      have s3 := Int.le_self_sq x.2
      have s4 := Int.le_self_sq (-x.2)
      rw [neg_sq] at s2 s4
      have q1 := sq_nonneg x.1
      have q2 := sq_nonneg x.2
      apply hx
      simp only [reps, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, hc.1, hc.2, hS⟩
  simp_rw [hfib, sum_reps_pairTerm p h4 t] at H
  have H2 : HasSum (fun n : ℕ => ((jacobiSym p n * coeff n : ℤ) : ℝ) *
      Real.exp (-(2 * Real.pi * n) * t)) (2 * p * theta p t) := by
    convert H.div_const 2 using 1
    · funext n; ring
    · ring
  convert Complex.hasSum_ofReal.2 H2 using 1
  · funext n; push_cast; rfl
  · push_cast; ring

/-! ### The Mellin transform -/

/-- `Λ s = (2p)⁻¹ (2π)⁻ˢ Γ(s) L(E_p, s)` for `re s > 3/2`. -/
theorem mellin_theta (hp : p.Prime) (h4 : p % 4 = 3) {s : ℂ} (hs : 3 / 2 < s.re) :
    mellin (fun t => (theta p t : ℂ)) s = (2 * (p : ℂ))⁻¹ * (2 * Real.pi) ^ (-s) * Gamma s *
      LSeries (fun n => ((jacobiSym p n * coeff n : ℤ) : ℂ)) s := by
  set c : ℕ → ℂ := fun n => ((jacobiSym p n * coeff n : ℤ) : ℂ) with hc
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hc0 : c 0 = 0 := by simp [hc, show coeff 0 = 0 by decide]
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have H := hasSum_mellin (a := fun n => (2 * (p : ℂ))⁻¹ * c n)
    (p := fun n : ℕ => 2 * Real.pi * n) (F := fun t => (theta p t : ℂ)) (s := s)
    (fun n => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · left; simp [hc0]
      · right; positivity)
    (by linarith)
    (fun t ht => by
      convert (hasSum_theta p hp h4 ht).mul_left (2 * (p : ℂ))⁻¹ using 1
      · funext n; simp only [hc]; ring_nf
      · field_simp)
    (by
      refine ((summable_twist p (σ := s.re) hs).mul_left
        ((2 * p : ℝ)⁻¹ / (2 * Real.pi) ^ s.re)).congr fun n => ?_
      rw [Real.mul_rpow hπ.le (Nat.cast_nonneg n)]
      simp only [hc, norm_mul, norm_inv]
      push_cast
      simp only [Complex.norm_ofNat, Complex.norm_natCast]
      field_simp)
  rw [← H.tsum_eq, LSeries, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [LSeries.term_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hc0]
  · rw [ite_eq_right hn]
    have h2 : (((2 * Real.pi * n : ℝ)) : ℂ) ^ s = ((2 * Real.pi : ℝ) : ℂ) ^ s * (n : ℂ) ^ s := by
      rw [show ((2 * Real.pi * n : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * ((n : ℝ) : ℂ) by push_cast; ring,
        Complex.mul_cpow_ofReal_nonneg hπ.le (Nat.cast_nonneg _)]
      push_cast
      ring
    have hn' : (n : ℂ) ^ s ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      exact fun h => hn (by exact_mod_cast h.1)
    have hπ' : ((2 * Real.pi : ℝ) : ℂ) ^ s ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      exact fun h => hπ.ne' (by exact_mod_cast h.1)
    rw [h2, cpow_neg]
    push_cast at hπ' ⊢
    field_simp

/-! ### The continuation -/

/-- `L(E_p, s)` continues to an entire function. -/
theorem exists_continuation (hp : p.Prime) (h4 : p % 4 = 3) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re →
      L s = LSeries (fun n => ((jacobiSym p n * coeff n : ℤ) : ℂ)) s := by
  have hp0 := hp.ne_zero
  have h2π : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
  refine ⟨fun s => 2 * p * (2 * Real.pi) ^ s * (fePair hp0).Λ s * (Gamma s)⁻¹, ?_, fun s hs => ?_⟩
  · refine ((differentiable_const _).mul ?_).mul (isStrongFEPair hp0).differentiable_Λ |>.mul
      differentiable_one_div_Gamma
    exact fun s => (differentiableAt_id.const_cpow (Or.inl h2π))
  · have hΓ : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
    have hΛ : (fePair hp0).Λ s = mellin (fun t => (theta p t : ℂ)) s :=
      congr_fun (isStrongFEPair hp0).Λ_eq s
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0
    simp only
    rw [hΛ, mellin_theta p hp h4 hs, cpow_neg]
    field_simp

/-- Any entire function agreeing with the Dirichlet series on `3/2 < re s` is
`2p (2π)^s Λ(s) Γ(s)⁻¹`. -/
theorem eq_continuation (hp : p.Prime) (h4 : p % 4 = 3) {L : ℂ → ℂ} (hL : Differentiable ℂ L)
    (hLs : ∀ s : ℂ, 3 / 2 < s.re →
      L s = LSeries (fun n => ((jacobiSym p n * coeff n : ℤ) : ℂ)) s) (s : ℂ) :
    L s = 2 * p * (2 * Real.pi) ^ s * (fePair hp.ne_zero).Λ s * (Gamma s)⁻¹ := by
  have hp0 := hp.ne_zero
  have h2π : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
  have hD : Differentiable ℂ (fun s : ℂ => 2 * p * (2 * Real.pi) ^ s * (fePair hp0).Λ s *
      (Gamma s)⁻¹) := by
    refine ((differentiable_const _).mul ?_).mul (isStrongFEPair hp0).differentiable_Λ |>.mul
      differentiable_one_div_Gamma
    exact fun s => (differentiableAt_id.const_cpow (Or.inl h2π))
  have hev : L =ᶠ[nhds (2 : ℂ)] (fun s : ℂ => 2 * p * (2 * Real.pi) ^ s * (fePair hp0).Λ s *
      (Gamma s)⁻¹) := by
    have hopen : IsOpen {s : ℂ | 3 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (3 / 2 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    have hs' : 3 / 2 < s.re := hs
    have hΓ : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
    have hΛ : (fePair hp0).Λ s = mellin (fun t => (theta p t : ℂ)) s :=
      congr_fun (isStrongFEPair hp0).Λ_eq s
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0
    rw [hLs s hs', hΛ, mellin_theta p hp h4 hs', cpow_neg]
    field_simp
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ => hL.analyticAt z) (fun z _ => hD.analyticAt z) isPreconnected_univ
    (Set.mem_univ _) hev (Set.mem_univ s)

end WeakBSD32a.TwistContinuation
