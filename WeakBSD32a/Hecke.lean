/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
module

public import WeakBSD32a.Basic

@[expose] public section

/-!
# Hecke relations for `coeff`

`coeff n` is the real part of `G n = ∑ γ`, over the primary Gaussian integers `γ` of norm `n`
(`γ = x + yi` with `y` even and `x + y ≡ 1 (mod 4)`, i.e. `γ ≡ 1 (mod 2 + 2i)`): `coeff_eq_re_G`.
Unique factorisation in `ℤ[i]` gives the Hecke relation at an odd prime `ℓ` (`coeff_prime_mul`)

    coeff (ℓ m) = coeff ℓ · coeff m - [ℓ ∣ m] ℓ · coeff (m / ℓ),

hence `coeff_mul` (coprime arguments) and the prime-power recursion `coeff_prime_pow_add_two`.
The paper proof is `docs/hecke-gauss.md`, §1–4.
-/

local notation "ℤ[i]" => GaussianInt

open Finset

namespace WeakBSD32a.Hecke

/-! ### §1 Primary elements -/

/-- `γ = x + yi` is primary: `y` is even and `x + y ≡ 1 (mod 4)`. -/
def IsPrimary (γ : ℤ[i]) : Prop := γ.im % 2 = 0 ∧ (γ.re + γ.im) % 4 = 1

instance : DecidablePred IsPrimary := fun _ => instDecidableAnd

theorem norm_eq (γ : ℤ[i]) : γ.norm = γ.re ^ 2 + γ.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

theorem isPrimary_iff {γ : ℤ[i]} : IsPrimary γ ↔ (⟨2, 2⟩ : ℤ[i]) ∣ γ - 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨(γ.re + γ.im - 1) / 4, (γ.im - γ.re + 1) / 4⟩, ?_⟩
    ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega
  · rintro ⟨c, hc⟩
    have h1 := congrArg Zsqrtd.re hc
    have h2 := congrArg Zsqrtd.im hc
    simp [Zsqrtd.re_mul, Zsqrtd.im_mul] at h1 h2
    constructor <;> omega

theorem IsPrimary.mul {α β : ℤ[i]} (hα : IsPrimary α) (hβ : IsPrimary β) :
    IsPrimary (α * β) := by
  rw [isPrimary_iff] at *
  rw [show α * β - 1 = (α - 1) * β + (β - 1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hα _) hβ

theorem IsPrimary.of_mul {α β : ℤ[i]} (hα : IsPrimary α) (h : IsPrimary (α * β)) :
    IsPrimary β := by
  rw [isPrimary_iff] at *
  rw [show β - 1 = (α * β - 1) - (α - 1) * β by ring]
  exact dvd_sub h (dvd_mul_of_dvd_left hα _)

theorem IsPrimary.star {γ : ℤ[i]} (h : IsPrimary γ) : IsPrimary (star γ) := by
  obtain ⟨h1, h2⟩ := h
  simp only [IsPrimary, Zsqrtd.re_star, Zsqrtd.im_star]
  omega

theorem isPrimary_intCast {c : ℤ} : IsPrimary (c : ℤ[i]) ↔ c % 4 = 1 := by
  simp [IsPrimary]

theorem IsPrimary.ne_zero {γ : ℤ[i]} (h : IsPrimary γ) : γ ≠ 0 := by
  rintro rfl
  simp [IsPrimary] at h

/-- The only primary unit is `1`. -/
theorem IsPrimary.eq_one_of_isUnit {u : ℤ[i]} (h : IsPrimary u) (hu : IsUnit u) : u = 1 := by
  obtain ⟨h1, h2⟩ := h
  have hn : u.re ^ 2 + u.im ^ 2 = 1 := by
    rw [← norm_eq]
    have := Zsqrtd.norm_eq_one_iff.2 hu
    have := GaussianInt.norm_nonneg u
    omega
  have him : u.im = 0 := by
    have : u.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg u.re]
    have : -1 ≤ u.im ∧ u.im ≤ 1 := by constructor <;> nlinarith
    omega
  rw [him] at hn h2
  have : u.re = 1 ∨ u.re = -1 := by
    have : (u.re - 1) * (u.re + 1) = 0 := by linear_combination hn
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  exact Zsqrtd.ext_iff.2 ⟨by simp; omega, by simp [him]⟩

/-- Two associated primary elements are equal. -/
theorem IsPrimary.eq_of_associated {α β : ℤ[i]} (hα : IsPrimary α) (hβ : IsPrimary β)
    (h : Associated α β) : α = β := by
  obtain ⟨u, rfl⟩ := h
  rw [(hα.of_mul hβ).eq_one_of_isUnit u.isUnit, mul_one]

/-! ### §2 `coeff` as a sum over primary elements -/

/-- The primary Gaussian integers of norm `n`. -/
def prim (n : ℕ) : Finset ℤ[i] :=
  ((Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n).image fun p => (⟨p.1, p.2⟩ : ℤ[i])).filter
    fun γ => γ.norm = n ∧ IsPrimary γ

theorem mem_prim {n : ℕ} {γ : ℤ[i]} : γ ∈ prim n ↔ γ.norm = n ∧ IsPrimary γ := by
  simp only [prim, mem_filter, mem_image, mem_product, mem_Icc, and_iff_right_iff_imp]
  rintro ⟨hn, -⟩
  refine ⟨(γ.re, γ.im), ?_, rfl⟩
  rw [norm_eq] at hn
  have h1 := Int.le_self_sq γ.re
  have h2 := Int.le_self_sq (-γ.re)
  have h3 := Int.le_self_sq γ.im
  have h4 := Int.le_self_sq (-γ.im)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg γ.re, sq_nonneg γ.im]

/-- `G n = ∑ γ`, over the primary `γ` of norm `n`. -/
def G (n : ℕ) : ℤ[i] := ∑ γ ∈ prim n, γ

theorem star_mem_prim {n : ℕ} {γ : ℤ[i]} (h : γ ∈ prim n) : star γ ∈ prim n := by
  rw [mem_prim] at *
  exact ⟨by rw [Zsqrtd.norm_conj, h.1], h.2.star⟩

theorem re_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[i]) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum (AddMonoidHom.mk' (fun z : ℤ[i] => z.re) fun _ _ => rfl) f s

theorem sum_im_prim (n : ℕ) : ∑ γ ∈ prim n, γ.im = 0 := by
  refine sum_involution (fun γ _ => star γ) (fun γ _ => by simp) (fun γ _ h => ?_)
    (fun γ hγ => star_mem_prim hγ) (fun γ _ => star_star γ)
  intro h'
  have := congrArg Zsqrtd.im h'
  simp only [Zsqrtd.im_star] at this
  omega

/-- The pairs of `reps n` with `b ≡ 1 (mod 4)` are the `(1 + i) γ`, `γ ∈ prim n`. -/
theorem sum_reps_one (n : ℕ) :
    ∑ p ∈ (reps n).filter (fun p => p.2 % 4 = 1), p.1 = ∑ γ ∈ prim n, (γ.re - γ.im) := by
  symm
  refine sum_nbij' (fun γ => (γ.re - γ.im, γ.re + γ.im))
    (fun p => (⟨(p.1 + p.2) / 2, (p.2 - p.1) / 2⟩ : ℤ[i])) (fun γ hγ => ?_) (fun p hp => ?_)
    (fun γ _ => ?_) (fun p hp => ?_) (fun γ _ => rfl)
  · rw [mem_prim, norm_eq] at hγ
    obtain ⟨hn, h1, h2⟩ := hγ
    simp only [reps, mem_filter, mem_product, mem_Icc]
    have := Int.le_self_sq γ.re
    have := Int.le_self_sq (-γ.re)
    have := Int.le_self_sq γ.im
    have := Int.le_self_sq (-γ.im)
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    all_goals first
      | omega
      | nlinarith [sq_nonneg γ.re, sq_nonneg γ.im]
  · simp only [reps, mem_filter, mem_product, mem_Icc] at hp
    obtain ⟨⟨-, h1, h2, hn⟩, h4⟩ := hp
    rw [mem_prim, norm_eq]
    obtain ⟨s, hs⟩ : ∃ s, p.1 + p.2 = 2 * s := ⟨(p.1 + p.2) / 2, by omega⟩
    obtain ⟨t, ht⟩ : ∃ t, p.2 - p.1 = 2 * t := ⟨(p.2 - p.1) / 2, by omega⟩
    simp only [IsPrimary, hs, ht, Int.mul_ediv_cancel_left _ two_ne_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [show p.1 = s - t by omega, show p.2 = s + t by omega] at hn
      have : (2 : ℤ) * (s ^ 2 + t ^ 2) = 2 * n := by linear_combination hn
      exact_mod_cast mul_left_cancel₀ two_ne_zero this
    · omega
    · omega
  · ext <;> simp <;> omega
  · simp only [reps, mem_filter] at hp
    ext <;> simp <;> omega

/-- The pairs of `reps n` with `b ≡ 3 (mod 4)` are the images of those with `b ≡ 1` under
`b ↦ -b`. -/
theorem sum_reps_three (n : ℕ) :
    ∑ p ∈ (reps n).filter (fun p => ¬p.2 % 4 = 1), p.1 =
      ∑ p ∈ (reps n).filter (fun p => p.2 % 4 = 1), p.1 := by
  refine sum_nbij' (fun p => (p.1, -p.2)) (fun p => (p.1, -p.2)) (fun p hp => ?_)
    (fun p hp => ?_) (fun p _ => by simp) (fun p _ => by simp) (fun p _ => rfl)
  all_goals
    simp only [reps, mem_filter, mem_product, mem_Icc] at hp ⊢
    obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5, hn⟩, h6⟩ := hp
    refine ⟨⟨⟨h1, by omega, by omega⟩, h4, by omega, by linear_combination hn⟩, by omega⟩

/-- `coeff n = Re G(n)` (`docs/hecke-gauss.md`, Proposition 2.1). -/
theorem coeff_eq_re_G (n : ℕ) : coeff n = (G n).re := by
  rw [coeff, ← sum_filter_add_sum_filter_not (reps n) (fun p => p.2 % 4 = 1), sum_reps_three,
    sum_reps_one, ← two_mul, Int.mul_ediv_cancel_left _ two_ne_zero, sum_sub_distrib,
    sum_im_prim, sub_zero, G, re_sum]

theorem G_one : G 1 = 1 := by
  have : prim 1 = {1} := by
    ext γ
    rw [mem_prim, mem_singleton]
    refine ⟨fun h => h.2.eq_one_of_isUnit (Zsqrtd.norm_eq_one_iff.1 (by rw [h.1]; rfl)), ?_⟩
    rintro rfl
    exact ⟨rfl, by decide⟩
  rw [G, this, sum_singleton]

/-! ### §3 The Hecke relation at an odd prime -/

/-- Multiplication by a primary `α` of norm `k` is a bijection from `prim m` onto the elements of
`prim (k m)` divisible by `α`. -/
theorem sum_prim_dvd {α : ℤ[i]} {k : ℕ} (hα : IsPrimary α) (hk : α.norm = k) (m : ℕ)
    [DecidablePred (α ∣ ·)] : ∑ γ ∈ (prim (k * m)).filter (α ∣ ·), γ = α * G m := by
  rw [G, mul_sum]
  symm
  have hα0 := hα.ne_zero
  have hk0 : (k : ℤ) ≠ 0 := by rw [← hk]; exact fun h => hα0 (GaussianInt.norm_eq_zero.1 h)
  refine sum_nbij (α * ·) (fun δ hδ => ?_) (fun δ _ δ' _ h => mul_left_cancel₀ hα0 h)
    (fun γ hγ => ?_) (fun _ _ => rfl)
  · rw [mem_prim] at hδ
    rw [mem_filter, mem_prim, Zsqrtd.norm_mul, hk, hδ.1]
    exact ⟨⟨by push_cast; ring, hα.mul hδ.2⟩, dvd_mul_right α δ⟩
  · rw [mem_coe, mem_filter, mem_prim] at hγ
    obtain ⟨⟨hn, hp⟩, δ, rfl⟩ := hγ
    refine ⟨δ, ?_, rfl⟩
    rw [mem_coe, mem_prim]
    rw [Zsqrtd.norm_mul, hk] at hn
    refine ⟨mul_left_cancel₀ hk0 ?_, hα.of_mul hp⟩
    rw [hn]; push_cast; ring

theorem dvd_of_dvd_star {α γ : ℤ[i]} (h : α ∣ star γ) : star α ∣ γ := by
  obtain ⟨c, hc⟩ := h
  refine ⟨star c, ?_⟩
  have := congrArg star hc
  rw [star_star, star_mul] at this
  rw [this, mul_comm]

/-- If `ℓ ≡ 3 (mod 4)`, every `γ ∈ prim (ℓ m)` is divisible by `ℓ`, which is prime in `ℤ[i]`. -/
theorem dvd_of_mem_prim_inert {ℓ : ℕ} [Fact ℓ.Prime] (h4 : ℓ % 4 = 3) {m : ℕ} {γ : ℤ[i]}
    (hγ : γ ∈ prim (ℓ * m)) : (ℓ : ℤ[i]) ∣ γ := by
  have hp := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three ℓ h4
  have h : (ℓ : ℤ[i]) ∣ γ * star γ := by
    rw [← Zsqrtd.norm_eq_mul_conj, (mem_prim.1 hγ).1]
    exact ⟨m, by push_cast; ring⟩
  rcases hp.dvd_or_dvd h with h | h
  · exact h
  · simpa using dvd_of_dvd_star h

/-- If `α ∣ γ` with `N α = ℓ²` and `N γ = ℓ m`, then `ℓ ∣ m`. -/
theorem dvd_of_norm_sq {ℓ m : ℕ} (hℓ : 0 < ℓ) {α γ : ℤ[i]} (hα : α.norm = ((ℓ ^ 2 : ℕ) : ℤ))
    (hγ : γ.norm = ((ℓ * m : ℕ) : ℤ)) (h : α ∣ γ) : ℓ ∣ m := by
  obtain ⟨c, rfl⟩ := h
  rw [Zsqrtd.norm_mul, hα] at hγ
  have hc := GaussianInt.norm_nonneg c
  lift c.norm to ℕ using hc with k
  refine ⟨k, Nat.eq_of_mul_eq_mul_left hℓ ?_⟩
  exact_mod_cast (by rw [← hγ]; push_cast; ring : ((ℓ * m : ℕ) : ℤ) = ℓ * (ℓ * k))

theorem G_prime_mul_inert {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (h4 : ℓ % 4 = 3) (m : ℕ) :
    G (ℓ * m) = if ℓ ∣ m then -(ℓ : ℤ[i]) * G (m / ℓ) else 0 := by
  classical
  have hα : IsPrimary (-(ℓ : ℤ[i])) := by
    simpa using isPrimary_intCast.2 (show (-(ℓ : ℤ)) % 4 = 1 by omega)
  have hk : (-(ℓ : ℤ[i])).norm = ((ℓ ^ 2 : ℕ) : ℤ) := by
    rw [Zsqrtd.norm_neg, Zsqrtd.norm_natCast]; push_cast; ring
  split_ifs with hm
  · obtain ⟨m', rfl⟩ := hm
    rw [Nat.mul_div_cancel_left _ hℓ.out.pos, ← sum_prim_dvd hα hk m', G,
      show ℓ ^ 2 * m' = ℓ * (ℓ * m') by ring, filter_true_of_mem]
    exact fun γ hγ => neg_dvd.2 (dvd_of_mem_prim_inert h4 hγ)
  · refine sum_eq_zero fun γ hγ => absurd ?_ hm
    exact dvd_of_norm_sq hℓ.out.pos hk (mem_prim.1 hγ).1
      (neg_dvd.2 (dvd_of_mem_prim_inert h4 hγ))

/-- A Gaussian integer of prime norm is prime. -/
theorem prime_of_norm {π : ℤ[i]} {ℓ : ℕ} (hℓ : ℓ.Prime) (h : π.norm = ℓ) : Prime π := by
  refine Irreducible.prime (irreducible_iff.2 ⟨fun hu => ?_, fun a b hab => ?_⟩)
  · have := Zsqrtd.norm_eq_one_iff.2 hu
    rw [h, Int.natAbs_natCast] at this
    exact hℓ.one_lt.ne' this
  · have := congrArg (fun z : ℤ[i] => z.norm.natAbs) hab
    simp only [Zsqrtd.norm_mul, Int.natAbs_mul, h, Int.natAbs_natCast] at this
    rw [this] at hℓ
    rcases Nat.prime_mul_iff.1 hℓ with ⟨-, hb⟩ | ⟨-, ha⟩
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.1 hb)
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.1 ha)

/-- Fermat: for `ℓ ≡ 1 (mod 4)` there is a primary `π` of norm `ℓ`. -/
theorem exists_isPrimary_norm {ℓ : ℕ} [Fact ℓ.Prime] (h4 : ℓ % 4 = 1) :
    ∃ π : ℤ[i], IsPrimary π ∧ π.norm = ℓ := by
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := ℓ) (by omega)
  have hab' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = ℓ := by exact_mod_cast hab
  have hsq : ∀ x : ℤ, x ^ 2 % 2 = x % 2 := fun x => by
    rcases Int.emod_two_eq_zero_or_one x with h | h <;> simp [pow_two, Int.mul_emod, h]
  have ha := hsq a
  have hb := hsq b
  generalize (a : ℤ) = x at *
  generalize (b : ℤ) = y at *
  have hn : ∀ u v : ℤ, (⟨u, v⟩ : ℤ[i]).norm = u ^ 2 + v ^ 2 := fun u v => norm_eq _
  by_cases hy : y % 2 = 0
  · by_cases h1 : (x + y) % 4 = 1
    · exact ⟨⟨x, y⟩, ⟨hy, h1⟩, by rw [hn, hab']⟩
    · refine ⟨⟨-x, -y⟩, ⟨by simp; omega, ?_⟩, by rw [hn, ← hab']; ring⟩
      generalize x ^ 2 = X at *
      generalize y ^ 2 = Y at *
      simp only
      omega
  · by_cases h1 : (y + x) % 4 = 1
    · refine ⟨⟨y, x⟩, ⟨?_, h1⟩, by rw [hn, ← hab']; ring⟩
      generalize x ^ 2 = X at *
      generalize y ^ 2 = Y at *
      simp only
      omega
    · refine ⟨⟨-y, -x⟩, ⟨?_, ?_⟩, by rw [hn, ← hab']; ring⟩
      all_goals
        generalize x ^ 2 = X at *
        generalize y ^ 2 = Y at *
        simp only
        omega

theorem G_prime_mul_split {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (h4 : ℓ % 4 = 1) {π : ℤ[i]}
    (hπ : IsPrimary π) (hN : π.norm = ℓ) (m : ℕ) :
    G (ℓ * m) = (π + star π) * G m - if ℓ ∣ m then (ℓ : ℤ[i]) * G (m / ℓ) else 0 := by
  classical
  have hp : Prime π := prime_of_norm hℓ.out hN
  have hNs : (star π).norm = ℓ := by rw [Zsqrtd.norm_conj, hN]
  have hps : Prime (star π) := prime_of_norm hℓ.out hNs
  have hℓπ : (ℓ : ℤ[i]) = π * star π := by
    rw [← Zsqrtd.norm_eq_mul_conj, hN]; simp
  have hnd : ¬star π ∣ π := by
    intro h
    have he := hπ.star.eq_of_associated hπ (hps.irreducible.associated_of_dvd hp.irreducible h)
    have him : π.im = 0 := by
      have := congrArg Zsqrtd.im he
      simp only [Zsqrtd.im_star] at this
      omega
    rw [norm_eq, him] at hN
    have hk : ℓ = π.re.natAbs * π.re.natAbs := by
      have := Int.natAbs_mul_self' π.re
      exact_mod_cast (by rw [this, ← hN]; ring : ((ℓ : ℕ) : ℤ) = π.re.natAbs * π.re.natAbs)
    have := hℓ.out
    rw [hk] at this
    rcases Nat.prime_mul_iff.1 this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact Nat.not_prime_one (h2 ▸ h1)
  have hor : ∀ γ ∈ prim (ℓ * m), π ∣ γ ∨ star π ∣ γ := by
    intro γ hγ
    have h : π ∣ γ * star γ := by
      rw [← Zsqrtd.norm_eq_mul_conj, (mem_prim.1 hγ).1]
      exact (dvd_mul_right π (star π)).trans ⟨m, by rw [← hℓπ]; push_cast; ring⟩
    rcases hp.dvd_or_dvd h with h | h
    · exact Or.inl h
    · exact Or.inr (dvd_of_dvd_star h)
  have hand : ∀ γ : ℤ[i], π ∣ γ ∧ star π ∣ γ ↔ (ℓ : ℤ[i]) ∣ γ := by
    intro γ
    constructor
    · rintro ⟨⟨δ, rfl⟩, h⟩
      rcases hps.dvd_or_dvd h with h | ⟨ε, rfl⟩
      · exact absurd h hnd
      · exact ⟨ε, by rw [hℓπ]; ring⟩
    · intro h
      rw [hℓπ] at h
      exact ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩
  set A := (prim (ℓ * m)).filter (π ∣ ·)
  set B := (prim (ℓ * m)).filter (star π ∣ ·)
  have hU : A ∪ B = prim (ℓ * m) := by
    rw [← filter_or]; exact filter_true_of_mem hor
  have hI : A ∩ B = (prim (ℓ * m)).filter ((ℓ : ℤ[i]) ∣ ·) := by
    rw [← filter_and]; exact filter_congr fun γ _ => hand γ
  have key : ∑ γ ∈ A ∪ B, γ + ∑ γ ∈ A ∩ B, γ = ∑ γ ∈ A, γ + ∑ γ ∈ B, γ := sum_union_inter
  rw [hU, hI, sum_prim_dvd hπ hN, sum_prim_dvd hπ.star hNs] at key
  have hL : ∑ γ ∈ (prim (ℓ * m)).filter ((ℓ : ℤ[i]) ∣ ·), γ =
      if ℓ ∣ m then (ℓ : ℤ[i]) * G (m / ℓ) else 0 := by
    have hk : (ℓ : ℤ[i]).norm = ((ℓ ^ 2 : ℕ) : ℤ) := by
      rw [Zsqrtd.norm_natCast]; push_cast; ring
    split_ifs with hm
    · obtain ⟨m', rfl⟩ := hm
      rw [Nat.mul_div_cancel_left _ hℓ.out.pos, show ℓ * (ℓ * m') = ℓ ^ 2 * m' by ring]
      exact sum_prim_dvd (by simpa using isPrimary_intCast.2 (show (ℓ : ℤ) % 4 = 1 by omega))
        hk m'
    · refine sum_eq_zero fun γ hγ => absurd ?_ hm
      rw [mem_filter] at hγ
      exact dvd_of_norm_sq hℓ.out.pos hk (mem_prim.1 hγ.1).1 hγ.2
  rw [G]
  linear_combination key - hL

/-- `G ℓ = π + π̄` for every primary `π` of norm `ℓ ≡ 1 (mod 4)`. -/
theorem G_prime_split {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (h4 : ℓ % 4 = 1) {π : ℤ[i]}
    (hπ : IsPrimary π) (hN : π.norm = ℓ) : G ℓ = π + star π := by
  have := G_prime_mul_split h4 hπ hN 1
  rw [mul_one, G_one, mul_one, ite_eq_right (Nat.Prime.not_dvd_one hℓ.out), sub_zero] at this
  exact this

theorem G_prime_inert {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (h4 : ℓ % 4 = 3) : G ℓ = 0 := by
  have := G_prime_mul_inert h4 1
  rwa [mul_one, ite_eq_right (Nat.Prime.not_dvd_one hℓ.out)] at this

theorem odd_prime_mod_four {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) : ℓ % 4 = 1 ∨ ℓ % 4 = 3 := by
  have := Nat.odd_iff.1 (hℓ.odd_of_ne_two h2)
  omega

/-- The Hecke relation in `ℤ[i]`: `G (ℓ m) = G ℓ · G m - [ℓ ∣ m] ℓ G (m / ℓ)`, and `G ℓ` is real. -/
theorem G_prime_mul {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (m : ℕ) :
    G (ℓ * m) = G ℓ * G m - (if ℓ ∣ m then (ℓ : ℤ[i]) * G (m / ℓ) else 0) ∧ (G ℓ).im = 0 := by
  have := Fact.mk hℓ
  rcases odd_prime_mod_four hℓ h2 with h4 | h4
  · obtain ⟨π, hπ, hN⟩ := exists_isPrimary_norm h4
    rw [G_prime_split h4 hπ hN]
    exact ⟨G_prime_mul_split h4 hπ hN m, by simp⟩
  · rw [G_prime_inert h4, G_prime_mul_inert h4]
    refine ⟨?_, rfl⟩
    split_ifs <;> ring

/-- The Hecke relation (H) at an odd prime (`docs/hecke-gauss.md` §3). -/
theorem coeff_prime_mul {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (m : ℕ) :
    coeff (ℓ * m) = coeff ℓ * coeff m - if ℓ ∣ m then (ℓ : ℤ) * coeff (m / ℓ) else 0 := by
  obtain ⟨h, him⟩ := G_prime_mul hℓ h2 m
  simp only [coeff_eq_re_G, h]
  split_ifs <;> simp [Zsqrtd.re_mul, him]

/-! ### §4 Multiplicativity and prime powers -/

theorem coeff_two_mul (m : ℕ) : coeff (2 * m) = 0 := by
  have : reps (2 * m) = ∅ := by
    refine filter_eq_empty_iff.2 fun p _ ⟨h1, h2, hn⟩ => ?_
    have ha := Int.sq_emod_four_eq_one_of_odd (Int.odd_iff.2 (by omega : p.1 % 2 = 1))
    have hb := Int.sq_emod_four_eq_one_of_odd (Int.odd_iff.2 h2)
    generalize p.1 ^ 2 = A at *
    generalize p.2 ^ 2 = B at *
    push_cast at hn
    omega
  rw [coeff, this, sum_empty]
  rfl

theorem coeff_two_pow {k : ℕ} (hk : k ≠ 0) : coeff (2 ^ k) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [pow_succ', coeff_two_mul]

theorem coeff_prime_pow_add_two {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) (k : ℕ) :
    coeff (ℓ ^ (k + 2)) = coeff ℓ * coeff (ℓ ^ (k + 1)) - ℓ * coeff (ℓ ^ k) := by
  have h : ℓ ^ (k + 1) / ℓ = ℓ ^ k := by rw [pow_succ', Nat.mul_div_cancel_left _ hℓ.pos]
  rw [pow_succ' ℓ (k + 1), coeff_prime_mul hℓ h2, h, ite_eq_left (dvd_pow_self ℓ (by omega))]

/-- `coeff` is multiplicative: induction on a prime factor, using (H). -/
theorem coeff_mul {m n : ℕ} (h : m.Coprime n) : coeff (m * n) = coeff m * coeff n := by
  have hc1 : coeff 1 = 1 := by rw [coeff_eq_re_G, G_one]; rfl
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · rw [Nat.coprime_zero_left] at h
      subst h
      simp [hc1]
    · simp [hc1]
  by_cases h2 : 2 ∣ m
  · obtain ⟨k, rfl⟩ := h2
    rw [mul_assoc, coeff_two_mul, coeff_two_mul, zero_mul]
  obtain ⟨ℓ, hℓ, m', rfl⟩ : ∃ ℓ, ℓ.Prime ∧ ℓ ∣ m :=
    ⟨m.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd m⟩
  have hℓ2 : ℓ ≠ 2 := fun h' => h2 (h' ▸ dvd_mul_right ℓ m')
  have hm'0 : 0 < m' := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hℓn : ¬ℓ ∣ n := fun hd =>
    hℓ.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h (dvd_mul_right ℓ m') hd)
  have hcop : m'.Coprime n := Nat.Coprime.coprime_dvd_left (dvd_mul_left m' ℓ) h
  rw [mul_assoc, coeff_prime_mul hℓ hℓ2, coeff_prime_mul hℓ hℓ2,
    ih m' (lt_mul_left hm'0 hℓ.one_lt) hcop]
  by_cases hd : ℓ ∣ m'
  · obtain ⟨m'', rfl⟩ := hd
    have hm''0 : 0 < m'' := Nat.pos_of_ne_zero (by rintro rfl; simp at hm'0)
    have hlt : m'' < ℓ * (ℓ * m'') :=
      (lt_mul_left hm''0 hℓ.one_lt).trans (lt_mul_left (Nat.mul_pos hℓ.pos hm''0) hℓ.one_lt)
    have hcop' : m''.Coprime n := Nat.Coprime.coprime_dvd_left ⟨ℓ * ℓ, by ring⟩ h
    have e1 : ℓ * m'' * n / ℓ = m'' * n := by rw [mul_assoc, Nat.mul_div_cancel_left _ hℓ.pos]
    have e2 : ℓ * m'' / ℓ = m'' := Nat.mul_div_cancel_left _ hℓ.pos
    rw [ite_eq_left (dvd_mul_of_dvd_left (dvd_mul_right ℓ m'') n),
      ite_eq_left (dvd_mul_right ℓ m''), e1, e2, ih m'' hlt hcop']
    ring
  · rw [ite_eq_right hd, ite_eq_right fun hd' => (hℓ.dvd_mul.1 hd').elim hd hℓn]
    ring

end WeakBSD32a.Hecke
