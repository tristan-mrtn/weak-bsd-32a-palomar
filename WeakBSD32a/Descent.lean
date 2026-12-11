/-
Copyright (c) 2026 Tristan Martin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Martin (with Claude Code, Opus 5.5)
-/
module

public import Mathlib

public section

/-!
# Descent by `2`-isogeny on `y² = x³ - p²x`, `p ≡ 3 (mod 8)`

Every rational point of `E : y² = x³ - p²x` has `y = 0` (`eq_zero_of_sq_eq`). The paper proof is
`docs/descent.md` (§ numbers below refer to it): a Fermat-style infinite descent on the denominator
of `x`, through the `2`-isogeny `E → E' : Y² = X³ + 4p²X` and back. There is no group law and no
heights; everything is explicit rational maps.

* `S p`: the `x` with `x³ - p²x` a nonzero square; `S' p`: the `X` with `X³ + 4p²X` one.
* `φ p x = (x² - p²)/x` and `ψ p X = (X² + 4p²)/(4X)`, the isogenies on `x`-coordinates.
-/

namespace WeakBSD32a.Descent

variable (p : ℕ)

/-- `x`-coordinates of the points of `y² = x³ - p²x` with `y ≠ 0`. -/
def S : Set ℚ := {x | ∃ y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x}

/-- `X`-coordinates of the points of `Y² = X³ + 4p²X` with `Y ≠ 0`. -/
def S' : Set ℚ := {X | ∃ Y : ℚ, Y ≠ 0 ∧ Y ^ 2 = X ^ 3 + 4 * (p : ℚ) ^ 2 * X}

/-- The isogeny `E → E'` on `x`-coordinates. -/
def φ (x : ℚ) : ℚ := (x ^ 2 - (p : ℚ) ^ 2) / x

/-- The dual isogeny `E' → E` on `x`-coordinates. -/
def ψ (X : ℚ) : ℚ := (X ^ 2 + 4 * (p : ℚ) ^ 2) / (4 * X)

variable {p}

/-! ### §1: translations by the `2`-torsion -/

section Translations

variable {x : ℚ}

theorem ne_zero_of_mem_S (hx : x ∈ S p) : x ≠ 0 := by
  rintro rfl
  obtain ⟨y, hy, e⟩ := hx
  exact hy (by simpa using e)

theorem sub_ne_zero_of_mem_S (hx : x ∈ S p) : x - p ≠ 0 := by
  intro h
  obtain ⟨y, hy, e⟩ := hx
  have : x = p := by linear_combination h
  subst this
  exact hy (pow_eq_zero_iff two_ne_zero |>.1 (by rw [e]; ring))

theorem add_ne_zero_of_mem_S (hx : x ∈ S p) : x + p ≠ 0 := by
  intro h
  obtain ⟨y, hy, e⟩ := hx
  have : x = -p := by linear_combination h
  subst this
  exact hy (pow_eq_zero_iff two_ne_zero |>.1 (by rw [e]; ring))

variable (hp : p ≠ 0)
include hp

theorem τ₀_mem_S (hx : x ∈ S p) : -(p : ℚ) ^ 2 / x ∈ S p := by
  have h0 := ne_zero_of_mem_S hx
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp
  obtain ⟨y, hy, e⟩ := hx
  refine ⟨p ^ 2 * y / x ^ 2, by positivity, ?_⟩
  rw [show ((p : ℚ) ^ 2 * y / x ^ 2) ^ 2 = p ^ 4 / x ^ 4 * y ^ 2 by ring, e]
  field_simp
  ring

theorem τ₁_mem_S (hx : x ∈ S p) : p * (x + p) / (x - p) ∈ S p := by
  have h0 := ne_zero_of_mem_S hx
  have h1 := sub_ne_zero_of_mem_S hx
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp
  obtain ⟨y, hy, e⟩ := hx
  refine ⟨-2 * p ^ 2 * y / (x - p) ^ 2, by simp [hy, hp', h1], ?_⟩
  rw [div_pow, mul_pow, e]
  field_simp
  ring

theorem τ₂_mem_S (hx : x ∈ S p) : -p * (x - p) / (x + p) ∈ S p := by
  have h0 := ne_zero_of_mem_S hx
  have h1 := add_ne_zero_of_mem_S hx
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp
  obtain ⟨y, hy, e⟩ := hx
  refine ⟨2 * p ^ 2 * y / (x + p) ^ 2, by simp [hy, hp', h1], ?_⟩
  rw [div_pow, mul_pow, e]
  field_simp
  ring

theorem φ_τ₀ (hx : x ∈ S p) : φ p (-(p : ℚ) ^ 2 / x) = φ p x := by
  have h0 := ne_zero_of_mem_S hx
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp
  unfold φ
  field_simp
  ring

theorem φ_τ₁ (hx : x ∈ S p) : φ p (p * (x + p) / (x - p)) = 4 * (p : ℚ) ^ 2 / φ p x := by
  have h0 := ne_zero_of_mem_S hx
  have h1 := sub_ne_zero_of_mem_S hx
  have h2 := add_ne_zero_of_mem_S hx
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have h4 : x ^ 2 - (p : ℚ) ^ 2 ≠ 0 := by
    rw [show x ^ 2 - (p : ℚ) ^ 2 = (x - p) * (x + p) by ring]; exact mul_ne_zero h1 h2
  unfold φ
  rw [eq_div_iff (div_ne_zero h4 h0)]
  field_simp
  ring

theorem φ_τ₂ (hx : x ∈ S p) : φ p (-p * (x - p) / (x + p)) = 4 * (p : ℚ) ^ 2 / φ p x := by
  have h0 := ne_zero_of_mem_S hx
  have h1 := sub_ne_zero_of_mem_S hx
  have h2 := add_ne_zero_of_mem_S hx
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have h4 : x ^ 2 - (p : ℚ) ^ 2 ≠ 0 := by
    rw [show x ^ 2 - (p : ℚ) ^ 2 = (x - p) * (x + p) by ring]; exact mul_ne_zero h1 h2
  unfold φ
  rw [eq_div_iff (div_ne_zero h4 h0)]
  field_simp
  ring

end Translations

/-! ### §2–3: square classes -/

/-- If `x (x² + k)` is a rational square, then `x = c z²` with `c ∣ k`: for `x = a/D`,
`gcd(aD, a² + kD²)` divides `k`, and `aD (a² + kD²)` is a square. -/
theorem exists_dvd_eq_mul_sq {k : ℤ} {x y : ℚ} (hx : x ≠ 0) (h : y ^ 2 = x * (x ^ 2 + k)) :
    ∃ c : ℤ, c ∣ k ∧ ∃ z : ℚ, x = c * z ^ 2 := by
  have hD : (x.den : ℤ) ≠ 0 := by positivity
  have ha : x.num ≠ 0 := Rat.num_ne_zero.2 hx
  have hcop : IsCoprime x.num (x.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; exact x.reduced
  have hxa : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  set m := x.num * x.den with hm
  set n := x.num ^ 2 + k * (x.den : ℤ) ^ 2 with hn
  -- `m n` is a square
  obtain ⟨w, hw⟩ : IsSquare (m * n) := by
    refine Rat.isSquare_intCast_iff.1 ⟨y * x.den ^ 2, ?_⟩
    push_cast [hm, hn]
    rw [hxa]
    linear_combination -(x.den : ℚ) ^ 4 * h
  -- `gcd(m, n) ∣ k`
  have hnD : IsCoprime n (x.den : ℤ) := by
    have := (hcop.pow_left (m := 2)).add_mul_left_left (k * x.den)
    convert this using 1
    ring
  set g := Int.gcd m n
  have hgD : IsCoprime (g : ℤ) (x.den : ℤ) := hnD.of_isCoprime_of_dvd_left (Int.gcd_dvd_right m n)
  have hga : (g : ℤ) ∣ x.num := hgD.dvd_of_dvd_mul_right (Int.gcd_dvd_left m n)
  have hgk : (g : ℤ) ∣ k := by
    have : (g : ℤ) ∣ k * (x.den : ℤ) ^ 2 := by
      have := dvd_sub (Int.gcd_dvd_right m n) (dvd_mul_of_dvd_left hga x.num)
      convert this using 1
      rw [hn]
      ring
    exact (hgD.pow_right (n := 2)).dvd_of_dvd_mul_right this
  -- `m = g m'`, `n = g n'`, `gcd(m', n') = 1`, `m' n'` a square
  have hg0 : 0 < g := Int.gcd_pos_of_ne_zero_left _ (mul_ne_zero ha hD)
  obtain ⟨m', n', hmn, hm', hn'⟩ := Int.exists_gcd_one hg0
  replace hm' : m = m' * g := hm'
  replace hn' : n = n' * g := hn'
  have hgw : (g : ℤ) ∣ w := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨m' * n', by rw [sq, ← hw, hm', hn']; ring⟩
  obtain ⟨w', rfl⟩ := hgw
  have hgz : (g : ℤ) ≠ 0 := by positivity
  have hsq : m' * n' = w' ^ 2 := by
    have : (g : ℤ) ^ 2 * (m' * n') = (g : ℤ) ^ 2 * w' ^ 2 := by
      rw [hm', hn'] at hw; linear_combination hw
    exact mul_left_cancel₀ (pow_ne_zero 2 hgz) this
  obtain ⟨s, hs | hs⟩ := Int.sq_of_gcd_eq_one hmn hsq
  · refine ⟨g, hgk, s / x.den, ?_⟩
    have : ((x.num * x.den : ℤ) : ℚ) = ((s ^ 2 * g : ℤ) : ℚ) := by rw [← hs, ← hm', hm]
    push_cast at this
    rw [hxa] at this
    rw [div_pow, mul_div_assoc', eq_div_iff (by positivity)]
    linear_combination this
  · refine ⟨-g, (neg_dvd).2 hgk, s / x.den, ?_⟩
    have : ((x.num * x.den : ℤ) : ℚ) = ((-s ^ 2 * g : ℤ) : ℚ) := by rw [← hs, ← hm', hm]
    push_cast at this
    rw [hxa] at this
    rw [div_pow, mul_div_assoc', eq_div_iff (by positivity)]
    push_cast
    linear_combination this

/-- §2: the square class of `x ∈ S` is `1`, `-1`, `p` or `-p`. -/
theorem sq_class_of_mem_S (hp : p.Prime) {x : ℚ} (hx : x ∈ S p) :
    ∃ z : ℚ, x = z ^ 2 ∨ x = -z ^ 2 ∨ x = p * z ^ 2 ∨ x = -p * z ^ 2 := by
  have h0 := ne_zero_of_mem_S hx
  obtain ⟨y, -, e⟩ := hx
  obtain ⟨c, hc, z, rfl⟩ := exists_dvd_eq_mul_sq (k := -(p : ℤ) ^ 2) (y := y) h0
    (by push_cast; linear_combination e)
  have : c.natAbs ∣ p ^ 2 := by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.2 hc
  obtain ⟨i, hi, hci⟩ := (Nat.dvd_prime_pow hp).1 this
  have hc' : c = ((p ^ i : ℕ) : ℤ) ∨ c = -((p ^ i : ℕ) : ℤ) := hci ▸ Int.natAbs_eq c
  interval_cases i <;> rcases hc' with rfl | rfl
  · exact ⟨z, Or.inl (by push_cast; ring)⟩
  · exact ⟨z, Or.inr (Or.inl (by push_cast; ring))⟩
  · exact ⟨z, Or.inr (Or.inr (Or.inl (by push_cast; ring)))⟩
  · exact ⟨z, Or.inr (Or.inr (Or.inr (by push_cast; ring)))⟩
  · exact ⟨p * z, Or.inl (by push_cast; ring)⟩
  · exact ⟨p * z, Or.inr (Or.inl (by push_cast; ring))⟩

/-- For `e w² ∈ S'`, with `w = k/m`: `e (e²k⁴ + 4p²m⁴)` is a square in `ℤ`. -/
theorem isSquare_int_of_mem_S' {e : ℤ} {w : ℚ} (hw : w ≠ 0) (h : (e : ℚ) * w ^ 2 ∈ S' p) :
    IsSquare (e * (e ^ 2 * w.num ^ 4 + 4 * (p : ℤ) ^ 2 * (w.den : ℤ) ^ 4)) := by
  obtain ⟨Y, -, hY⟩ := h
  have hk : (w.num : ℚ) = w * w.den := (Rat.mul_den_eq_num w).symm
  have hD : (w.den : ℚ) ≠ 0 := by positivity
  refine Rat.isSquare_intCast_iff.1 ⟨Y * w.den ^ 3 / w.num, ?_⟩
  push_cast
  rw [hk, div_mul_div_comm, eq_div_iff (by positivity)]
  linear_combination -(w.den : ℚ) ^ 6 * hY

/-- `-1` is not a square mod `p ≡ 3 (mod 4)`. -/
theorem not_sq_neg_one (hp : p.Prime) (h4 : p % 4 = 3) {t : ZMod p} (ht : t ^ 2 = -1) : False :=
  have := Fact.mk hp
  ZMod.exists_sq_eq_neg_one_iff.1 ⟨t, by rw [← ht]; ring⟩ h4

/-- If `p ≡ 3 (mod 4)` divides `k⁴ + u m⁴` with `u = 1` or `4`, then `p` divides `k` and `m`. -/
theorem not_dvd_fourth (hp : p.Prime) (h4 : p % 4 = 3) {k m : ℤ} (hkm : IsCoprime k m) {u : ℤ}
    (hu : u = 1 ∨ u = 4) (h : (p : ℤ) ∣ k ^ 4 + u * m ^ 4) : False := by
  have := Fact.mk hp
  have hz : (k : ZMod p) ^ 4 + (u : ZMod p) * (m : ZMod p) ^ 4 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h
    push_cast at this
    exact this
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h2
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h2)
    have := Nat.le_of_dvd two_pos this
    have := hp.two_le
    omega
  by_cases hm : (m : ZMod p) = 0
  · rw [hm] at hz
    have hk : (k : ZMod p) = 0 := pow_eq_zero_iff (n := 4) (by norm_num) |>.1 (by simpa using hz)
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hk hm
    have hu' := hkm.isUnit_of_dvd' hk hm
    rw [Int.isUnit_iff] at hu'
    have := hp.two_le
    omega
  · rcases hu with rfl | rfl
    · refine not_sq_neg_one hp h4 (t := ((k : ZMod p) / m) ^ 2) ?_
      field_simp
      linear_combination hz
    · refine not_sq_neg_one hp h4 (t := (k : ZMod p) ^ 2 / (2 * (m : ZMod p) ^ 2)) ?_
      field_simp
      push_cast at hz
      linear_combination hz

theorem prime_dvd_of_mul_cube {q : ℤ} (hq : Prime q) {e N v : ℤ} (h : e * q ^ 3 * N = v * v)
    (he : ¬ q ∣ e) : q ∣ N := by
  have h1 : q ∣ v := hq.dvd_of_dvd_pow (n := 2) ⟨e * q ^ 2 * N, by rw [sq, ← h]; ring⟩
  obtain ⟨v₁, rfl⟩ := h1
  have h2 : e * q * N = v₁ * v₁ := by
    have hq0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq.ne_zero
    exact mul_left_cancel₀ hq0 (by linear_combination h)
  have h3 : q ∣ v₁ := hq.dvd_of_dvd_pow (n := 2) ⟨e * N, by rw [sq, ← h2]; ring⟩
  obtain ⟨v₂, rfl⟩ := h3
  have h4 : e * N = q * (v₂ * v₂) :=
    mul_left_cancel₀ hq.ne_zero (by linear_combination h2)
  exact (hq.dvd_or_dvd ⟨_, h4⟩).resolve_left he

theorem two_mul_sq_not_mem_S' (h8 : p % 8 = 3) {w : ℚ} (hw : w ≠ 0) :
    (2 : ℚ) * w ^ 2 ∉ S' p := by
  intro h
  obtain ⟨v, hv⟩ := isSquare_int_of_mem_S' (e := 2) hw (by exact_mod_cast h)
  set k := w.num
  set m : ℤ := (w.den : ℤ)
  -- `8 (k⁴ + p²m⁴) = v²`, so `k⁴ + p²m⁴ = 2 v₂²`
  have hv1 : Even v := by
    have : Even (v * v) := ⟨4 * (k ^ 4 + p ^ 2 * m ^ 4), by linear_combination -hv⟩
    exact (Int.even_mul.1 this).elim id id
  obtain ⟨v₁, rfl⟩ := hv1
  have hv2 : Even v₁ := by
    have : Even (v₁ * v₁) := ⟨k ^ 4 + p ^ 2 * m ^ 4,
      mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num) (by linear_combination -hv)⟩
    exact (Int.even_mul.1 this).elim id id
  obtain ⟨v₂, rfl⟩ := hv2
  have hN : k ^ 4 + (p : ℤ) ^ 2 * m ^ 4 = 2 * v₂ ^ 2 :=
    mul_left_cancel₀ (show (8 : ℤ) ≠ 0 by norm_num) (by linear_combination hv)
  -- mod 16, `p² ≡ 9`, which forces `k` and `m` both even
  have hp9 : (p : ZMod 16) ^ 2 = 9 := by
    have : (p : ZMod 16) = ((p % 16 : ℕ) : ZMod 16) := (ZMod.natCast_mod p 16).symm
    rw [this]
    have : p % 16 = 3 ∨ p % 16 = 11 := by omega
    rcases this with h | h <;> rw [h] <;> decide
  have h16 := congrArg (fun z : ℤ => (z : ZMod 16)) hN
  push_cast at h16
  rw [hp9] at h16
  have key : ∀ a b c : ZMod 16, a ^ 4 + 9 * b ^ 4 = 2 * c ^ 2 → a ^ 4 = 0 ∧ b ^ 4 = 0 := by
    decide
  obtain ⟨hk, hm⟩ := key _ _ _ h16
  have even_of (z : ℤ) (hz : (z : ZMod 16) ^ 4 = 0) : 2 ∣ z := by
    have : (16 : ℤ) ∣ z ^ 4 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (z ^ 4) 16).1 (by push_cast; exact hz)
      exact_mod_cast this
    exact Int.prime_two.dvd_of_dvd_pow (dvd_trans ⟨8, by norm_num⟩ this)
  have h2k := even_of k hk
  have h2m := even_of m hm
  have hcop : IsCoprime k m := by rw [Int.isCoprime_iff_gcd_eq_one]; exact w.reduced
  have := Int.isUnit_iff.1 (hcop.isUnit_of_dvd' h2k h2m)
  omega

theorem p_mul_sq_not_mem_S' (hp : p.Prime) (h4 : p % 4 = 3) {w : ℚ} (hw : w ≠ 0) :
    (p : ℚ) * w ^ 2 ∉ S' p := by
  intro h
  obtain ⟨v, hv⟩ := isSquare_int_of_mem_S' (e := p) hw (by exact_mod_cast h)
  have hcop : IsCoprime w.num (w.den : ℤ) := by rw [Int.isCoprime_iff_gcd_eq_one]; exact w.reduced
  have hq : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  refine not_dvd_fourth hp h4 hcop (u := 4) (Or.inr rfl)
    (prime_dvd_of_mul_cube hq (e := 1) (v := v) ?_ (fun h => hq.not_isUnit (isUnit_of_dvd_one h)))
  linear_combination hv

theorem two_mul_p_mul_sq_not_mem_S' (hp : p.Prime) (h4 : p % 4 = 3) {w : ℚ} (hw : w ≠ 0) :
    2 * (p : ℚ) * w ^ 2 ∉ S' p := by
  intro h
  obtain ⟨v, hv⟩ := isSquare_int_of_mem_S' (e := 2 * p) hw (by exact_mod_cast h)
  have hcop : IsCoprime w.num (w.den : ℤ) := by rw [Int.isCoprime_iff_gcd_eq_one]; exact w.reduced
  have hq : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have h8 : ¬ (p : ℤ) ∣ 8 := by
    intro hd
    have : p ∣ 8 := by exact_mod_cast hd
    have h2 : p ∣ 2 ^ 3 := this
    have := Nat.le_of_dvd two_pos (hp.dvd_of_dvd_pow h2)
    omega
  refine not_dvd_fourth hp h4 hcop (u := 1) (Or.inl rfl)
    (prime_dvd_of_mul_cube hq (e := 8) (v := v) ?_ h8)
  linear_combination hv

/-- §3: every `X ∈ S'` is a square. This is where `p ≡ 3 (mod 8)` is used. -/
theorem isSquare_of_mem_S' (hp : p.Prime) (h8 : p % 8 = 3) {X : ℚ} (hX : X ∈ S' p) :
    IsSquare X := by
  have h4 : p % 4 = 3 := by omega
  obtain ⟨Y, hY, e⟩ := id hX
  have hX0 : X ≠ 0 := by rintro rfl; exact hY (by simpa using e)
  have hXpos : 0 < X := by
    have : 0 < X * (X ^ 2 + 4 * p ^ 2) := by
      rw [show X * (X ^ 2 + 4 * p ^ 2) = Y ^ 2 by rw [e]; ring]
      positivity
    exact (pos_iff_pos_of_mul_pos this).2 (by positivity)
  obtain ⟨c, hc, z, hcz⟩ := exists_dvd_eq_mul_sq (k := 2 ^ 2 * (p : ℤ) ^ 2) (y := Y) hX0
    (by push_cast; linear_combination e)
  have hz : z ≠ 0 := by rintro rfl; simp [hX0] at hcz
  have hc0 : 0 < c := by
    have : (0 : ℚ) < c * z ^ 2 := hcz ▸ hXpos
    by_contra hneg
    have : (c : ℚ) ≤ 0 := by exact_mod_cast not_lt.1 hneg
    nlinarith [mul_nonneg (neg_nonneg.2 this) (sq_nonneg z)]
  have hcn : c.natAbs ∣ 2 ^ 2 * p ^ 2 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.2 hc
  obtain ⟨c₁, c₂, h₁, h₂, hc₁₂⟩ := Nat.dvd_mul.1 hcn
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h₁
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).1 h₂
  have hcq : (c : ℚ) = 2 ^ i * (p : ℚ) ^ j := by
    have : (c : ℤ) = ((2 ^ i * p ^ j : ℕ) : ℤ) := by rw [hc₁₂]; exact (Int.natAbs_of_nonneg hc0.le).symm
    rw [this]; push_cast; ring
  rw [hcq] at hcz
  subst hcz
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  interval_cases i <;> interval_cases j
  · exact ⟨z, by ring⟩
  · exact absurd hX (by simpa using p_mul_sq_not_mem_S' hp h4 hz)
  · exact ⟨p * z, by ring⟩
  · exact absurd hX (by simpa using two_mul_sq_not_mem_S' h8 hz)
  · exact absurd hX (by simpa [mul_assoc] using two_mul_p_mul_sq_not_mem_S' hp h4 hz)
  · exact absurd hX (by simpa [mul_pow, mul_assoc, mul_left_comm] using
      two_mul_sq_not_mem_S' h8 (mul_ne_zero hp0 hz))
  · exact ⟨2 * z, by ring⟩
  · exact absurd hX (by simpa [mul_pow, mul_assoc, mul_left_comm] using
      p_mul_sq_not_mem_S' hp h4 (mul_ne_zero two_ne_zero hz))
  · exact ⟨2 * p * z, by ring⟩

/-- Corollary of §2: some translate of `x ∈ S` is a square in `S`, and its image under `φ` is
`φ x` or `4p²/φ x`. -/
theorem exists_sq_translate (hp : p.Prime) {x : ℚ} (hx : x ∈ S p) :
    ∃ x' ∈ S p, IsSquare x' ∧ (φ p x' = φ p x ∨ φ p x' = 4 * (p : ℚ) ^ 2 / φ p x) := by
  have hp0 := hp.ne_zero
  have h0 := ne_zero_of_mem_S hx
  have h1 := sub_ne_zero_of_mem_S hx
  have h2 := add_ne_zero_of_mem_S hx
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp0
  obtain ⟨y, hy, e⟩ := id hx
  obtain ⟨z, hz | hz | hz | hz⟩ := sq_class_of_mem_S hp hx
  · exact ⟨x, hx, ⟨z, by rw [hz]; ring⟩, Or.inl rfl⟩
  · refine ⟨_, τ₀_mem_S hp0 hx, ⟨p / z, ?_⟩, Or.inl (φ_τ₀ hp0 hx)⟩
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz; exact h0 hz
    rw [hz]; field_simp
  · refine ⟨_, τ₁_mem_S hp0 hx, ⟨p * z * y / (x * (x - p)), ?_⟩, Or.inr (φ_τ₁ hp0 hx)⟩
    field_simp
    rw [e, hz]
    ring
  · refine ⟨_, τ₂_mem_S hp0 hx, ⟨p * z * y / (x * (x + p)), ?_⟩, Or.inr (φ_τ₂ hp0 hx)⟩
    field_simp
    rw [e, hz]
    ring

/-! ### §4: lifting along the isogenies -/

/-- §4a: a square `x ∈ S` is `ψ X` for some `X ∈ S'`. -/
theorem exists_ψ_eq (hp : p ≠ 0) {x : ℚ} (hx : x ∈ S p) (hsq : IsSquare x) :
    ∃ X ∈ S' p, ψ p X = x := by
  obtain ⟨u, rfl⟩ := hsq
  have h0 := ne_zero_of_mem_S hx
  have hu : u ≠ 0 := by rintro rfl; simp at h0
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp
  obtain ⟨y, hy, e⟩ := hx
  set v := y / u
  have hv : v ^ 2 = u ^ 4 - p ^ 2 := by
    simp only [v]; rw [div_pow, e]; field_simp
  have hX : 2 * (u ^ 2 + v) ≠ 0 := by
    intro h
    have : v = -u ^ 2 := by linear_combination h / 2
    rw [this] at hv
    exact hp' (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination hv))
  have key : (2 * (u ^ 2 + v)) ^ 2 + 4 * p ^ 2 = 4 * u ^ 2 * (2 * (u ^ 2 + v)) := by
    linear_combination 4 * hv
  refine ⟨2 * (u ^ 2 + v), ⟨2 * u * (2 * (u ^ 2 + v)), by simp [hu, hX], ?_⟩, ?_⟩
  · linear_combination (-(2 * (u ^ 2 + v))) * key
  · have hv0 : u ^ 2 + v ≠ 0 := fun h => hX (by rw [h]; ring)
    unfold ψ
    rw [key]
    field_simp

/-- §4b: `X ↦ 4p²/X` preserves `S'` and `ψ`. -/
theorem inv_mem_S' (hp : p ≠ 0) {X : ℚ} (hX : X ∈ S' p) :
    4 * (p : ℚ) ^ 2 / X ∈ S' p ∧ ψ p (4 * (p : ℚ) ^ 2 / X) = ψ p X := by
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp
  obtain ⟨Y, hY, e⟩ := hX
  have h0 : X ≠ 0 := by rintro rfl; exact hY (by simpa using e)
  refine ⟨⟨4 * p ^ 2 * Y / X ^ 2, by simp [hY, hp', h0], ?_⟩, ?_⟩
  · rw [show (4 * (p : ℚ) ^ 2 * Y / X ^ 2) ^ 2 = 16 * p ^ 4 / X ^ 4 * Y ^ 2 by ring, e]
    field_simp
    ring
  · unfold ψ
    field_simp
    ring

/-- §4c: a square `X ∈ S'` is `φ x` for some `x ∈ S`. -/
theorem exists_φ_eq (hp : p ≠ 0) {X : ℚ} (hX : X ∈ S' p) (hsq : IsSquare X) :
    ∃ x ∈ S p, φ p x = X := by
  obtain ⟨t, rfl⟩ := hsq
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp
  obtain ⟨Y, hY, e⟩ := hX
  have ht : t ≠ 0 := by rintro rfl; exact hY (by simpa using e)
  set x := (t * t + Y / t) / 2
  have key : x ^ 2 - t * t * x = p ^ 2 := by
    simp only [x]
    rw [show ((t * t + Y / t) / 2) ^ 2 - t * t * ((t * t + Y / t) / 2) =
      (Y ^ 2 / t ^ 2 - t ^ 4) / 4 by ring, e]
    field_simp
    ring
  have hx0 : x ≠ 0 := by
    intro h
    rw [h] at key
    exact hp' (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination -key))
  refine ⟨x, ⟨t * x, by simp [ht, hx0], ?_⟩, ?_⟩
  · linear_combination (-x) * key
  · unfold φ
    rw [div_eq_iff hx0]
    linear_combination key

/-! ### §5: denominators -/

/-- §5a: `den x ≤ den (φ x)`. -/
theorem den_le_den_φ (x : ℚ) (hx : x ≠ 0) : x.den ≤ (φ p x).den := by
  set X := φ p x
  have h : X * x = x ^ 2 - p ^ 2 := by simp only [X, φ]; field_simp
  -- `x = a/D`, `X = R/S`: `R a D = (a² - p²D²) S`
  have hz : ((X.num * x.num * x.den : ℤ) : ℚ) =
      (((x.num ^ 2 - (p : ℤ) ^ 2 * x.den ^ 2) * X.den : ℤ) : ℚ) := by
    push_cast
    rw [← Rat.mul_den_eq_num X, ← Rat.mul_den_eq_num x]
    linear_combination ((x.den : ℚ)) ^ 2 * X.den * h
  have hz' : X.num * x.num * x.den = (x.num ^ 2 - (p : ℤ) ^ 2 * x.den ^ 2) * X.den := by
    exact_mod_cast hz
  -- so `D ∣ a² S`, hence `D ∣ S`
  have hd : (x.den : ℤ) ∣ x.num ^ 2 * X.den :=
    ⟨X.num * x.num + p ^ 2 * x.den * X.den, by linear_combination -hz'⟩
  have hd' : x.den ∣ x.num.natAbs ^ 2 * X.den := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.2 hd
  exact Nat.le_of_dvd X.den_pos ((x.reduced.pow_left 2).symm.dvd_of_dvd_mul_left hd')

/-- §5b: `den X < den (ψ X)` for a square `X ∈ S'`. -/
theorem den_lt_den_ψ (hp : p.Prime) (hp2 : p ≠ 2) {X : ℚ} (hX : X ∈ S' p) (hsq : IsSquare X) :
    X.den < (ψ p X).den := by
  have hX0 : X ≠ 0 := by
    obtain ⟨Y, hY, e⟩ := hX
    rintro rfl
    exact hY (by simpa using e)
  set x := ψ p X
  have h : 4 * X * x = X ^ 2 + 4 * p ^ 2 := by simp only [x, ψ]; field_simp
  -- `X = R/S`, `x = a/D`: `4 R a S = D (R² + 4p²S²)`
  have hz : ((4 * X.num * x.num * X.den : ℤ) : ℚ) =
      ((x.den * (X.num ^ 2 + 4 * (p : ℤ) ^ 2 * X.den ^ 2) : ℤ) : ℚ) := by
    push_cast
    rw [← Rat.mul_den_eq_num X, ← Rat.mul_den_eq_num x]
    linear_combination ((X.den : ℚ)) ^ 2 * x.den * h
  have hz' : 4 * X.num * x.num * X.den = x.den * (X.num ^ 2 + 4 * (p : ℤ) ^ 2 * X.den ^ 2) := by
    exact_mod_cast hz
  -- so `S ∣ R² D`, hence `S ∣ D` and `S ≤ D`
  have hd : (X.den : ℤ) ∣ X.num ^ 2 * x.den :=
    ⟨4 * X.num * x.num - 4 * p ^ 2 * X.den * x.den, by linear_combination -hz'⟩
  have hd' : X.den ∣ X.num.natAbs ^ 2 * x.den := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.2 hd
  have hle := Nat.le_of_dvd x.den_pos ((X.reduced.pow_left 2).symm.dvd_of_dvd_mul_left hd')
  refine lt_of_le_of_ne hle fun heq => ?_
  -- if `S = D`: `4 R a = R² + 4p²S²`, impossible by parity
  have heqz : (x.den : ℤ) = X.den := by exact_mod_cast heq.symm
  rw [heqz] at hz'
  have hS : (X.den : ℤ) ≠ 0 := by positivity
  have h2 : 4 * X.num * x.num = X.num ^ 2 + 4 * (p : ℤ) ^ 2 * X.den ^ 2 :=
    mul_right_cancel₀ hS (by linear_combination hz')
  obtain ⟨t, ht⟩ := (Rat.isSquare_iff.1 hsq).1
  have hpodd : Odd (p : ℤ) := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    exact ⟨k, by rw [hk]; push_cast; ring⟩
  rcases Int.even_or_odd X.num with hR | hR
  · -- `R` even: then `S` is odd, `R = 4t'²`, and `p²S² = 4(t'²a - t'⁴)` is both odd and even
    have hSodd : Odd (X.den : ℤ) := by
      rcases Int.even_or_odd (X.den : ℤ) with hS' | hS'
      · exfalso
        have h2R : 2 ∣ X.num.natAbs := by
          simpa using Int.natAbs_dvd_natAbs.2 (even_iff_two_dvd.1 hR)
        have h2S : 2 ∣ X.den := by
          simpa using Int.natAbs_dvd_natAbs.2 (even_iff_two_dvd.1 hS')
        have := Nat.dvd_gcd h2R h2S
        rw [X.reduced.gcd_eq_one] at this
        omega
      · exact hS'
    have ht2 : Even t := by
      rw [ht] at hR
      exact (Int.even_mul.1 hR).elim id id
    obtain ⟨t', rfl⟩ := ht2
    rw [ht] at h2
    have hodd : Odd ((p : ℤ) ^ 2 * X.den ^ 2) := hpodd.pow.mul hSodd.pow
    have heven : (p : ℤ) ^ 2 * X.den ^ 2 =
        2 * (2 * (t' * t' * x.num - t' * t' * (t' * t'))) :=
      mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num) (by linear_combination -h2)
    rw [heven] at hodd
    exact (Int.not_even_iff_odd.2 hodd) (even_two_mul _)
  · -- `R` odd: `R² = 4(Ra - p²S²)` is even
    have hRe : X.num ^ 2 = 2 * (2 * (X.num * x.num - p ^ 2 * X.den ^ 2)) := by
      linear_combination -h2
    have := hR.pow (n := 2)
    rw [hRe] at this
    exact (Int.not_even_iff_odd.2 this) (even_two_mul _)

/-! ### §6: the descent -/

/-- **Descent.** For `p ≡ 3 (mod 8)` prime, `x³ - p²x` is never a nonzero rational square. -/
theorem S_eq_empty (hp : p.Prime) (h8 : p % 8 = 3) : S p = ∅ := by
  have hp0 := hp.ne_zero
  have hp2 : p ≠ 2 := by omega
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.2 hne
  have hex : ∃ n, ∃ x ∈ S p, IsSquare x ∧ x.den = n := by
    obtain ⟨x, hx, hsq, -⟩ := exists_sq_translate hp hx₀
    exact ⟨_, x, hx, hsq, rfl⟩
  classical
  obtain ⟨x, hx, hsq, hn⟩ := Nat.find_spec hex
  -- 1. `x = ψ X`, and `X`, `X' = 4p²/X` are squares of `S'` with smaller denominators
  obtain ⟨X, hX, rfl⟩ := exists_ψ_eq hp0 hx hsq
  have hXsq := isSquare_of_mem_S' hp h8 hX
  obtain ⟨hX', hψ'⟩ := inv_mem_S' hp0 hX
  have hX'sq := isSquare_of_mem_S' hp h8 hX'
  have hlt := den_lt_den_ψ hp hp2 hX hXsq
  have hlt' := den_lt_den_ψ hp hp2 hX' hX'sq
  rw [hψ'] at hlt'
  -- 2. `X = φ x₁`
  obtain ⟨x₁, hx₁, hφ₁⟩ := exists_φ_eq hp0 hX hXsq
  -- 3. a square translate `x₂` of `x₁`
  obtain ⟨x₂, hx₂, hsq₂, hφ₂⟩ := exists_sq_translate hp hx₁
  -- 4. `den x₂ ≤ den (φ x₂) < den x`
  have hle := den_le_den_φ (p := p) x₂ (ne_zero_of_mem_S hx₂)
  have hmin := Nat.find_min' hex ⟨x₂, hx₂, hsq₂, rfl⟩
  rw [hφ₁] at hφ₂
  rcases hφ₂ with h | h <;> rw [h] at hle <;> omega

/-- Every rational point of `y² = x³ - p²x` has `y = 0`. -/
theorem eq_zero_of_sq_eq (hp : p.Prime) (h8 : p % 8 = 3) {x y : ℚ}
    (h : y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x) : y = 0 := by
  by_contra hy
  have : x ∈ S p := ⟨y, hy, h⟩
  rw [S_eq_empty hp h8] at this
  exact this

end WeakBSD32a.Descent
