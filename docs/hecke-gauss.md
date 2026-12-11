# Hecke and Gauss for `coeff`

Lean: `WeakBSD32a/Hecke.lean`, `WeakBSD32a/Gauss.lean`. Numerical check: `scripts/check_hecke_gauss.py`.

Recall `coeff n = ½ ∑ a`, over the pairs `(a, b) ∈ reps n`: `a ≡ 1 (mod 4)`, `b` odd, `a² + b² = 2n`.
We prove, for odd primes `ℓ` and coprime `m, n`:

* `coeff (m n) = coeff m · coeff n` (`coeff_mul`);
* `coeff (ℓᵏ⁺²) = coeff ℓ · coeff (ℓᵏ⁺¹) − ℓ · coeff (ℓᵏ)` (`coeff_prime_pow`);
* `coeff (2ᵏ) = 0` for `k ≥ 1` (`coeff_two_pow`);
* `ℓ − #{(x, y) ∈ 𝔽_ℓ² : y² = x³ − x} = coeff ℓ` (`trace_eq_coeff`, Gauss).

Notation: `ℤ[i]` is the ring of Gaussian integers, `N(x + yi) = x² + y²`, and `γ̄` is the conjugate.
`ℤ[i]` is a Euclidean domain, so irreducible elements are prime.

## 1. Primary elements

`γ = x + yi` is *primary* if `y` is even and `x + y ≡ 1 (mod 4)`.

**Lemma 1.1.** `γ` is primary iff `(2 + 2i) ∣ γ − 1`.

*Proof.* `(2 + 2i)(c + di) = 2(c − d) + 2(c + d)i`. If `γ − 1 = (2 + 2i)(c + di)`, then `y = 2(c + d)` is
even and `x + y − 1 = 4c`. Conversely, take `c = (x + y − 1)/4` and `d = (y − x + 1)/4`. These are
integers, because `y − x + 1 = 2y − (x + y − 1)` and `2y ≡ 0 (mod 4)`. ∎

**Lemma 1.2.**
1. If `α` and `β` are primary, so is `αβ`, because `αβ − 1 = (α − 1)β + (β − 1)`.
2. If `α` and `αβ` are primary, so is `β`, because `β − 1 = (αβ − 1) − (α − 1)β`.
3. The only primary unit is `1`. The units are `±1` and `±i`, and only `1` has `y` even and `x + y ≡ 1`.
   Hence two associated primary elements are equal: if `β = uα`, then `u` is primary by (2), so `u = 1`.
4. `γ̄` is primary iff `γ` is, because `x − y = (x + y) − 2y` and `2y ≡ 0 (mod 4)`.
5. An integer `c` is primary iff `c ≡ 1 (mod 4)`.
6. A primary element has odd norm, since `x` is odd and `y` is even.

## 2. `coeff` as a sum over primary elements

Let `P(n)` be the set of primary `γ` with `N γ = n`, and `G(n) = ∑_{γ ∈ P(n)} γ ∈ ℤ[i]`.

**Proposition 2.1.** `coeff n = Re G(n)`.

*Proof.* Multiplication by `1 + i` sends `γ = x + yi` to `(x − y) + (x + y)i`. If `γ ∈ P(n)`, the
pair `(a, b) = (x − y, x + y)` lies in `reps n`:

* `b ≡ 1 (mod 4)`;
* `a = b − 2y ≡ 1 (mod 4)`;
* `a² + b² = 2(x² + y²) = 2n`.

So we get a bijection from `P(n)` onto the pairs of `reps n` with `b ≡ 1 (mod 4)`. Its inverse is
`x = (a + b)/2`, `y = (b − a)/2`, and `y` is even because `b − a ≡ 0 (mod 4)`. The map
`(a, b) ↦ (a, −b)` sends these pairs bijectively onto the pairs with `b ≡ 3 (mod 4)`. Hence

    ∑_{reps n} a = 2 ∑_{P(n)} (x − y).

Finally, `γ ↦ γ̄` permutes `P(n)` (Lemma 1.2.4) and negates `y`, so `∑_{P(n)} y = 0`. ∎

**Corollary 2.2** (`coeff_two_pow`). `coeff (2m) = 0` for every `m`. Indeed, odd `a` and `b`
give `a² + b² ≡ 2 (mod 8)`, which is never `4m`.

## 3. The Hecke relation at an odd prime `ℓ`

**Proposition 3.1.** For every `m`, `G(ℓm) = G(ℓ) G(m) − [ℓ ∣ m] ℓ G(m/ℓ)`. Moreover `G(ℓ)` is real.

*Case `ℓ ≡ 3 (mod 4)`.* Then `ℓ` is prime in `ℤ[i]` (Mathlib). Let `γ ∈ P(ℓm)`.

1. `ℓ ∣ N γ = γ γ̄`, so `ℓ ∣ γ` or `ℓ ∣ γ̄`. In both cases `ℓ ∣ γ`, by conjugation.
2. Write `γ = −ℓδ`. Then `ℓ² N δ = ℓm`, so `ℓ ∣ m` and `N δ = m/ℓ`.
3. `−ℓ ≡ 1 (mod 4)` is primary, so `δ` is primary (Lemma 1.2.2).

Conversely, `δ ↦ −ℓδ` maps `P(m/ℓ)` injectively into `P(ℓm)`. Hence `G(ℓm) = −ℓ G(m/ℓ)` if `ℓ ∣ m`,
and `G(ℓm) = 0` otherwise. With `m = 1`, `G(ℓ) = 0`, and the relation follows.

*Case `ℓ ≡ 1 (mod 4)`.* Let `π` be primary with `N π = ℓ`. Such a `π` exists: by Fermat
(`Nat.Prime.sq_add_sq`), `ℓ = a² + b²` with `a` odd and `b` even, and one of `±(a + bi)` is primary.

`π` and `π̄` are irreducible, since their norm is prime, hence prime. They are not associated:
otherwise `π̄ = π` by Lemma 1.2.3–4, so `b = 0` and `ℓ = a²`, a contradiction.

Let `γ ∈ P(ℓm)`.

1. `π ∣ γ` or `π̄ ∣ γ`. Indeed, `π ∣ ℓ ∣ γ γ̄`, and if `π ∣ γ̄` then `π̄ ∣ γ`.
2. `π ∣ γ` and `π̄ ∣ γ` together hold iff `ℓ ∣ γ`. For the forward direction, write `γ = πδ`.
   Since `π̄ ∤ π`, `π̄ ∣ δ`, so `ℓ = π π̄ ∣ γ`.
3. `γ ↦ γ/π` is a bijection from `{γ ∈ P(ℓm) : π ∣ γ}` onto `P(m)` (Lemma 1.2.1–2), and the same holds
   for `π̄`.
4. If `ℓ ∣ m`, then `γ ↦ γ/ℓ` is a bijection from `{γ ∈ P(ℓm) : ℓ ∣ γ}` onto `P(m/ℓ)`, because
   `ℓ ≡ 1 (mod 4)` is primary. If `ℓ ∤ m`, that set is empty, because `ℓ² ∣ N γ = ℓm`.

By inclusion–exclusion,

    G(ℓm) = ∑_{π ∣ γ} γ + ∑_{π̄ ∣ γ} γ − ∑_{ℓ ∣ γ} γ = (π + π̄) G(m) − [ℓ ∣ m] ℓ G(m/ℓ).

With `m = 1`, `G(ℓ) = π + π̄ = 2 Re π`, which is real. This holds for every primary `π` of norm `ℓ`. ∎

Taking real parts, and using `Im G(ℓ) = 0`:

    coeff (ℓm) = coeff ℓ · coeff m − [ℓ ∣ m] ℓ · coeff (m/ℓ).          (H)

## 4. Multiplicativity and prime powers

* `coeff_prime_pow`. Take `m = ℓᵏ⁺¹` in (H) to get the recursion of `heckeSeq`; also `coeff 1 = 1`.
* `coeff_mul`, by strong induction on `m`, for `m` coprime to `n`.
  * If `m ≤ 1`, the claim is trivial: `m = 0` forces `n = 1`.
  * If `m` is even, both sides vanish (Corollary 2.2), because `mn` is even too.
  * Otherwise, let `ℓ` be the least prime factor of `m` and write `m = ℓm'`. Since `ℓ ∤ n`,
    `[ℓ ∣ m'n] = [ℓ ∣ m']` and `m'n/ℓ = (m'/ℓ) n`. Apply (H) to `ℓ · m'n`, then the induction
    hypothesis to `m'` and `m'/ℓ`, then (H) to `ℓ · m'`.

## 5. Gauss: `a_ℓ = coeff ℓ`

`a_ℓ := ℓ − #{y² = x³ − x} = −S`, where `S = ∑_x ρ(x³ − x)` and `ρ` is the quadratic character (proved:
`trace_eq_neg_sum`).

*Case `ℓ ≡ 3 (mod 4)`.* `ρ(−1) = −1`, so substituting `x ↦ −x` gives `S = −S`, hence `S = 0`. Also
`coeff ℓ = Re G(ℓ) = 0` by §3.

*Case `ℓ ≡ 1 (mod 4)`.*

1. **A quartic character.** Since `4 ∣ ℓ − 1` and `i` is a primitive 4th root of unity, there is a
   character `χ : 𝔽_ℓ → ℤ[i]` of order 4 (Mathlib: `MulChar.exists_mulChar_orderOf`).
2. **`χ² = ρ`.** Both vanish at `0`. If `a = b²`, then `χ²(a) = χ⁴(b) = 1 = ρ(a)`. Since `χ² ≠ 1`,
   there is a `c` with `χ²(c) = −1`, and this `c` is not a square. For a non-square `a`, `a/c` is a
   square, so `χ²(a) = χ²(c) = −1 = ρ(a)`.
3. **`S = J + J̄`, where `J = J(χ, ρ) = ∑_u χ(u) ρ(1 − u)`.** We have `ρ(x) = χ(x²)`. There are
   `1 + ρ(u)` solutions of `x² = u`. Also `ρ(−1) = 1`, `ρχ = χ³` and `χ³(u) = χ(u)⁻¹ = conj χ(u)`.
   Therefore

       S = ∑_x χ(x²) ρ(x² − 1) = ∑_u (1 + ρ(u)) χ(u) ρ(u − 1) = J(χ, ρ) + J(χ³, ρ) = J + J̄.

4. **`N J = ℓ`.** This is Mathlib's `jacobiSum_mul_jacobiSum_inv`, which applies because `χ`, `ρ` and
   `χρ = χ³` are nontrivial. Since it is stated over a field, we apply it after mapping to `ℂ`.
5. **`J ≡ −ℓ (mod 2 + 2i)`.** Expand `χ(u)ρ(1−u) = (χ(u) − 1)(ρ(1 − u) − 1) + χ(u) + ρ(1 − u) − 1`,
   using `∑ χ = ∑ ρ = 0`:

       J = ∑_u (χ(u) − 1)(ρ(1 − u) − 1) − ℓ.

   Every term is divisible by `(1 + i) · 2 = 2 + 2i`:
   * at `u = 0` and at `u = 1`, the term vanishes;
   * at any other `u`, `χ(u) − 1` is divisible by `1 + i`, because every unit is `≡ 1 (mod 1 + i)`;
   * there `ρ(1 − u) − 1 ∈ {0, −2}`.

   Mathlib's `exists_jacobiSum_eq_neg_one_add` only gives `J ≡ −1 (mod 2)`, one factor `1 + i` short.
6. **Conclusion.** `ℓ ≡ 1 (mod 4)` gives `−J ≡ 1 (mod 2 + 2i)`, so `−J` is primary of norm `ℓ`.
   By §3 with `π = −J`, `G(ℓ) = −J − J̄`. Hence `coeff ℓ = Re G(ℓ) = −2 Re J = −S = a_ℓ`. ∎

## 6. What Mathlib provides, and what is new here

* **From Mathlib:**
  * `GaussianInt`, a Euclidean domain;
  * `GaussianInt.prime_of_nat_prime_of_mod_four_eq_three` and `Nat.Prime.sq_add_sq`;
  * `MulChar.exists_mulChar_orderOf`, `jacobiSum_mul_jacobiSum_inv` and `quadraticChar_card_sqrts`.
* **New here:**
  * primary elements (§1);
  * `coeff` as a sum over primary elements (§2);
  * the Hecke relation (§3);
  * `χ² = ρ` (step 5.2);
  * the congruence `J ≡ −ℓ (mod 2 + 2i)` (step 5.5).
