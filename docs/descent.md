# `E_p(ℚ)` is finite for `p ≡ 3 (mod 8)`: a descent by `2`-isogeny

`E : y² = x³ − p²x` and `E' : Y² = X³ + 4p²X`, with `p` a prime, `p ≡ 3 (mod 8)`.
Claim: every rational point of `E` has `y = 0`, so `E(ℚ) = {O, (0,0), (±p, 0)}`.

A 2-Selmer computation alone is not enough: `E(ℚ) = 2E(ℚ) + E[2]` does not imply that `E(ℚ)` is
finite without Mordell–Weil. We run instead a Fermat-style infinite descent with a natural number
that strictly decreases: the denominator `den x` of the `x`-coordinate. No group law and no
heights are needed, only explicit rational maps. Lean: `WeakBSD32a/Descent.lean`.

## Notation

* `S = {x ∈ ℚ : x³ − p²x is a nonzero square}`, the `x`-coordinates of points of `E` with `y ≠ 0`
  (then `x ≠ 0, ±p`).
* `S' = {X ∈ ℚ : X³ + 4p²X is a nonzero square}`. For `X ∈ S'`, `X(X² + 4p²) > 0` gives `X > 0`.
* `φ(x) = (x² − p²)/x` (the 2-isogeny `E → E'` on `x`-coordinates; `φ(x) = y²/x²`).
* `ψ(X) = (X² + 4p²)/(4X)` (the dual isogeny `E' → E`; `ψ(X) = Y²/(4X²)`).

## 1. Translations by the 2-torsion (algebra)

For `x ∈ S` with `y² = x³ − p²x`:

| map | formula | new `y` | `φ` of it |
|---|---|---|---|
| `+ (0,0)` | `τ₀ x = −p²/x` | `p²y/x²` | `φ x` |
| `+ (p,0)` | `τ₊ x = p(x+p)/(x−p)` | `−2p²y/(x−p)²` | `4p²/φ x` |
| `+ (−p,0)` | `τ₋ x = −p(x−p)/(x+p)` | `2p²y/(x+p)²` | `4p²/φ x` |

All three land in `S`. Since `x² − p² = y²/x`, we get `τ₊ x = p·x·(y/(x(x−p)))²` and
`τ₋ x = −p·x·(y/(x(x+p)))²`, and also `τ₀ x = −x·(p/x)²`. So the translates multiply the
square class of `x` by `−1`, `p` and `−p`.

## 2. Square classes on `E` (arithmetic)

**Lemma 2.** If `x ∈ S` then `x ∈ c·ℚ²` for some `c ∈ {1, −1, p, −p}`.

Proof. For a prime `q ≠ p`, `v_q(x)` is even. If `v = v_q(x) > 0`, then `v_q(x² − p²) = 0`, so
`v_q(y²) = v` and `v` is even. If `v < 0`, then `v_q(x² − p²) = 2v`, so `v_q(y²) = 3v` and `v` is
even. Hence the squarefree part of `x` divides `p` (up to sign).

**Corollary.** If `S ≠ ∅`, then `S` contains a square. More precisely, for `x ∈ S`, one of
`x, τ₀x, τ₊x, τ₋x` is a square, and its `φ` is `φ x` or `4p²/φ x`.

## 3. Square classes on `E'`: the local conditions (arithmetic, uses `p ≡ 3 mod 8`)

**Lemma 3.** If `X ∈ S'` then `X` is a square.

Proof. As in Lemma 2 (with `4p²` in place of `p²`, and `X > 0`), `X ∈ c·ℚ²` with
`c ∈ {1, 2, p, 2p}`. Write `X = c k²/m²` with `gcd(k, m) = 1`. Then `c(c²k⁴ + 4p²m⁴)` is a square
`W²`.

* `c = 2`. `8(k⁴ + p²m⁴) = W²`, so `k⁴ + p²m⁴ = 2W₂²`. If `k` or `m` is even, the left side is odd.
  If both are odd, then `k⁴ ≡ m⁴ ≡ 1` and `p² ≡ 9 (mod 16)` (this is where `p ≡ 3 mod 8` is used),
  so `2W₂² ≡ 10 (mod 16)`, i.e. `W₂² ≡ 5 (mod 8)`: impossible.
* `c = p`. `p³(k⁴ + 4m⁴)` is a square, so `p | k⁴ + 4m⁴`. Since `p ∤ m`, `−1 ≡ (k²/2m²)² (mod p)`,
  but `−1` is not a square mod `p ≡ 3 (mod 4)`.
* `c = 2p`. `8p³(k⁴ + m⁴)` is a square, so `p | k⁴ + m⁴` and `−1 ≡ (k/m)⁴ (mod p)`: same
  contradiction.

## 4. Lifting along the isogenies (algebra)

**Lemma 4a (through `ψ`).** If `x = u² ∈ S` (`y² = x³ − p²x`), let `v = y/u`, so `v² = u⁴ − p²`.
Then `X = 2(u² + v)` satisfies `X ∈ S'` (with `Y = 2uX`) and `ψ(X) = x`. Indeed
`X² + 4p² = 4u²X`, and `X ≠ 0` because `v = −u²` would give `p = 0`.

**Lemma 4b.** If `X ∈ S'` then `4p²/X ∈ S'` and `ψ(4p²/X) = ψ(X)`.

**Lemma 4c (through `φ`).** If `X = t² ∈ S'` (`Y² = X³ + 4p²X`), then `x = (t² + Y/t)/2` satisfies
`x ∈ S` (with `y = t·x`) and `φ(x) = X`. Indeed `x² − Xx = p²`, and `x = 0` would force
`Y² = t⁶`, i.e. `4p²t² = 0`.

## 5. Denominators (arithmetic)

**Lemma 5a.** If `x ≠ 0` then `den x ≤ den φ(x)`.
Write `φ(x) = R/S` and `x = a/D` in lowest terms. Then `x² − (R/S)x − p² = 0` gives
`S a² = D(Ra + p²SD)`, so `D | S a²`, hence `D | S`.

**Lemma 5b.** If `X ∈ S'` is a square then `den X < den ψ(X)`.
Write `X = R/S` and `ψ(X) = a/D` in lowest terms. Clearing denominators in `4Xψ(X) = X² + 4p²`
gives `4RaS = D(R² + 4p²S²)`. So `S | DR²`, hence `S | D`. If `S = D`, then `4Ra = R² + 4p²S²`,
and parity is enough (only `p` odd is used):
* if `R` is odd, then `R² = 4(Ra − p²S²)` is even, which is impossible;
* if `R` is even, then `S` is odd (`gcd(R, S) = 1`). `R = t²` is a square, so `t` is even and
  `R = 4t'²`. Then `p²S² = 4(t'²a − t'⁴)` is even, but `p` and `S` are odd.

## 6. The descent

Suppose `S ≠ ∅`. By the corollary of Lemma 2, `S` contains squares. Take a square `x ∈ S` with
`den x` minimal.

1. By Lemma 4a, `x = ψ(X)` with `X ∈ S'`. By Lemma 3, `X` is a square; by Lemma 4b so is
   `X' = 4p²/X ∈ S'`, and `ψ(X') = x`. By Lemma 5b, `den X < den x` and `den X' < den x`.
2. By Lemma 4c, `X = φ(x₁)` with `x₁ ∈ S`.
3. By the corollary of Lemma 2, some `x₂ ∈ {x₁, τ₀x₁, τ₊x₁, τ₋x₁}` is a square in `S`, with
   `φ(x₂) ∈ {X, X'}`.
4. By Lemma 5a, `den x₂ ≤ den φ(x₂) < den x`, which contradicts minimality.

Hence `S = ∅`: every rational point has `y = 0`, so `x ∈ {0, p, −p}`. `E(ℚ)` has 4 elements.

## What is used where

* `p ≡ 3 (mod 8)`: only in Lemma 3, case `c = 2`.
* `p ≡ 3 (mod 4)` (`−1` is not a square mod `p`): Lemma 3, cases `c = p` and `c = 2p`.
* `p` an odd prime: Lemmas 2, 3 and 5b.
* Mathlib: `padicValRat`, `Rat.num`/`Rat.den`, `ZMod.exists_sq_eq_neg_one_iff`, and
  `Nat.find` for the minimal counterexample.
