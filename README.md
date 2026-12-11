# Weak Birch–Swinnerton-Dyer for y² = x³ − p²x, p ≡ 3 (mod 8), in Lean 4

[![CI](https://github.com/tristan-mrtn/weak-bsd-32a-palomar/actions/workflows/verification.yml/badge.svg?branch=main&event=push)](https://github.com/tristan-mrtn/weak-bsd-32a-palomar/actions/workflows/verification.yml?query=branch%3Amain)

This is a complete Lean 4 + Mathlib formalization showing that, for infinitely many primes
`p ≡ 3 (mod 8)`, the curve `E_p : y² = x³ − p²x` (the quadratic twist of LMFDB 32.a3, the
congruent-number curve of `p`) satisfies `L(E_p, 1) ≠ 0` and has a finite group of rational points
`E_p(ℚ)`. This is the weak Birch–Swinnerton-Dyer statement (analytic rank 0 and algebraic rank 0)
for an infinite family of pairwise non-isomorphic curves.

This repository packages [github.com/tristan-mrtn/weak-bsd-32a](https://github.com/tristan-mrtn/weak-bsd-32a)
(commit `d3a7e96`) for the Palomar registry, with module headers and the Challenge, Solution and
comparator files added. The mathematical content is that of the original repository.

## Verification

* The proof files (`WeakBSD32a/` and `Solution.lean`) contain no `sorry`. `Challenge.lean` declares
  `WeakBSD32a.weak_bsd_32a` with `sorry`, as the challenge statement.
* The main theorem, `WeakBSD32a.InfiniteFamily.infinite_setOf_weakBSDRankZero`, depends only on
  `propext`, `Classical.choice` and `Quot.sound`.
* CI enforces this with `scripts/check_axioms.sh`, which also checks that the frozen statement in
  `Verify.lean` is unchanged. A second script, `scripts/replay_kernel.sh`, replays every declaration
  in the Lean kernel with `leanchecker`.
* Numerical checks run in CI: `scripts/check_kernels.py`, `scripts/check_twist_central_value.py`,
  `scripts/check_A_2adic.py` and `scripts/check_A_2adic_proof.py`.
* `lake build` reports no warning.

## Statement

The statement `WeakBSD32a.weak_bsd_32a` (in [`Challenge.lean`](Challenge.lean)) is the frozen main
statement of [`Verify.lean`](Verify.lean). It is proved in [`Solution.lean`](Solution.lean):

```lean
theorem WeakBSD32a.weak_bsd_32a :
    {p : ℕ | p.Prime ∧ p % 8 = 3 ∧
      ((∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re →
          L s = (⟨0, 0, 0, -(p : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LSeries s) ∧
        (∀ L : ℂ → ℂ, (Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re →
          L s = (⟨0, 0, 0, -(p : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LSeries s) → L 1 ≠ 0) ∧
        Finite (⟨0, 0, 0, -(p : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).toAffine.Point)}.Infinite
```

* The set is the set of primes `p ≡ 3 (mod 8)` for which three things hold. The first conjunct says that there
  is an entire function `L` equal to Mathlib's `WeierstrassCurve.LSeries` on `Re s > 3/2`. The second
  says that every such `L` satisfies `L(1) ≠ 0`. Two entire functions that agree on `Re s > 3/2` are
  equal, so the choice of `L` does not matter and `L(E_p, 1)` is well defined.
* The curve is `⟨0, 0, 0, −p², 0⟩`, that is, `y² = x³ − p²x`.
* The last conjunct says that the type of rational points, `toAffine.Point`, is finite.
* The statement is written out with every definition of the project unfolded. Changing `curve`,
  `IsContinuation`, `WeakBSDRankZero` or the theorem therefore breaks the check in
  `scripts/check_axioms.sh`.

## The proof

1. **`E_p(ℚ)` is finite** (2-descent by a 2-isogeny). Every rational point of `E_p` has `y = 0`, so
   `E_p(ℚ) = {O, (0,0), (±p, 0)}`. This is the classical fact that `p` is not a congruent number
   (Genocchi, Nagell), proved by an infinite descent on the denominator of the `x`-coordinate. Lean:
   [`Descent.lean`](WeakBSD32a/Descent.lean); paper proof: [`docs/descent.md`](docs/descent.md).
2. **Infinitely many primes `p ≡ 3 (mod 8)`.** This follows from Dirichlet's theorem, which is in
   Mathlib. Lean: [`InfiniteFamily.lean`](WeakBSD32a/InfiniteFamily.lean).
3. **`L(E_p, s)` is a twisted Hecke series.** Its coefficients are `(p/n) aₙ`, where `aₙ` is
   multiplicative and satisfies the Hecke relations, and `a_ℓ` is given by Gauss's count of the
   points of `y² = x³ − x` over `𝔽_ℓ`. Mathlib's
   `LFunction` (an Euler product) has the same local factors. Lean: [`Hecke.lean`](WeakBSD32a/Hecke.lean),
   [`Gauss.lean`](WeakBSD32a/Gauss.lean), [`LSeriesBridge.lean`](WeakBSD32a/LSeriesBridge.lean);
   paper proofs: [`docs/hecke-gauss.md`](docs/hecke-gauss.md), [`docs/lseries-bridge.md`](docs/lseries-bridge.md).
4. **Analytic continuation.** Writing `L(E_p, s)` through a twisted theta function and taking its
   Mellin transform gives an entire continuation with the functional equation that the later steps
   use. Lean: [`TwistContinuation.lean`](WeakBSD32a/TwistContinuation.lean); paper proof:
   [`docs/continuation.md`](docs/continuation.md).
5. **Weierstrass `℘` of the square lattice.** The lattice of `E` has `g₂ = 4`, and its `℘` function is
   used to express the central value. Lean: [`SquareLattice.lean`](WeakBSD32a/SquareLattice.lean);
   paper proof: [`docs/twist-central-value.md`](docs/twist-central-value.md) §1.
6. **Identity (K) for the central value.** Let `A` be the sum over square classes `β` of
   `1/(℘(βϖ/p) − i)`, where `ϖ` is the lemniscate constant. Then
   `A = i(p(p+1)/4 + ε_p √p S_p)`, where `S_p = √p · L(E_p, 1)/ϖ` and `ε_p = (−1)^{(p+1)/4}`.
   The proof uses the cotangent-series route of [`docs/twist-central-value.md`](docs/twist-central-value.md)
   §3bis, which avoids the Weierstrass `ζ` function. Lean: [`CotSeries.lean`](WeakBSD32a/CotSeries.lean),
   [`DivisionValueSum.lean`](WeakBSD32a/DivisionValueSum.lean),
   [`TwistValue.lean`](WeakBSD32a/TwistValue.lean),
   [`TwistCentralValue.lean`](WeakBSD32a/TwistCentralValue.lean).
7. **2-adic estimate.** An odd multiple of `A²/2` is an algebraic integer. The paper proof is in
   [`docs/twist-central-value.md`](docs/twist-central-value.md) §5bis–5quater. The Lean files are
   [`TwoIntegral.lean`](WeakBSD32a/TwoIntegral.lean), [`DivisionValues.lean`](WeakBSD32a/DivisionValues.lean),
   [`DivisionPolyChange.lean`](WeakBSD32a/DivisionPolyChange.lean),
   [`DivisionRoot.lean`](WeakBSD32a/DivisionRoot.lean),
   [`EllipticLiouville.lean`](WeakBSD32a/EllipticLiouville.lean) and
   [`WeierstrassQ.lean`](WeakBSD32a/WeierstrassQ.lean). The multiplication formula for the normalised
   division polynomials is proved in terms of `normEDS` in `DivisionRoot.lean`.
8. **Assembly.** Suppose `S_p = 0`. Then `A = i·m` with `m = p(p+1)/4`, which is odd because
   `p ≡ 3 (mod 8)`. This contradicts step 7, so `L(E_p, 1) ≠ 0`. This is `centralValue_ne_zero` in
   [`TwistCentralValue.lean`](WeakBSD32a/TwistCentralValue.lean). Finally,
   [`InfiniteFamily.lean`](WeakBSD32a/InfiniteFamily.lean) combines steps 1, 2 and 8 into the main theorem.

## Relation to other work

The results used here are classical, and this project does not claim novelty for them.

* Genocchi (1855) and Nagell (1929) give the finiteness of `E_p(ℚ)` for these primes (step 1).
* Razar (1974) treats the non-vanishing of `L(E, 1)` for these curves. The integrality and parity
  statements in [`docs/twist-central-value.md`](docs/twist-central-value.md) refer to his paper.
* Birch and Swinnerton-Dyer (1965) introduced the Eisenstein–Kronecker method for `L(E, 1)` that
  Razar's analysis builds on (cited in the paper proof as [BSD §3]).
* Birch and Stephens treat the case `p ≡ 7 (mod 8)`, where the root number is `−1`.
* The route formalized for identity (K) avoids the Weierstrass `ζ` function and Kronecker's limit
  formula, which are not in Mathlib.
* Coates and Wiles (1977) proved that `L(E, 1) ≠ 0` implies `E(ℚ)` is finite for every CM elliptic
  curve over `ℚ`. This project does not use that result: finiteness is proved here directly by descent.

## Layout

| Path | Content |
|---|---|
| [`Verify.lean`](Verify.lean) | Finished theorems and the frozen main statement. CI fails if one of them uses `sorry` or an axiom other than `propext`, `Classical.choice` or `Quot.sound`. |
| [`Challenge.lean`](Challenge.lean) | The statement `WeakBSD32a.weak_bsd_32a`, declared with `sorry`. |
| [`Solution.lean`](Solution.lean) | The proof of `WeakBSD32a.weak_bsd_32a`, from `InfiniteFamily.weakBSDRankZero` and Dirichlet's theorem. |
| [`comparator.json`](comparator.json) | Comparator configuration. |
| [`formalization.yaml`](formalization.yaml) | Metadata: sources, related formalizations, status, automation and review. |
| [`LICENSE`](LICENSE) | Apache-2.0. |
| [`WeakBSD32a/`](WeakBSD32a/) | The Lean sources. The proof section above lists the main files. |
| [`docs/`](docs/) | The paper proofs, one note per Lean file (for example [`docs/descent.md`](docs/descent.md) and [`docs/twist-central-value.md`](docs/twist-central-value.md)). |
| [`scripts/`](scripts/) | Numerical checks of the formulas, and the CI helper scripts `check_axioms.sh` and `replay_kernel.sh`. |
| [`journal.md`](journal.md) | Journal of the work, stage by stage. |
| [`docs/roadmap.md`](docs/roadmap.md) | The plan and the status of each piece. |
| [`.github/workflows/verification.yml`](.github/workflows/verification.yml) | CI: build, axioms, statement, kernel replay, numerical checks. |

## How to verify

Lean `v4.36.0`, with Mathlib pinned in `lake-manifest.json`. From the repository root:

```sh
lake exe cache get
lake build
bash scripts/check_axioms.sh
bash scripts/replay_kernel.sh
pip install mpmath sympy && python3 scripts/check_kernels.py
```

The [CI](.github/workflows/verification.yml) runs these steps and Palomar's mechanical preflight
(`PalomarRegistry/PalomarSubmission`, pinned commit), which runs Comparator on
[`comparator.json`](comparator.json) and replays the proof in Lean's kernel and in an independent kernel.

## How it was made

### Organisation

The whole repository (paper proofs, numerical checks, Lean) was written by Claude agents in one day,
2026-12-10 (first commit 08:50 UTC, last 23:16 UTC, 61 commits, ~8 700 lines of Lean in `WeakBSD32a/`),
under the direction of the repository owner, who set the rules above and approved each stage.

* An **orchestrator** (top-tier model, medium effort) plans, writes the prompts, reviews every result,
  runs `lake build` and `check_axioms.sh` itself, and commits. It writes no long proof.
* **Sub-agents**, one Lean agent at a time, each with a self-contained prompt (file, exact statement,
  useful lemmas, build command, strict rules) and a report of at most 10 lines:

| Tier | Effort | Used for |
|---|---|---|
| small model | low | numerical scripts, documentation, cleanup |
| mid model | medium | statements, proof of a well-cut lemma |
| top-tier model | high | paper proofs, plans, lemmas still blocked after a mid-tier attempt |
| last-resort model | high | only with the owner's explicit agreement (never needed) |

* Every identity is checked numerically (mpmath, `℘` via theta functions) **before** any Lean proof.
* One draft PR per stage, stacked: #11 → #12 (2-adic estimate) → #13 (identity (K)).

### Cost of the last stage: identity (K), the final gap

Measured for the stage that closed the last `sorry` (`A_eq`, PR #13; `docs/twist-central-value.md`
§3bis, roadmap K1–K15). Token counts are the sub-agents' own totals; the orchestrator's tokens were not
measured. The 2-adic estimate (PR #11, #12) is measured below; earlier stages (descent, continuation,
Hecke) ran in previous sessions whose token use was not recorded.

| Task | Tier | Tokens | Agent time |
|---|---|---:|---:|
| numerical check of R 2.16, R 2.18 | small | 69 k | 0.5 min |
| plan §3bis (cotangent-series route), `check_A_eq_plan.py` | top-tier | 316 k | 27 min |
| statements K1–K15 with `sorry` | mid | 120 k | 4 min |
| K1 cotangent series `cotZ` | mid | 116 k | 4 min |
| K2 quasi-period, K3 Fourier expansion of `R` | mid | 114 k | 4 min |
| K4 simple poles, K9 distribution relation | mid | 109 k | 6 min |
| K5 sign of `℘'(z₁)`, K8 `A` purely imaginary | mid | 117 k | 5 min |
| K6 `1/(℘ − i)` through `cotZ` (Liouville), K7 constants | mid | 201 k | 12 min |
| K10 `L(1)` as a Mellin integral, K11 Bessel `K_{1/2}` | mid | 116 k | 6 min |
| K12 mixed integral of the theta kernels | mid | 139 k | 15 min |
| K13 `L(1)` through `R` | mid | 99 k | 3 min |
| K14 character bookkeeping | mid | 133 k | 6 min |
| K15 assembly: identity (K) | mid | 134 k | 5 min |
| cleanup (Verify.lean, docstrings, README) | small | 105 k | 2 min |
| **total (sub-agents)** | | **≈ 1.89 M** | **≈ 1 h 38** |

By tier: small ≈ 174 k, mid ≈ 1.40 M, top-tier ≈ 316 k, last-resort 0. All fifteen lemmas were proved
at the first mid-tier attempt: no escalation was needed. Wall clock for the stage: about 4 h
(19:15–23:16 UTC), including a ~1 h 50 pause on a usage limit; about 3 000 lines of Lean added.
The route chosen avoids Weierstrass `ζ`, Legendre's relation and Kronecker's limit formula (none of
which is in Mathlib): `1/(℘ − i)` is written with a cotangent series, and `L(1)` is read off the
functional equation of the theta kernels already used for the continuation.

### Cost of the previous stage: the 2-adic estimate of `A`

Measured for the stage that replaced rationality and integrality by the 2-adic estimate and proved it
(PRs #11 and #12; `docs/twist-central-value.md` §5bis–5quater, roadmap T1–T8, T4a–T4i). Same conventions:
the sub-agents' own totals, the orchestrator's tokens not measured.

| Task | Tier | Tokens | Agent time |
|---|---|---:|---:|
| numerical check of `v(A) = 1/2`, `p ≤ 200` (`check_A_2adic.py`) | small | 74 k | 1 min |
| paper proof §5ter, `check_A_2adic_proof.py` | top-tier | 163 k | 12 min |
| statements per §5bis (`exists_odd_mul_isIntegral_A_sq_div_two`, `centralValue_ne_zero`) | mid | 86 k | 2 min |
| T1, T3 `TwoIntegral` | mid | 81 k | 2 min |
| T2 inverse of `1 + (1+i)α` | mid | 88 k | 2 min |
| T7a, T7b rotation by `i` and its orbits | mid | 91 k | 2 min |
| T6, T7c, T8 assembly | mid | 94 k | 3 min |
| T5 Lemma T (division polynomials under `x = μX + r`) | mid | 159 k | 10 min |
| plan §5quater for T4 (identity (Q), multiplication formula) | top-tier | 280 k | 17 min |
| T4f–T4i (L7–L10): corollaries of (Q), `normEDS`, multiplication formula | mid | 195 k | 11 min |
| T4a, T4b (L1–L3): elliptic Liouville, `℘''` | mid | 104 k | 2 min |
| T4c (L4): pole removal at `0` | mid | 95 k | 3 min |
| T4d (L5): (Q) up to a constant | mid | 139 k | 6 min |
| T4e (L6): (Q) | mid | 87 k | 2 min |
| **total (sub-agents)** | | **≈ 1.74 M** | **≈ 1 h 15** |

By tier: small ≈ 74 k, mid ≈ 1.22 M, top-tier ≈ 444 k, last-resort 0. All lemmas were proved at the
first mid-tier attempt: no escalation was needed. Wall clock for the stage: about 1 h 50
(17:35–19:22 UTC), including setting up the cloud environment (Lean toolchain and Mathlib cache);
about 2 100 lines of Lean added. Two simplifications were found on the way: the parity of
`N = (p²−1)/8` is not needed (`A²/2 = (−4+3i)(Σ_D u_β)²`), and "x_β is a root of the `p`-division
polynomial" needs only one identity between values of `℘`, proved by Liouville, with no addition
formula, uniformisation or reduction of the curve.

## Use of AI

* The project was carried out with Claude models (Anthropic) under the direction of Tristan Martin,
  who set the rules (no new axioms, no weakened statement, frozen main statement, numerical check
  before each Lean proof) and approved each stage.
* The paper proofs, numerical checks, Lean formalization and documentation were written by Claude
  agents, organised as an orchestrator and sub-agents (see "How it was made").
* Nothing was accepted on a model's word alone: identities were checked numerically before Lean proofs
  were written, and the Lean proofs are checked by the Lean kernel. The paper proofs are not formally checked.
* No human expert has yet reviewed the mathematical argument.

## References

* M. J. Razar, *The non-vanishing of L(1) for certain elliptic curves with no first descents*,
  Amer. J. Math. 96 (1974), 104–126.
* A. Genocchi, *Note analitiche sopra tre scritti*, Annali di Scienze Matematiche e Fisiche 6 (1855),
  273–317 (pp. 314–315).
* T. Nagell, *L'analyse indéterminée de degré supérieur*, Mémorial des sciences mathématiques 39,
  Gauthier-Villars (1929), pp. 16–17. http://www.numdam.org/item/MSM_1929__39__1_0/
* B. J. Birch and H. P. F. Swinnerton-Dyer, *Notes on elliptic curves II*, J. reine angew. Math. 218
  (1965), 79–108.
* J. Coates and A. Wiles, On the conjecture of Birch and Swinnerton-Dyer, Invent. Math. 39 (1977),
  223–251.
* J. Evink, J. Top, J. Top, *A remark on prime (non)congruent numbers*, arXiv:2105.01450.
* Mathlib: https://github.com/leanprover-community/mathlib4
* LMFDB, elliptic curve 32.a3: https://www.lmfdb.org/EllipticCurve/Q/32/a/3
