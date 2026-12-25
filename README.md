# Tao Optimization Constant 13b (`C_13b > 1671/2000`) — Lean 4 (`v4.36.0`) Palomar Package (`v1.0.0`)

Unconditional formal proof in Lean 4 (`v4.36.0`, Mathlib `v4.36.0`) by Anders Houlberg that Lebesgue's convex universal covering constant $C_{13b}$ (`teorth/optimizationproblems` constant `13b`) satisfies

$$\mathrm{ENNReal.ofReal}\left(\frac{1671}{2000}\right) \;<\; \mathrm{volume}(K)$$

for every convex planar set $K \subseteq \mathbb{C}$ containing an isometric copy of every convex compact planar set of exact diameter $1$, and consequently

$$\mathrm{ENNReal.ofReal}\left(\frac{1671}{2000}\right) \;\le\; C_{13b} \;\land\; \mathrm{ENNReal.ofReal}\left(\frac{1671}{2000}\right) \;<\; C_{13b}$$

(proved via the uniform lower bound $\mathrm{volume}(K) \ge \frac{167101}{200000} = 0.835505 > \frac{1671}{2000} = 0.8355$).

All seven core definitions in namespace `C13b` (`Plane`, `HasUnitDiameter`, `Covers`, `IsUniversalCover`, `IsConvexUniversalCover`, `coverAreas`, `lebesgueUniversalCoverConst`) are preserved **verbatim** from `PALOMAR-2026-12-19-000173 v1` (`math-optimization-problems/c13b-lebesgue-universal-cover-constant`, commit `a2aa324bf986`, Copyright (c) 2026 G. Du, adapting planar geometry definitions from `ethan-keller/moser-worm-improved-bounds`, commit `9a3394130fe4f7b1df6ffdeffda16601795d9ce4`, Copyright (c) 2026 Ethan Keller), giving a complementary lower bound on definitionally identical core definitions to the registered Palomar upper-bound formalization (`0.84408135`; importing both developments into one Lean environment would require namespace disambiguation for internal helpers such as `C13b.unitVec`). See `NOTICE` and `THIRD_PARTY_NOTICES.md` for the full attribution chain.

## Context & Relationship to Prior Work

In `teorth/optimizationproblems` (`constants/13b.md`), the established **unstarred** peer-reviewed lower bound is Brass–Sharifi (`[BS2005]`, $0.832$), which this formalization improves by $+0.0035$. Stronger **starred** (unrefereed) contemporary lower bounds already appear in `constants/13b.md`:

| Work | Lower bound | Catalog status | Notes |
|---|---:|---|---|
| Brass–Sharifi (`[BS2005]`) | `0.832` | Unstarred (peer-reviewed) | Unit circle, equilateral triangle, regular pentagon |
| Mishra (`[M2026]`) | `0.8344*` | Starred (preprint) | `arXiv:2608.30538` |
| **This package (`v1.0.0`)** | **`0.8355` (`> 1671/2000`, cert. `0.835505`)** | Palomar submission (`v1.0.0`) | Palomar-formatted Lean 4.36.0 proof on verbatim `PALOMAR-2026-12-19-000173 v1` definitions (`22,962` leaves) |
| Kirschenman (`[Kir2026]`) | `0.83645*` | Starred (unrefereed) | Same 4-body family ($D, B_3, B_5, B_7$) and 8D LP-weighted shoelace + Taylor-2 architecture (`444,667` leaves, Arb/MPFR) |
| Tomar (`[Tom2026]`) | `0.8366*` | Starred (unrefereed) | 5 bodies ($D, B_3, B_5, B_7, B_9$), 11D box; repo reports kernel-checked Lean 4 proofs of `0.836` on 4 bodies (`LebesgueCover.K8`) and `0.8366` on 5 bodies (`LebesgueCover.K11`) |
| Pinho (`[Pinho2026]`) | `0.83670*` | Starred (unrefereed) | 5 bodies (`2,432,400` leaves, Arb/MPFR + referee checker) |
| Blanco Gómez (`[BlancoGomez2026]`) | `0.8372*` | Starred (unrefereed) | 5 bodies (`16,136,184` leaves, Arb/MPFR + referee checker) |

This repository does **not** claim numerical priority over the starred 2026 bounds (`0.83645*`–`0.8372*`) or priority as the first Lean proof of a $C_{13b}$ lower bound (noting `[Tom2026]`). Its contribution is an independent, self-contained, Palomar-formatted Lean 4.36.0 / Mathlib v4.36.0 implementation of the four-body 8D star-polygon Taylor-2 certificate architecture directly on the verbatim `PALOMAR-2026-12-19-000173 v1` definitions, compact enough (`22,962` leaves) to typecheck with zero typechecker errors across `leanchecker --fresh`, `nanoda_bin` (zero typechecker errors; emits a non-fatal pretty-printer diagnostic `"Unable to print axioms"`, while exact axiom usage is verified independently by `#print axioms`, `scripts/check_axioms.py`, `con-ron --verified`, and `comparator`), `con-ron --verified`, and `comparator`.

## Target Theorems (`Challenge.lean` / `Solution.lean` / `comparator.json`)

| Theorem | Statement | Axioms |
|---|---|---|
| `C13b.c13b_weak_universal_cover_lb` | `∀ (K : Set Plane), IsWeakConvexUniversalCover K → ENNReal.ofReal (1671 / 2000 : ℝ) < volume K` | `propext`, `Classical.choice`, `Quot.sound` |
| `C13b.c13b_lebesgue_universal_cover_lb` | `ENNReal.ofReal (1671 / 2000 : ℝ) ≤ lebesgueUniversalCoverConst ∧ ENNReal.ofReal (1671 / 2000 : ℝ) < lebesgueUniversalCoverConst` | `propext`, `Classical.choice`, `Quot.sound` |

- **Zero `sorry`** outside the 2 intended challenge stubs in `Challenge.lean`.
- **Zero `native_decide`**, `Lean.ofReduceBool`, `axiom`, `unsafe`, `implemented_by`, `extern`, or `partial`.
- **100% `module` headers** across all Lean files (`Challenge.lean` imports only Mathlib; `Solution.lean` does not import `Challenge.lean`).
- **Toolchain:** `leanprover/lean4:v4.36.0`, Mathlib pinned at `v4.36.0`.
- **License:** `Apache-2.0` (see `LICENSE`, `NOTICE`, and `THIRD_PARTY_NOTICES.md`).

## Proof Architecture

1. **Definitions & Four Exact Unit-Diameter Bodies** (`C13b/Defs.lean`, `C13b/Bodies.lean`):
   Verbatim definitions from `PALOMAR-2026-12-19-000173 v1` plus `HasExactUnitDiameter` / `IsWeakConvexUniversalCover` (proved equivalent to `IsConvexUniversalCover` and to the exact `constants/13b.md` formulation in `scripts/Fidelity.lean`), together with exact proofs that the diameter-1 closed disk $D$ and the Reuleaux $3$-, $5$-, and $7$-gons $B_3, B_5, B_7$ are convex, compact, and have exact diameter $1$.
2. **Star-Shaped Shoelace Lebesgue Measure Lower Bound** (`C13b/StarMeasure.lean`):
   Proves that if $K \subseteq \mathbb{C}$ is convex with $0 \in K$ and a cyclic sequence of vertices $v_0, \dots, v_{m-1} \in K$ satisfies $\mathrm{cross2}(v_k, v_{k+1}) > 0$ and total oriented step angle $\sum_k \mathrm{stepAngle}(v_k, v_{k+1}) = 2\pi$, then $\mathrm{ENNReal.ofReal}(\frac{1}{2} \sum_k \mathrm{cross2}(v_k, v_{k+1})) \le \mathrm{volume}(K)$, proved via pairwise disjoint open sectors and exact triangular Lebesgue measure.
3. **Inscribed Polygon Tables & Dihedral Symmetry Reduction** (`C13b/VertTableData.lean`, `C13b/VertTable.lean`, `C13b/Reduction.lean`):
   Exact dyadic-grid ($S = 2^{20}$) inscribed polygonal approximations of $D$ (`512` vertices), $B_3$ (`192` vertices), $B_5$ (`320` vertices), and $B_7$ (`448` vertices) with certified interior membership, exact prefix-sum cross-product identities, and dihedral symmetry reduction placing $D$ at the origin, $B_3$ unrotated with $t_3$ in the $60^\circ$ wedge $0 \le y_3 \le \sqrt{3}\,x_3$, $\varphi_5 \in [0, 2\pi/5)$, and $\varphi_7 \in [0, 2\pi/7)$.
4. **Analytic & 2D Far-Translation Cutoffs** (`C13b/Far2DData.lean`, `C13b/FarCutoff.lean`):
   Analytic large-displacement bound ($\|t\| \ge 1/4$) plus an exact 2D branch-and-bound certificate (`84` leaves) proving $\mathrm{volume}(K) \ge 167101/200000$ whenever $\|t_3\| \ge 17/256$, $\|t_5\| \ge 17/256$, or $\|t_7\| \ge 1/16$.
5. **Pure-Enum GMP-`Nat` 8D Taylor-2 Certificate Engine & Soundness** (`C13b/CertChecker.lean`, `C13b/CertTaylor.lean`, `C13b/CertSound.lean`):
   Weierstrass half-angle parameterization $u_5 = \tan(\varphi_5/2) \in [0, 93/128]$, $u_7 = \tan(\varphi_7/2) \in [0, 482/1000]$ with exact rational sine/cosine approximation ($\le 1/W$, $W = 2^{26}$), exact second-order Taylor lower bounds (`taylor2_lb`) over single and convex-combination polygon witnesses, and strict non-underflow invariants (`TayCaps`) verified end-to-end by `checkTree_sound`.
6. **8D Binary-Split Certificate & Main Assembly** (`C13b/Cert/Chunk00.lean`–`Chunk31.lean`, `C13b/Cert/Master.lean`, `C13b/Main.lean`, `Solution.lean`):
   `22,962` exact leaves (`22,919` Taylor + `43` wedge) partitioned into `1,697` subtrees across `32` chunk modules, assembled in `Master.lean`, proving `volume K ≥ 167101 / 200000 > 1671 / 2000` across the entire compact 8D root box and deducing the strict infimum bound via `le_sInf`.

## Build and Verification Commands

All verification scripts live inside `scripts/` and are covered by `SHA256SUMS.txt`.

```bash
# 1. Strict zero-warning build of library and Solution (Challenge has 2 intended stubs)
lake --wfail build
lake build Challenge

# 2. Definitional/semantic fidelity check & negative controls
lake env lean scripts/Fidelity.lean
bash scripts/negative_controls.sh .

# 3. Lean kernel fresh replay
lake env leanchecker --fresh -v Solution

# 4. Full local Palomar-stack verification (axioms, fidelity, negative controls,
#    leanchecker --fresh, leanexport, nanoda_bin, con-ron --verified, local comparator diagnostic)
#    Note: local comparator runs with --inadvisably-no-sandbox on macOS (diagnostic only);
#    official Linux bwrap-sandboxed comparator verification runs in Palomar CI.
bash scripts/verify_all.sh "$(mktemp -d /tmp/c13b_verify.XXXXXX)"
```

## AI-Assisted Research & Verification Disclosure

This work was conducted by **Anders Houlberg** (Research Lead, Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow, covering literature analysis, search-heuristic engineering, formalization, code synthesis, and independent multi-model adversarial review. Every mathematical claim and certificate in this repository is independently machine-checked by formal proof kernels and/or deterministic external verifiers, and the human author takes full responsibility for the release.
