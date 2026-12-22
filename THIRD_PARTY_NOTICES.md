# Third-Party Notices and Prior Work

This repository is licensed under the Apache License, Version 2.0 (`Apache-2.0`), as described in `LICENSE`, matching the license of the upstream Apache-2.0 formalizations from which the core problem definitions are preserved verbatim. See `NOTICE` for the Apache-2.0 Section 4(d) attribution notice.

## Upstream Lean Formalizations & Attribution Chain

1. **Ethan Keller (2026) — Original Planar Geometry Definitions**
   - **Source:** `ethan-keller/moser-worm-improved-bounds`, commit `9a3394130fe4f7b1df6ffdeffda16601795d9ce4` (`MoserWorm/Common/Defs.lean`)
   - **Author / Copyright Holder:** Ethan Keller (2026)
   - **License:** Apache-2.0
   - **Incorporated material:** Planar geometry declarations (`Plane`, `IsConvexUniversalCover`, `coverAreas`, and the ambient Euclidean-isometry covering framework) adapted by G. Du and preserved verbatim here in `Challenge.lean` and `C13b/Defs.lean`.

2. **G. Du (2026) — Verbatim `C13b` Problem Specification (`PALOMAR-2026-12-19-000173 v1`)**
   - **Source:** `math-optimization-problems/c13b-lebesgue-universal-cover-constant`, commit `a2aa324bf986` (`upper-bound-lean/Challenge.lean`, `upper-bound-lean/LebesgueCover/Defs.lean`, derived from commit `86cb7c25557828c35db700cd15c971946665e537`), registered as `PALOMAR-2026-12-19-000173 v1`
   - **Author / Copyright Holder:** G. Du (2026)
   - **License:** Apache-2.0
   - **Incorporated material & modifications:**
     - `Challenge.lean` and `C13b/Defs.lean`: All seven core definitions in namespace `C13b` (`Plane`, `HasUnitDiameter`, `Covers`, `IsUniversalCover`, `IsConvexUniversalCover`, `coverAreas`, `lebesgueUniversalCoverConst`) are preserved verbatim from `PALOMAR-2026-12-19-000173 v1`. Two local helper definitions (`HasExactUnitDiameter` and `IsWeakConvexUniversalCover`) are added; `scripts/Fidelity.lean` proves that `IsWeakConvexUniversalCover K ↔ IsConvexUniversalCover K`, that the area family defined by the exact wording of `teorth/optimizationproblems` `constants/13b.md` equals `C13b.coverAreas`, that a finite-area convex universal cover exists, and derives the direct catalog lower bound from `c13b_lebesgue_universal_cover_lb`.
     - `scripts/Fidelity.lean`: Reproduces the seven upstream definitions inside namespace `RefDu13b` solely to verify local definitional equality (`rfl`) and semantic equivalence with Mathlib's `Metric.diam` and `Bornology.IsBounded`.
     - No upstream upper-bound polygon-construction, constant-width, or angle-selection modules from `c13b-lebesgue-universal-cover-constant` (or its MIT-licensed `FireflySentinel` adaptations) are incorporated into this repository.

## Mathematical Background & Contemporary Prior Work

- **T. Tao**, *Optimization Problems — Constant 13b (Lebesgue's universal covering problem, convex case)*: `https://teorth.github.io/optimizationproblems/constants/13b.html` (source `constants/13b.md` defines $C_{13b}$ as the infimal area of a convex planar set $\Omega$ that can cover a congruent copy of every convex planar set of diameter $1$).
- **P. Brass and M. Sharifi** (`[BS2005]`), *A lower bound for Lebesgue's universal cover problem*, Int. J. Comput. Geom. Appl. **15** (2005), 537–544 (unstarred peer-reviewed catalog lower bound `0.832` using a unit-diameter circle, equilateral triangle, and regular pentagon).
- **U. Mishra** (`[M2026]`), *Curves of constant width and Lebesgue's covering problem*, `arXiv:2608.30538` (starred unrefereed catalog lower bound `0.8344*`).
- **W. Kirschenman** (`[Kir2026]`), *A certified lower bound $C_{13b} > 0.83645$ for Lebesgue's universal covering problem*, `willk30/optimization-certificates` @ `c6c6d4ebd679498c44b696d068f20d947310f642` (starred unrefereed catalog lower bound `0.83645*`; uses the same four-body family — disk plus Reuleaux 3-, 5-, and 7-gons — and 8D LP-weighted star-polygon shoelace + second-order Taylor-certificate architecture over 444,667 leaves verified with Arb and MPFR).
- **T. S. Tomar** (`[Tom2026]`), *A lower bound of 0.8366 for Lebesgue's universal covering problem*, Zenodo `doi:10.5281/zenodo.23509970`, `tejasvi/lebesgue-cover-bound` @ `10af98606c98ca9ffd0d9f402cae1e2efe74b792` (starred unrefereed catalog lower bound `0.8366*` using five bodies — adding the Reuleaux 9-gon — over an 11D box; repository documentation reports kernel-checked Lean 4 proofs of `0.836` and `0.8366` with standard axioms).
- **R. Pinho** (`[Pinho2026]`), five-body lower bound `0.83670*`, `rpinho/math-certificates` @ `af62ceb864979f5f1c84c085c93db925a1eabdc0` (starred unrefereed catalog entry, 2,432,400 leaves).
- **R. Blanco Gómez** (`[BlancoGomez2026]`), five-body lower bound `0.8372*`, `RobertoBlanco-lab/lebesgue-c13b-lower` @ `6c68353522069837857c188c2abb4e6ed93e47ab`, Zenodo `doi:10.5281/zenodo.25091216` (starred unrefereed catalog entry, 16,136,184 leaves).
- **J. C. Baez, K. Bagdasaryan, and P. Gibbs** (`[BBG2015]`), *The Lebesgue universal covering problem*, J. Comput. Geom. **6** (2015), no. 1, 288–299 (`arXiv:1502.01251`); **P. Gibbs** (`[Gib2018]`, `arXiv:1810.10089`); **A. Gu** (`[Gu2026]`); and **G. Du** (`[Du2026-13b-v2]`, `PALOMAR-2026-12-19-000173 v1`), upper-bound constructions for $C_{13b}$.
