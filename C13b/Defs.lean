/-
Copyright (c) 2026 Ethan Keller, G. Du, Anders Houlberg. All rights reserved.
Released under Apache-2.0 license as described in the file LICENSE (see also NOTICE
and THIRD_PARTY_NOTICES.md).

Core definitions in namespace C13b (`Plane`, `HasUnitDiameter`, `Covers`,
`IsUniversalCover`, `IsConvexUniversalCover`, `coverAreas`,
`lebesgueUniversalCoverConst`) are preserved verbatim from
PALOMAR-2026-12-19-000173 v1 (math-optimization-problems/c13b-lebesgue-universal-cover-constant,
commit a2aa324bf986, Copyright (c) 2026 G. Du), which adapts planar geometry definitions
(`Plane`, `IsConvexUniversalCover`, `coverAreas`) from ethan-keller/moser-worm-improved-bounds
(commit 9a3394130fe4f7b1df6ffdeffda16601795d9ce4, Copyright (c) 2026 Ethan Keller).

Apache-2.0 Section 4(b) modification notice: This file was modified by Anders Houlberg
(2026) from upstream `upper-bound-lean/LebesgueCover/Defs.lean` by preserving the seven
core `C13b` definitions verbatim, adding the helper predicates `HasExactUnitDiameter` and
`IsWeakConvexUniversalCover`, and omitting upstream upper-bound helper lemmas not used by
this lower-bound formalization.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.MetricSpace.Isometry

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace C13b

/-- The Euclidean plane `ℝ²` identified with `ℂ`, with its standard norm and Lebesgue measure. -/
abbrev Plane := ℂ

/-- A planar subset `S ⊆ ℂ` has diameter at most `1` if every pair of points in `S` is at
Euclidean distance at most `1`. -/
def HasUnitDiameter (S : Set Plane) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1

/-- A planar subset `S ⊆ ℂ` has diameter *exactly* `1` if every pair of points has distance at most
`1` and some pair of points attains distance `1`. -/
def HasExactUnitDiameter (S : Set Plane) : Prop :=
  HasUnitDiameter S ∧ ∃ x ∈ S, ∃ y ∈ S, dist x y = 1

/-- A set `K ⊆ ℂ` covers `S ⊆ ℂ` if some Euclidean isometry (translation, rotation, or reflection)
maps `S` into `K`. -/
def Covers (K S : Set Plane) : Prop :=
  ∃ g : Plane ≃ᵢ Plane, g '' S ⊆ K

/-- A planar set `K ⊆ ℂ` is a universal cover if it covers every set of diameter at most `1`. -/
def IsUniversalCover (K : Set Plane) : Prop :=
  ∀ S : Set Plane, HasUnitDiameter S → Covers K S

/-- A convex universal cover for Lebesgue's universal covering problem. -/
def IsConvexUniversalCover (K : Set Plane) : Prop :=
  Convex ℝ K ∧ IsUniversalCover K

/-- A convex planar set covering every convex compact planar set of exact diameter `1`
(equivalent to `IsConvexUniversalCover K` and to the `constants/13b.md` formulation; see
`scripts/Fidelity.lean`). -/
def IsWeakConvexUniversalCover (K : Set Plane) : Prop :=
  Convex ℝ K ∧
    ∀ S : Set Plane, Convex ℝ S → IsCompact S → HasExactUnitDiameter S → Covers K S

/-- The set of Lebesgue areas of all convex universal covers in the plane. -/
def coverAreas : Set ℝ≥0∞ :=
  {a | ∃ K : Set Plane, IsConvexUniversalCover K ∧ volume K = a}

/-- Lebesgue's convex universal covering constant `C_{13b}`: the infimal 2D Lebesgue measure over
all convex universal covers of planar sets of diameter at most `1`. -/
noncomputable def lebesgueUniversalCoverConst : ℝ≥0∞ :=
  sInf coverAreas

end C13b
