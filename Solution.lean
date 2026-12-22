/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license as described in the file LICENSE.
-/
module

public import C13b.Defs
import C13b.Main

/-!
# Solution: Proof of `C_{13b} > 1671 / 2000` (Lebesgue's Convex Universal Cover Lower Bound)

Proves the two target theorems of `Challenge.lean` without importing `Challenge.lean`.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace C13b

/-- Unconditional strict lower bound for every convex set covering all convex compact planar sets
of diameter exactly `1`: `volume K > 1671 / 2000 = 0.8355`. -/
theorem c13b_weak_universal_cover_lb (K : Set Plane) (hK : IsWeakConvexUniversalCover K) :
    ENNReal.ofReal (1671 / 2000 : ℝ) < volume K :=
  weak_universal_cover_lb K hK

/-- Unconditional lower bound for Lebesgue's convex universal covering constant `C_{13b}`:
`1671 / 2000 = 0.8355 < C_{13b}` (and `1671 / 2000 ≤ C_{13b}`). -/
theorem c13b_lebesgue_universal_cover_lb :
    ENNReal.ofReal (1671 / 2000 : ℝ) ≤ lebesgueUniversalCoverConst ∧
    ENNReal.ofReal (1671 / 2000 : ℝ) < lebesgueUniversalCoverConst :=
  lebesgue_universal_cover_lb

end C13b
