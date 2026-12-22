/-
Copyright (c) 2026 Ethan Keller, G. Du, Anders Houlberg. All rights reserved.
Released under Apache-2.0 license as described in the file LICENSE (see also NOTICE
and THIRD_PARTY_NOTICES.md).
Namespace `RefDu13b` reproduces unmodified the seven core definitions from
PALOMAR-2026-12-19-000173 v1 (G. Du, adapting Ethan Keller's planar geometry
definitions, Apache-2.0) solely to verify definitional equality (`rfl`).
All fidelity theorems in `C13bFidelity` are new material by Anders Houlberg (2026).
-/
module

public import Solution
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Definitional & Semantic Fidelity Check against `PALOMAR-2026-12-19-000173 v1`,
`Mathlib` (`Metric.diam`), and `teorth/optimizationproblems` `constants/13b.md`

Standalone verification script proving (using only `[propext, Classical.choice, Quot.sound]`):
1. By `rfl`: all seven core definitions in `C13b` (`Plane`, `HasUnitDiameter`, `Covers`,
   `IsUniversalCover`, `IsConvexUniversalCover`, `coverAreas`, `lebesgueUniversalCoverConst`)
   are definitionally identical to the verbatim upstream `PALOMAR-2026-12-19-000173 v1`
   definitions (`math-optimization-problems/c13b-lebesgue-universal-cover-constant`, commit
   `a2aa324bf986`).
2. Semantic equivalence with Mathlib's `Metric.diam` and `Bornology.IsBounded`.
3. Full logical equivalence:
   `C13b.IsWeakConvexUniversalCover K ↔ C13b.IsConvexUniversalCover K`
   and equivalence with the exact `constants/13b.md` line 5 catalog wording
   (convex planar sets of diameter `1`, without imposing compactness).
4. Equality of the `constants/13b.md` catalog area family with `C13b.coverAreas`,
   the direct strict lower bound for the catalog formulation, and existence of a
   finite-area convex universal cover.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace RefDu13b

abbrev Plane := ℂ

def HasUnitDiameter (S : Set Plane) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1

def Covers (K S : Set Plane) : Prop :=
  ∃ g : Plane ≃ᵢ Plane, g '' S ⊆ K

def IsUniversalCover (K : Set Plane) : Prop :=
  ∀ S : Set Plane, HasUnitDiameter S → Covers K S

def IsConvexUniversalCover (K : Set Plane) : Prop :=
  Convex ℝ K ∧ IsUniversalCover K

def coverAreas : Set ℝ≥0∞ :=
  {a | ∃ K : Set Plane, IsConvexUniversalCover K ∧ volume K = a}

noncomputable def lebesgueUniversalCoverConst : ℝ≥0∞ :=
  sInf coverAreas

end RefDu13b

namespace C13bFidelity

-- 1. Verbatim definitional equality (`rfl`) with `PALOMAR-2026-12-19-000173 v1`
example : C13b.Plane = RefDu13b.Plane := rfl
example : @C13b.HasUnitDiameter = @RefDu13b.HasUnitDiameter := rfl
example : @C13b.Covers = @RefDu13b.Covers := rfl
example : @C13b.IsUniversalCover = @RefDu13b.IsUniversalCover := rfl
example : @C13b.IsConvexUniversalCover = @RefDu13b.IsConvexUniversalCover := rfl
example : C13b.coverAreas = RefDu13b.coverAreas := rfl
example : C13b.lebesgueUniversalCoverConst = RefDu13b.lebesgueUniversalCoverConst := rfl

-- Direct transfer of the main theorem to the verbatim reference constant
example : ENNReal.ofReal (1671 / 2000 : ℝ) ≤ RefDu13b.lebesgueUniversalCoverConst ∧
    ENNReal.ofReal (1671 / 2000 : ℝ) < RefDu13b.lebesgueUniversalCoverConst :=
  C13b.c13b_lebesgue_universal_cover_lb

-- 2. Semantic equivalence between `HasUnitDiameter` and Mathlib's `IsBounded ∧ Metric.diam ≤ 1`
theorem hasUnitDiameter_iff_isBounded_diam_le_one (S : Set C13b.Plane) :
    C13b.HasUnitDiameter S ↔ Bornology.IsBounded S ∧ Metric.diam S ≤ 1 := by
  constructor
  · intro h
    have hb : Bornology.IsBounded S := Metric.isBounded_iff.mpr ⟨1, h⟩
    exact ⟨hb, Metric.diam_le_of_forall_dist_le (by norm_num) h⟩
  · rintro ⟨hb, hd⟩ x hx y hy
    exact le_trans (Metric.dist_le_diam_of_mem hb hx hy) hd

-- 3. Semantic equivalence on compact sets between `HasExactUnitDiameter` and `Metric.diam S = 1`
theorem hasExactUnitDiameter_iff_diam_eq_one {S : Set C13b.Plane} (hS : IsCompact S) :
    C13b.HasExactUnitDiameter S ↔ Metric.diam S = 1 := by
  have hb : Bornology.IsBounded S := hS.isBounded
  constructor
  · rintro ⟨hu, x, hx, y, hy, hxy⟩
    have hle : Metric.diam S ≤ 1 := Metric.diam_le_of_forall_dist_le (by norm_num) hu
    have hge : 1 ≤ Metric.diam S := hxy ▸ Metric.dist_le_diam_of_mem hb hx hy
    exact le_antisymm hle hge
  · intro hdiam
    have hu : C13b.HasUnitDiameter S := fun x hx y hy =>
      hdiam ▸ Metric.dist_le_diam_of_mem hb hx hy
    have hne : S.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, Metric.diam_empty] at hdiam
      norm_num at hdiam
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hmax⟩ :=
      (hS.prod hS).exists_isMaxOn (hne.prod hne) continuous_dist.continuousOn
    have hxy_le : dist x y ≤ 1 := hu x hx y hy
    have hxy_ge : 1 ≤ dist x y := by
      rw [← hdiam]
      exact Metric.diam_le_of_forall_dist_le dist_nonneg fun a ha b hb =>
        hmax (show (a, b) ∈ S ×ˢ S from ⟨ha, hb⟩)
    exact ⟨hu, x, hx, y, hy, le_antisymm hxy_le hxy_ge⟩

-- Helper: `HasUnitDiameter` is preserved by `closure`
private theorem hasUnitDiameter_closure {S : Set C13b.Plane} (hS : C13b.HasUnitDiameter S) :
    C13b.HasUnitDiameter (closure S) := by
  have hsub : S ×ˢ S ⊆ {p : C13b.Plane × C13b.Plane | dist p.1 p.2 ≤ 1} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact hS x hx y hy
  have hcl : IsClosed {p : C13b.Plane × C13b.Plane | dist p.1 p.2 ≤ 1} :=
    isClosed_le continuous_dist continuous_const
  have hmem := closure_minimal hsub hcl
  intro x hx y hy
  have hp : (x, y) ∈ closure (S ×ˢ S) := by
    rw [closure_prod_eq]
    exact ⟨hx, hy⟩
  exact hmem hp

-- Helper: `HasUnitDiameter` is preserved by `convexHull ℝ`
private theorem hasUnitDiameter_convexHull {S : Set C13b.Plane} (hS : C13b.HasUnitDiameter S) :
    C13b.HasUnitDiameter (convexHull ℝ S) := by
  have h1 : ∀ y ∈ S, convexHull ℝ S ⊆ Metric.closedBall y 1 := fun y hy =>
    convexHull_min (fun x hx => by simpa [Metric.mem_closedBall] using hS x hx y hy)
      (convex_closedBall y 1)
  have h2 : ∀ x ∈ convexHull ℝ S, convexHull ℝ S ⊆ Metric.closedBall x 1 := fun x hx =>
    convexHull_min (fun y hy => by
      have hxy : dist x y ≤ 1 := by simpa [Metric.mem_closedBall] using h1 y hy hx
      simpa [Metric.mem_closedBall, dist_comm] using hxy)
      (convex_closedBall x 1)
  intro x hx y hy
  simpa [Metric.mem_closedBall, dist_comm] using h2 x hx hy

-- Helper: every nonempty planar set of diameter ≤ 1 embeds in a compact convex set of exact diameter 1
theorem exists_compact_convex_exact_unit_diam_superset {S : Set C13b.Plane}
    (hne : S.Nonempty) (hS : C13b.HasUnitDiameter S) :
    ∃ T : Set C13b.Plane, S ⊆ T ∧ Convex ℝ T ∧ IsCompact T ∧ C13b.HasExactUnitDiameter T := by
  let C : Set C13b.Plane := closure S
  have hCu : C13b.HasUnitDiameter C := hasUnitDiameter_closure hS
  have hCb : Bornology.IsBounded C := Metric.isBounded_iff.mpr ⟨1, hCu⟩
  have hCk : IsCompact C := Metric.isCompact_of_isClosed_isBounded isClosed_closure hCb
  obtain ⟨x₀, hx₀S⟩ := hne
  have hx₀C : x₀ ∈ C := subset_closure hx₀S
  have hCne : C.Nonempty := ⟨x₀, hx₀C⟩
  -- Define f(t) = sup_{a ∈ C} dist a (x₀ + t) for t : ℝ
  let f : ℝ → ℝ := fun t => sSup ((fun a : C13b.Plane => dist a (x₀ + (t : ℂ))) '' C)
  have hf_att : ∀ t : ℝ, ∃ a ∈ C, f t = dist a (x₀ + (t : ℂ)) ∧
      ∀ b ∈ C, dist b (x₀ + (t : ℂ)) ≤ f t := by
    intro t
    have hcont : ContinuousOn (fun a : C13b.Plane => dist a (x₀ + (t : ℂ))) C :=
      (continuous_id.dist continuous_const).continuousOn
    obtain ⟨a, haC, hmax⟩ := hCk.exists_isMaxOn hCne hcont
    have hbdd : BddAbove ((fun a : C13b.Plane => dist a (x₀ + (t : ℂ))) '' C) :=
      ⟨dist a (x₀ + (t : ℂ)), by rintro _ ⟨b, hbC, rfl⟩; exact hmax hbC⟩
    have hle : f t ≤ dist a (x₀ + (t : ℂ)) :=
      csSup_le (hCne.image _) (by rintro _ ⟨b, hbC, rfl⟩; exact hmax hbC)
    have hge : dist a (x₀ + (t : ℂ)) ≤ f t := le_csSup hbdd ⟨a, haC, rfl⟩
    have heq : f t = dist a (x₀ + (t : ℂ)) := le_antisymm hle hge
    exact ⟨a, haC, heq, fun b hbC => heq ▸ hmax hbC⟩
  have hf_lip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ => ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    obtain ⟨a₁, ha₁C, h1, hle₁⟩ := hf_att t₁
    obtain ⟨a₂, ha₂C, h2, hle₂⟩ := hf_att t₂
    have hstep : dist (x₀ + (t₁ : ℂ)) (x₀ + (t₂ : ℂ)) = |t₁ - t₂| := by
      rw [dist_eq_norm]
      have : (x₀ + (t₁ : ℂ)) - (x₀ + (t₂ : ℂ)) = ((t₁ - t₂ : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    have hup : f t₁ - f t₂ ≤ |t₁ - t₂| := by
      have hd1 : dist a₁ (x₀ + (t₁ : ℂ)) ≤
          dist a₁ (x₀ + (t₂ : ℂ)) + dist (x₀ + (t₂ : ℂ)) (x₀ + (t₁ : ℂ)) :=
        dist_triangle _ _ _
      have hd2 : dist a₁ (x₀ + (t₂ : ℂ)) ≤ f t₂ := hle₂ a₁ ha₁C
      rw [dist_comm (x₀ + (t₂ : ℂ)), hstep] at hd1
      linarith
    have hdn : f t₂ - f t₁ ≤ |t₁ - t₂| := by
      have hd1 : dist a₂ (x₀ + (t₂ : ℂ)) ≤
          dist a₂ (x₀ + (t₁ : ℂ)) + dist (x₀ + (t₁ : ℂ)) (x₀ + (t₂ : ℂ)) :=
        dist_triangle _ _ _
      have hd2 : dist a₂ (x₀ + (t₁ : ℂ)) ≤ f t₁ := hle₁ a₂ ha₂C
      rw [hstep] at hd1
      linarith
    exact abs_le.mpr ⟨by linarith, hup⟩
  have hf0 : f 0 ≤ 1 := by
    obtain ⟨a, haC, h0, _⟩ := hf_att 0
    rw [h0]
    simpa using hCu a haC x₀ hx₀C
  have hf1 : 1 ≤ f 1 := by
    obtain ⟨_, _, _, hle1⟩ := hf_att 1
    have hdist : dist x₀ (x₀ + (1 : ℂ)) = 1 := by
      rw [dist_eq_norm]
      have : x₀ - (x₀ + (1 : ℂ)) = -1 := by ring
      rw [this, norm_neg, norm_one]
    simpa [hdist] using hle1 x₀ hx₀C
  obtain ⟨t₀, _, hft₀⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf_lip.continuous.continuousOn ⟨hf0, hf1⟩
  let z : C13b.Plane := x₀ + (t₀ : ℂ)
  obtain ⟨a₀, ha₀C, ha₀eq, hle_z⟩ := hf_att t₀
  have hdist_a₀z : dist a₀ z = 1 := ha₀eq.symm.trans hft₀
  let C₁ : Set C13b.Plane := insert z C
  have hC₁k : IsCompact C₁ := hCk.insert z
  have hC₁u : C13b.HasUnitDiameter C₁ := by
    intro a ha b hb
    rcases ha with rfl | haC
    · rcases hb with rfl | hbC
      · simp
      · rw [dist_comm]; exact (hle_z b hbC).trans_eq hft₀
    · rcases hb with rfl | hbC
      · exact (hle_z a haC).trans_eq hft₀
      · exact hCu a haC b hbC
  let T : Set C13b.Plane := closure (convexHull ℝ C₁)
  have hTu : C13b.HasUnitDiameter T :=
    hasUnitDiameter_closure (hasUnitDiameter_convexHull hC₁u)
  have hTk : IsCompact T :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (Metric.isBounded_iff.mpr ⟨1, hTu⟩)
  refine ⟨T, ?_, (convex_convexHull ℝ C₁).closure, hTk, ?_⟩
  · exact subset_closure.trans
      ((Set.subset_insert z C).trans ((subset_convexHull ℝ C₁).trans subset_closure))
  · refine ⟨hTu, a₀, ?_, z, ?_, hdist_a₀z⟩
    · exact subset_closure (subset_convexHull ℝ C₁ (Set.mem_insert_of_mem z ha₀C))
    · exact subset_closure (subset_convexHull ℝ C₁ (Set.mem_insert z C))

-- 4. Full logical equivalence: `IsWeakConvexUniversalCover K ↔ IsConvexUniversalCover K`
theorem isWeakConvexUniversalCover_iff_isConvexUniversalCover (K : Set C13b.Plane) :
    C13b.IsWeakConvexUniversalCover K ↔ C13b.IsConvexUniversalCover K := by
  constructor
  · rintro ⟨hconv, hcov⟩
    refine ⟨hconv, fun S hS => ?_⟩
    by_cases hne : S.Nonempty
    · obtain ⟨T, hST, hTc, hTk, hTd⟩ := exists_compact_convex_exact_unit_diam_superset hne hS
      obtain ⟨g, hgT⟩ := hcov T hTc hTk hTd
      exact ⟨g, (Set.image_mono hST).trans hgT⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨IsometryEquiv.refl C13b.Plane, by simp⟩
  · rintro ⟨hconv, hcov⟩
    exact ⟨hconv, fun S _ _ hSd => hcov S hSd.1⟩

-- 5. Exact `teorth/optimizationproblems` `constants/13b.md` line 5 formulation
--    ("infimal area of a convex planar set Ω that can cover a congruent copy of every
--     convex planar set of diameter 1" — without imposing compactness on `S`):
def IsCatalogConvexUniversalCover (K : Set C13b.Plane) : Prop :=
  Convex ℝ K ∧
    ∀ S : Set C13b.Plane, Convex ℝ S → Metric.diam S = 1 → C13b.Covers K S

def catalogCoverAreas : Set ℝ≥0∞ :=
  {a | ∃ K : Set C13b.Plane, IsCatalogConvexUniversalCover K ∧ volume K = a}

theorem isCatalogConvexUniversalCover_iff_isConvexUniversalCover (K : Set C13b.Plane) :
    IsCatalogConvexUniversalCover K ↔ C13b.IsConvexUniversalCover K := by
  rw [← isWeakConvexUniversalCover_iff_isConvexUniversalCover]
  constructor
  · rintro ⟨hconv, hcov⟩
    exact ⟨hconv, fun S hSc hSk hSd =>
      hcov S hSc ((hasExactUnitDiameter_iff_diam_eq_one hSk).mp hSd)⟩
  · intro hweak
    have hfull := (isWeakConvexUniversalCover_iff_isConvexUniversalCover K).mp hweak
    refine ⟨hfull.1, fun S _ hdiam => hfull.2 S ?_⟩
    have hne_top : Metric.ediam S ≠ ⊤ := by
      intro htop
      have : Metric.diam S = 0 := by simp [Metric.diam, htop]
      linarith
    have hb : Bornology.IsBounded S := Metric.isBounded_iff_ediam_ne_top.mpr hne_top
    exact (hasUnitDiameter_iff_isBounded_diam_le_one S).mpr ⟨hb, le_of_eq hdiam⟩

theorem catalogCoverAreas_eq_coverAreas : catalogCoverAreas = C13b.coverAreas := by
  ext a
  simp only [catalogCoverAreas, C13b.coverAreas, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨K, hK, rfl⟩
  · exact ⟨K, (isCatalogConvexUniversalCover_iff_isConvexUniversalCover K).mp hK, rfl⟩
  · exact ⟨K, (isCatalogConvexUniversalCover_iff_isConvexUniversalCover K).mpr hK, rfl⟩

-- 6. Direct strict lower bound for the exact `constants/13b.md` formulation
theorem catalog_lebesgue_universal_cover_lb :
    ENNReal.ofReal (1671 / 2000 : ℝ) < sInf catalogCoverAreas := by
  rw [catalogCoverAreas_eq_coverAreas]
  exact C13b.c13b_lebesgue_universal_cover_lb.2

-- 7. Non-vacuousness: existence of a finite-area convex universal cover (unit closed disk)
theorem exists_finite_area_convexUniversalCover :
    ∃ K : Set C13b.Plane, C13b.IsConvexUniversalCover K ∧ volume K < ⊤ := by
  refine ⟨Metric.closedBall (0 : C13b.Plane) 1, ⟨convex_closedBall 0 1, ?_⟩,
    measure_closedBall_lt_top⟩
  intro S hS
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨IsometryEquiv.addRight (-x₀), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    simp only [IsometryEquiv.addRight_apply, Metric.mem_closedBall, dist_zero_right]
    have h : dist y x₀ ≤ 1 := hS y hy x₀ hx₀
    simpa [dist_eq_norm, sub_eq_add_neg] using h
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨IsometryEquiv.refl C13b.Plane, by simp⟩

end C13bFidelity

#print axioms C13bFidelity.isWeakConvexUniversalCover_iff_isConvexUniversalCover
#print axioms C13bFidelity.catalogCoverAreas_eq_coverAreas
#print axioms C13bFidelity.catalog_lebesgue_universal_cover_lb
#print axioms C13bFidelity.exists_finite_area_convexUniversalCover
