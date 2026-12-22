/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license as described in the file LICENSE.
-/
module

public import C13b.FarCutoff
import Mathlib.Analysis.Calculus.MeanValue

/-!
# 8D Certificate Taylor-2 Engine, Box Geometry, and Rotation Approximation

Builds the analytic foundation for `C13b.CertSound`:
- `Param8D`, `CoversCore`, `InBox`, `ValidBox`, and `inBox_split_d0`..`inBox_split_d7`.
- `checkWedgeBox_sound` and `checkCutBox_sound` (invoking `far_cutoff_b3/b5/b7`).
- Exact `mkPose8` bounds (`‖t_b - t_c‖ ≤ hxy_b / W`, `|φ_b - φ_c| ≤ hphi_b / W`, Weierstrass
  `cs/sn` error `≤ 1 / W`, and `rotVec` error `≤ EPS_ROT / W = 5 / W`).
- Elementary 1D Taylor-2 lower bound (`taylor2_lb`) via `monotoneOn_of_deriv_nonneg`.
- `TayBound` specification for `TayAcc` + `applyDiagTerm`, `offDrop`, and `finishTaylor_sound`.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace C13b

-- ============================================================================
-- Section 1: 8D Parameters, Core Coverage, Box Predicates, and Bisection
-- ============================================================================

structure Param8D where
  x3 : ℝ
  y3 : ℝ
  x5 : ℝ
  y5 : ℝ
  u5 : ℝ
  x7 : ℝ
  y7 : ℝ
  u7 : ℝ

def Param8D.t3 (p : Param8D) : ℂ := ⟨p.x3, p.y3⟩
def Param8D.t5 (p : Param8D) : ℂ := ⟨p.x5, p.y5⟩
noncomputable def Param8D.phi5 (p : Param8D) : ℝ := 2 * Real.arctan p.u5
def Param8D.t7 (p : Param8D) : ℂ := ⟨p.x7, p.y7⟩
noncomputable def Param8D.phi7 (p : Param8D) : ℝ := 2 * Real.arctan p.u7

/-- A convex set `K` covering `disk`, unrotated `t3 + B3`, rotated `t5 + e^{i φ5} B5`,
and rotated `t7 + e^{i φ7} B7`, with `t3` in the canonical first wedge `0 ≤ y3 ≤ √3 x3`. -/
def CoversCore (K : Set Plane) (p : Param8D) : Prop :=
  Convex ℝ K ∧
  disk ⊆ K ∧
  (fun z => p.t3 + z) '' reuleaux 3 ⊆ K ∧
  (fun z => p.t5 + unitVec p.phi5 * z) '' reuleaux 5 ⊆ K ∧
  (fun z => p.t7 + unitVec p.phi7 * z) '' reuleaux 7 ⊆ K ∧
  0 ≤ p.x3 ∧ 0 ≤ p.y3 ∧ p.y3 ≤ Real.sqrt 3 * p.x3

/-- Coordinate conversion from biased integer grid (`BOX_BIAS = S_INT = 2^20`) to `ℝ`. -/
noncomputable def boxCoord (n : Nat) : ℝ :=
  ((n : ℝ) - (BOX_BIAS : ℝ)) / (S_INT : ℝ)

def InBox (l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 : Nat) (p : Param8D) : Prop :=
  boxCoord l0 ≤ p.x3 ∧ p.x3 ≤ boxCoord h0 ∧
  boxCoord l1 ≤ p.y3 ∧ p.y3 ≤ boxCoord h1 ∧
  boxCoord l2 ≤ p.x5 ∧ p.x5 ≤ boxCoord h2 ∧
  boxCoord l3 ≤ p.y5 ∧ p.y5 ≤ boxCoord h3 ∧
  boxCoord l4 ≤ p.u5 ∧ p.u5 ≤ boxCoord h4 ∧
  boxCoord l5 ≤ p.x7 ∧ p.x7 ≤ boxCoord h5 ∧
  boxCoord l6 ≤ p.y7 ∧ p.y7 ≤ boxCoord h6 ∧
  boxCoord l7 ≤ p.u7 ∧ p.u7 ≤ boxCoord h7

/-- Pure `Nat` validity predicate on an 8D box, decidable instantaneously by `omega`.
Guarantees all translations stay inside `[-1/4, 1/4]^2` (so `‖t_b‖ ≤ 3/8`) and `u5, u7 ∈ [0, 1]`
(so `S2_INT - cu^2 ≥ 0` in `mkPose8`). -/
def ValidBox (l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 : Nat) : Prop :=
  l0 ≤ h0 ∧ l1 ≤ h1 ∧ l2 ≤ h2 ∧ l3 ≤ h3 ∧ l4 ≤ h4 ∧ l5 ≤ h5 ∧ l6 ≤ h6 ∧ l7 ≤ h7 ∧
  786432 ≤ l0 ∧ h0 ≤ 1310720 ∧
  786432 ≤ l1 ∧ h1 ≤ 1310720 ∧
  786432 ≤ l2 ∧ h2 ≤ 1310720 ∧
  786432 ≤ l3 ∧ h3 ≤ 1310720 ∧
  1048576 ≤ l4 ∧ h4 ≤ 2097152 ∧
  786432 ≤ l5 ∧ h5 ≤ 1310720 ∧
  786432 ≤ l6 ∧ h6 ≤ 1310720 ∧
  1048576 ≤ l7 ∧ h7 ≤ 2097152

theorem inBox_split_d0 {l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 : Nat}
    {p : Param8D} {Q : Prop} (_ : l0 ≤ h0)
    (hp : InBox l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 p)
    (hL : InBox l0 l1 l2 l3 l4 l5 l6 l7 ((l0 + h0) / 2) h1 h2 h3 h4 h5 h6 h7 p → Q)
    (hR : InBox ((l0 + h0) / 2) l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 p → Q) : Q := by
  by_cases h : p.x3 ≤ boxCoord ((l0 + h0) / 2)
  · exact hL ⟨hp.1, h, hp.2.2⟩
  · exact hR ⟨le_of_not_ge h, hp.2⟩

theorem inBox_split_d1 {l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 : Nat}
    {p : Param8D} {Q : Prop} (_ : l1 ≤ h1)
    (hp : InBox l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 p)
    (hL : InBox l0 l1 l2 l3 l4 l5 l6 l7 h0 ((l1 + h1) / 2) h2 h3 h4 h5 h6 h7 p → Q)
    (hR : InBox l0 ((l1 + h1) / 2) l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 p → Q) : Q := by
  by_cases h : p.y3 ≤ boxCoord ((l1 + h1) / 2)
  · exact hL ⟨hp.1, hp.2.1, hp.2.2.1, h, hp.2.2.2.2⟩
  · exact hR ⟨hp.1, hp.2.1, le_of_not_ge h, hp.2.2.2⟩

theorem inBox_split_d2 {l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 : Nat}
    {p : Param8D} {Q : Prop} (_ : l2 ≤ h2)
    (hp : InBox l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 p)
    (hL : InBox l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 ((l2 + h2) / 2) h3 h4 h5 h6 h7 p → Q)
    (hR : InBox l0 l1 ((l2 + h2) / 2) l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 p → Q) : Q := by
  by_cases h : p.x5 ≤ boxCoord ((l2 + h2) / 2)
  · exact hL ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, h, hp.2.2.2.2.2.2⟩
  · exact hR ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, le_of_not_ge h, hp.2.2.2.2.2⟩

theorem inBox_split_d3 {l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 : Nat}
    {p : Param8D} {Q : Prop} (_ : l3 ≤ h3)
    (hp : InBox l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 p)
    (hL : InBox l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 ((l3 + h3) / 2) h4 h5 h6 h7 p → Q)
    (hR : InBox l0 l1 l2 ((l3 + h3) / 2) l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 p → Q) : Q := by
  by_cases h : p.y5 ≤ boxCoord ((l3 + h3) / 2)
  · exact hL ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.1, h, hp.2.2.2.2.2.2.2.2⟩
  · exact hR ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
              le_of_not_ge h, hp.2.2.2.2.2.2.2⟩

theorem inBox_split_d4 {l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 : Nat}
    {p : Param8D} {Q : Prop} (_ : l4 ≤ h4)
    (hp : InBox l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 p)
    (hL : InBox l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 ((l4 + h4) / 2) h5 h6 h7 p → Q)
    (hR : InBox l0 l1 l2 l3 ((l4 + h4) / 2) l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 p → Q) : Q := by
  by_cases h : p.u5 ≤ boxCoord ((l4 + h4) / 2)
  · exact hL ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, h,
              hp.2.2.2.2.2.2.2.2.2.2⟩
  · exact hR ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, le_of_not_ge h,
              hp.2.2.2.2.2.2.2.2.2⟩

theorem inBox_split_d5 {l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 : Nat}
    {p : Param8D} {Q : Prop} (_ : l5 ≤ h5)
    (hp : InBox l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 p)
    (hL : InBox l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 ((l5 + h5) / 2) h6 h7 p → Q)
    (hR : InBox l0 l1 l2 l3 l4 ((l5 + h5) / 2) l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 p → Q) : Q := by
  by_cases h : p.x7 ≤ boxCoord ((l5 + h5) / 2)
  · exact hL ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.2.2.2.2.1, h, hp.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · exact hR ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1,
              le_of_not_ge h, hp.2.2.2.2.2.2.2.2.2.2.2⟩

theorem inBox_split_d6 {l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 : Nat}
    {p : Param8D} {Q : Prop} (_ : l6 ≤ h6)
    (hp : InBox l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 p)
    (hL : InBox l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 ((l6 + h6) / 2) h7 p → Q)
    (hR : InBox l0 l1 l2 l3 l4 l5 ((l6 + h6) / 2) l7 h0 h1 h2 h3 h4 h5 h6 h7 p → Q) : Q := by
  by_cases h : p.y7 ≤ boxCoord ((l6 + h6) / 2)
  · exact hL ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.1,
              h, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · exact hR ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1, le_of_not_ge h,
              hp.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem inBox_split_d7 {l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 : Nat}
    {p : Param8D} {Q : Prop} (_ : l7 ≤ h7)
    (hp : InBox l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 p)
    (hL : InBox l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 ((l7 + h7) / 2) p → Q)
    (hR : InBox l0 l1 l2 l3 l4 l5 l6 ((l7 + h7) / 2) h0 h1 h2 h3 h4 h5 h6 h7 p → Q) : Q := by
  by_cases h : p.u7 ≤ boxCoord ((l7 + h7) / 2)
  · exact hL ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h⟩
  · exact hR ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, le_of_not_ge h, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

-- ============================================================================
-- Section 2: Wedge Exclusion and Far-Cutoff Leaf Soundness
-- ============================================================================

theorem checkWedgeBox_sound {l0 l1 h0 h1 : Nat} {K : Set Plane} {p : Param8D}
    (hchk : checkWedgeBox l0 l1 h0 h1 = true)
    (hK : CoversCore K p)
    (hx : p.x3 ≤ boxCoord h0) (hy : boxCoord l1 ≤ p.y3) : False := by
  have hS : (0 : ℝ) < (S_INT : ℝ) := by unfold S_INT; norm_num
  unfold checkWedgeBox at hchk
  have hl1 : BOX_BIAS < l1 := by
    by_contra h
    have ht : Nat.ble l1 BOX_BIAS = true := natBle_true.mpr (by omega)
    simp [ht] at hchk
  have hh0 : BOX_BIAS ≤ h0 := by
    by_contra h
    have hf : Nat.ble BOX_BIAS h0 = false := natBle_false.mpr (by omega)
    simp [hf] at hchk
  have hlt_f : Nat.ble l1 BOX_BIAS = false := natBle_false.mpr hl1
  have hge_t : Nat.ble BOX_BIAS h0 = true := natBle_true.mpr hh0
  simp only [hlt_f, hge_t, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
             natSub_eq, natMul_eq, natAdd_eq, natBle_true] at hchk
  have hsq : 3 * (((h0 - BOX_BIAS : Nat) : ℝ)) ^ 2 < (((l1 - BOX_BIAS : Nat) : ℝ)) ^ 2 := by
    have h' : ((3 * ((h0 - BOX_BIAS) * (h0 - BOX_BIAS)) + 1 : Nat) : ℝ) ≤
        (((l1 - BOX_BIAS) * (l1 - BOX_BIAS) : Nat) : ℝ) := by exact_mod_cast hchk
    have hx_sq : (((h0 - BOX_BIAS : Nat) : ℝ)) ^ 2 = ((h0 - BOX_BIAS : Nat) : ℝ) * ((h0 - BOX_BIAS : Nat) : ℝ) := sq _
    have hy_sq : (((l1 - BOX_BIAS : Nat) : ℝ)) ^ 2 = ((l1 - BOX_BIAS : Nat) : ℝ) * ((l1 - BOX_BIAS : Nat) : ℝ) := sq _
    push_cast at h'; linarith
  have hbx0 : boxCoord h0 = ((h0 - BOX_BIAS : Nat) : ℝ) / (S_INT : ℝ) := by
    unfold boxCoord; congr 1; rw [Nat.cast_sub hh0]
  have hby1 : boxCoord l1 = ((l1 - BOX_BIAS : Nat) : ℝ) / (S_INT : ℝ) := by
    unfold boxCoord; congr 1; rw [Nat.cast_sub (le_of_lt hl1)]
  have h3x : (Real.sqrt 3 * p.x3) ^ 2 ≤ 3 * (boxCoord h0) ^ 2 := by
    have hx0 : 0 ≤ p.x3 := hK.2.2.2.2.2.1
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [mul_pow, hsq3]; nlinarith only [hx, hx0]
  have hy2 : (boxCoord l1) ^ 2 ≤ p.y3 ^ 2 := by
    have hb0 : 0 ≤ boxCoord l1 := by rw [hby1]; positivity
    nlinarith only [hy, hb0]
  have hlt2 : 3 * (boxCoord h0) ^ 2 < (boxCoord l1) ^ 2 := by
    rw [hbx0, hby1, div_pow, div_pow, mul_div_assoc']
    exact div_lt_div_of_pos_right hsq (sq_pos_of_pos hS)
  have hwy : p.y3 ^ 2 ≤ (Real.sqrt 3 * p.x3) ^ 2 := by
    have hy0 : 0 ≤ p.y3 := hK.2.2.2.2.2.2.1
    have hw := hK.2.2.2.2.2.2.2
    nlinarith only [hy0, hw]
  linarith

private lemma minAbsBiased_le {lo hi : Nat} {x : ℝ}
    (hlo : boxCoord lo ≤ x) (hhi : x ≤ boxCoord hi) :
    (minAbsBiased lo hi : ℝ) / (S_INT : ℝ) ≤ |x| := by
  have hS : (0 : ℝ) < (S_INT : ℝ) := by unfold S_INT; norm_num
  unfold minAbsBiased
  by_cases h1 : BOX_BIAS ≤ lo
  · have hb1 : Nat.ble BOX_BIAS lo = true := natBle_true.mpr h1
    simp only [hb1, ↓reduceIte, natSub_eq]
    have hbc : boxCoord lo = ((lo - BOX_BIAS : Nat) : ℝ) / (S_INT : ℝ) := by
      unfold boxCoord; congr 1; rw [Nat.cast_sub h1]
    rw [hbc] at hlo
    exact le_trans hlo (le_abs_self x)
  · have hb1 : Nat.ble BOX_BIAS lo = false := natBle_false.mpr (by omega)
    simp only [hb1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : hi ≤ BOX_BIAS
    · have hb2 : Nat.ble hi BOX_BIAS = true := natBle_true.mpr h2
      simp only [hb2, ↓reduceIte, natSub_eq]
      have hbc : -boxCoord hi = ((BOX_BIAS - hi : Nat) : ℝ) / (S_INT : ℝ) := by
        unfold boxCoord; rw [← neg_div]; congr 1; rw [Nat.cast_sub h2]; ring
      have : ((BOX_BIAS - hi : Nat) : ℝ) / (S_INT : ℝ) ≤ -x := by linarith
      exact le_trans this (neg_le_abs x)
    · have hb2 : Nat.ble hi BOX_BIAS = false := natBle_false.mpr (by omega)
      simp only [hb2, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_div]
      exact abs_nonneg x

private lemma norm_ge_of_minAbs_sq {loX hiX loY hiY R : Nat} {z : ℂ}
    (hx0 : boxCoord loX ≤ z.re) (hx1 : z.re ≤ boxCoord hiX)
    (hy0 : boxCoord loY ≤ z.im) (hy1 : z.im ≤ boxCoord hiY)
    (hsq : R * R ≤ minAbsBiased loX hiX * minAbsBiased loX hiX +
                   minAbsBiased loY hiY * minAbsBiased loY hiY) :
    (R : ℝ) / (S_INT : ℝ) ≤ ‖z‖ := by
  have hS : (0 : ℝ) < (S_INT : ℝ) := by unfold S_INT; norm_num
  have hx := minAbsBiased_le hx0 hx1
  have hy := minAbsBiased_le hy0 hy1
  have h1 : ((R : ℝ) / (S_INT : ℝ)) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hsqR : ((R : ℝ) / (S_INT : ℝ)) ^ 2 ≤
        ((minAbsBiased loX hiX : ℝ) / (S_INT : ℝ)) ^ 2 +
        ((minAbsBiased loY hiY : ℝ) / (S_INT : ℝ)) ^ 2 := by
      rw [div_pow, div_pow, div_pow, ← add_div]
      apply div_le_div_of_nonneg_right _ (le_of_lt (sq_pos_of_pos hS))
      have h' : ((R * R : Nat) : ℝ) ≤ ((minAbsBiased loX hiX * minAbsBiased loX hiX +
          minAbsBiased loY hiY * minAbsBiased loY hiY : Nat) : ℝ) := by exact_mod_cast hsq
      push_cast at h'; nlinarith only [h']
    have hx2 : ((minAbsBiased loX hiX : ℝ) / (S_INT : ℝ)) ^ 2 ≤ z.re * z.re := by
      have : |z.re| ^ 2 = z.re * z.re := by rw [sq_abs]; ring
      nlinarith only [hx, this, div_nonneg (Nat.cast_nonneg (minAbsBiased loX hiX)) (le_of_lt hS)]
    have hy2 : ((minAbsBiased loY hiY : ℝ) / (S_INT : ℝ)) ^ 2 ≤ z.im * z.im := by
      have : |z.im| ^ 2 = z.im * z.im := by rw [sq_abs]; ring
      nlinarith only [hy, this, div_nonneg (Nat.cast_nonneg (minAbsBiased loY hiY)) (le_of_lt hS)]
    linarith
  nlinarith only [h1, norm_nonneg z, div_nonneg (Nat.cast_nonneg R) (le_of_lt hS)]

theorem checkCutBox_sound {l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 : Nat}
    {K : Set Plane} {p : Param8D}
    (hchk : checkCutBox l0 l1 l2 l3 l5 l6 h0 h1 h2 h3 h5 h6 = true)
    (hK : CoversCore K p)
    (hp : InBox l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 p) :
    ENNReal.ofReal ((167101 : ℝ) / 200000) ≤ volume K := by
  unfold checkCutBox at hchk
  simp only [Bool.or_eq_true, natMul_eq, natAdd_eq, natBle_true] at hchk
  rcases hchk with (h3 | h5) | h7
  · have ht3 : (R3_INT : ℝ) / (S_INT : ℝ) ≤ ‖p.t3‖ :=
      norm_ge_of_minAbs_sq hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 h3
    have hB3 : (fun z => p.t3 + unitVec 0 * z) '' reuleaux 3 ⊆ K := by
      simpa [unitVec_zero] using hK.2.2.1
    exact far_cutoff_b3 hK.1 hK.2.1 hB3 ht3
  · have ht5 : (R5_INT : ℝ) / (S_INT : ℝ) ≤ ‖p.t5‖ :=
      norm_ge_of_minAbs_sq hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 h5
    exact far_cutoff_b5 hK.1 hK.2.1 hK.2.2.2.1 ht5
  · have ht7 : (R7_INT : ℝ) / (S_INT : ℝ) ≤ ‖p.t7‖ :=
      norm_ge_of_minAbs_sq hp.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.1
        hp.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h7
    exact far_cutoff_b7 hK.1 hK.2.1 hK.2.2.2.2.1 ht7

-- ============================================================================
-- Section 3: Biased-Nat & `mkPose8` + `rotVec` (`EPS_ROT = 5`) Soundness
-- ============================================================================

lemma bAddSMul_toInt {acc k : Nat} {s : SInt} (hno : s.mag * k ≤ acc) :
    ((bAddSMul acc s k : Nat) : ℤ) = (acc : ℤ) + s.toInt * (k : ℤ) := by
  cases s with | mk neg mag =>
  dsimp only at hno
  cases neg
  · simp only [bAddSMul, SInt.toInt, Bool.false_eq_true, ↓reduceIte, natAdd_eq, natMul_eq]
    push_cast; ring
  · simp only [bAddSMul, SInt.toInt, ↓reduceIte, natSub_eq, natMul_eq]
    rw [Nat.cast_sub hno]; push_cast; ring

lemma bSubSMul_toInt {acc k : Nat} {s : SInt} (hno : s.mag * k ≤ acc) :
    ((bSubSMul acc s k : Nat) : ℤ) = (acc : ℤ) - s.toInt * (k : ℤ) := by
  cases s with | mk neg mag =>
  dsimp only at hno
  cases neg
  · simp only [bSubSMul, SInt.toInt, Bool.false_eq_true, ↓reduceIte, natSub_eq, natMul_eq]
    rw [Nat.cast_sub hno]; push_cast; ring
  · simp only [bSubSMul, SInt.toInt, ↓reduceIte, natAdd_eq, natMul_eq]
    push_cast; ring

lemma bAddW_toInt {acc e w : Nat} (hno : w * bAbs e ≤ acc) :
    ((bAddW acc e w : Nat) : ℤ) = (acc : ℤ) + (w : ℤ) * ((e : ℤ) - (ACC_BIAS : ℤ)) := by
  unfold bAddW
  unfold bAbs at hno
  by_cases h : ACC_BIAS ≤ e
  · have hb : Nat.ble ACC_BIAS e = true := natBle_true.mpr h
    simp only [hb, ↓reduceIte, natAdd_eq, natSub_eq, natMul_eq] at hno ⊢
    push_cast [h]; ring
  · have hb : Nat.ble ACC_BIAS e = false := natBle_false.mpr (by omega)
    simp only [hb, Bool.false_eq_true, ↓reduceIte, natSub_eq, natMul_eq] at hno ⊢
    rw [Nat.cast_sub hno]; push_cast
    have h2 : ((ACC_BIAS - e : Nat) : ℤ) = (ACC_BIAS : ℤ) - (e : ℤ) := by omega
    rw [h2]; ring

/-- Box center `Param8D` corresponding to integer midpoints `c_i = (l_i + h_i) / 2`. -/
noncomputable def boxCenter (l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 : Nat) : Param8D :=
  { x3 := boxCoord ((l0 + h0) / 2)
    y3 := boxCoord ((l1 + h1) / 2)
    x5 := boxCoord ((l2 + h2) / 2)
    y5 := boxCoord ((l3 + h3) / 2)
    u5 := boxCoord ((l4 + h4) / 2)
    x7 := boxCoord ((l5 + h5) / 2)
    y7 := boxCoord ((l6 + h6) / 2)
    u7 := boxCoord ((l7 + h7) / 2) }

/-- 8D angle-linear displacement `δ : Fin 8 → ℝ` from center `c` to target `p`. -/
noncomputable def disp8 (c p : Param8D) : Fin 8 → ℝ
  | ⟨0, _⟩ => p.x3 - c.x3
  | ⟨1, _⟩ => p.y3 - c.y3
  | ⟨2, _⟩ => p.x5 - c.x5
  | ⟨3, _⟩ => p.y5 - c.y5
  | ⟨4, _⟩ => p.phi5 - c.phi5
  | ⟨5, _⟩ => p.x7 - c.x7
  | ⟨6, _⟩ => p.y7 - c.y7
  | ⟨7, _⟩ => p.phi7 - c.phi7

/-- Affine-in-angle pose path `s ↦ posePt8 c δ s b idx` from `s = 0` (`c`) to `s = 1` (`p`). -/
noncomputable def posePt8 (c : Param8D) (δ : Fin 8 → ℝ) (s : ℝ) : BodyId → Nat → ℂ
  | .d,  idx => bodyPt .d idx
  | .b3, idx => (c.t3 + (s : ℂ) * ⟨δ 0, δ 1⟩) + bodyPt .b3 idx
  | .b5, idx => (c.t5 + (s : ℂ) * ⟨δ 2, δ 3⟩) + unitVec (c.phi5 + s * δ 4) * bodyPt .b5 idx
  | .b7, idx => (c.t7 + (s : ℂ) * ⟨δ 5, δ 6⟩) + unitVec (c.phi7 + s * δ 7) * bodyPt .b7 idx

lemma posePt8_zero (c : Param8D) (δ : Fin 8 → ℝ) (b : BodyId) (idx : Nat) :
    posePt8 c δ 0 b idx =
      match b with
      | .d  => bodyPt .d idx
      | .b3 => c.t3 + bodyPt .b3 idx
      | .b5 => c.t5 + unitVec c.phi5 * bodyPt .b5 idx
      | .b7 => c.t7 + unitVec c.phi7 * bodyPt .b7 idx := by
  cases b <;> simp [posePt8]

lemma posePt8_one (c p : Param8D) (b : BodyId) (idx : Nat) :
    posePt8 c (disp8 c p) 1 b idx =
      match b with
      | .d  => bodyPt .d idx
      | .b3 => p.t3 + bodyPt .b3 idx
      | .b5 => p.t5 + unitVec p.phi5 * bodyPt .b5 idx
      | .b7 => p.t7 + unitVec p.phi7 * bodyPt .b7 idx := by
  cases b
  · rfl
  · simp only [posePt8, Complex.ofReal_one, one_mul]
    congr 1; apply Complex.ext <;> simp [Param8D.t3, disp8]
  · simp only [posePt8, Complex.ofReal_one, one_mul, one_mul]
    congr 1
    · apply Complex.ext <;> simp [Param8D.t5, disp8]
    · congr 2; simp [disp8]
  · simp only [posePt8, Complex.ofReal_one, one_mul]
    congr 1
    · apply Complex.ext <;> simp [Param8D.t7, disp8]
    · congr 2; simp [disp8]

lemma posePt8_continuousOn (c : Param8D) (δ : Fin 8 → ℝ) (b : BodyId) (idx : Nat) :
    ContinuousOn (fun s => posePt8 c δ s b idx) (Icc 0 1) := by
  apply Continuous.continuousOn
  cases b with
  | d => exact continuous_const
  | b3 =>
    exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const
  | b5 | b7 =>
    have hunit : ∀ φ0 dφ : ℝ, Continuous (fun s : ℝ => unitVec (φ0 + s * dφ)) := fun φ0 dφ => by
      unfold unitVec
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.add (continuous_id.mul continuous_const))).mul
          continuous_const)
    exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add
      ((hunit _ _).mul continuous_const)

/-- Bundled geometric guarantees on `P := mkPose8 ...` for an even-width valid box. -/
structure PoseBounds (P : Pose8) (c : Param8D) (δ : Fin 8 → ℝ) : Prop where
  tx1_eq : P.tx1.toReal / (W_INT : ℝ) = c.x3
  ty1_eq : P.ty1.toReal / (W_INT : ℝ) = c.y3
  tx2_eq : P.tx2.toReal / (W_INT : ℝ) = c.x5
  ty2_eq : P.ty2.toReal / (W_INT : ℝ) = c.y5
  tx3_eq : P.tx3.toReal / (W_INT : ℝ) = c.x7
  ty3_eq : P.ty3.toReal / (W_INT : ℝ) = c.y7
  tn2_ge : ‖c.t5‖ ≤ (P.tn2 : ℝ) / (W_INT : ℝ)
  tn3_ge : ‖c.t7‖ ≤ (P.tn3 : ℝ) / (W_INT : ℝ)
  tx1_mag : P.tx1.mag ≤ W_INT / 4
  ty1_mag : P.ty1.mag ≤ W_INT / 4
  tx2_mag : P.tx2.mag ≤ W_INT / 4
  ty2_mag : P.ty2.mag ≤ W_INT / 4
  tx3_mag : P.tx3.mag ≤ W_INT / 4
  ty3_mag : P.ty3.mag ≤ W_INT / 4
  tn2_le : P.tn2 ≤ W_INT / 2
  tn3_le : P.tn3 ≤ W_INT / 2
  cs2_err : |P.cs2.toReal / (W_INT : ℝ) - Real.cos c.phi5| ≤ 1 / (W_INT : ℝ)
  sn2_err : |P.sn2.toReal / (W_INT : ℝ) - Real.sin c.phi5| ≤ 1 / (W_INT : ℝ)
  cs3_err : |P.cs3.toReal / (W_INT : ℝ) - Real.cos c.phi7| ≤ 1 / (W_INT : ℝ)
  sn3_err : |P.sn3.toReal / (W_INT : ℝ) - Real.sin c.phi7| ≤ 1 / (W_INT : ℝ)
  cs2_mag : P.cs2.mag ≤ W_INT
  sn2_mag : P.sn2.mag ≤ W_INT
  cs3_mag : P.cs3.mag ≤ W_INT
  sn3_mag : P.sn3.mag ≤ W_INT
  d0_le : |δ 0| ≤ (P.h0 : ℝ) / (W_INT : ℝ)
  d1_le : |δ 1| ≤ (P.h1 : ℝ) / (W_INT : ℝ)
  d2_le : |δ 2| ≤ (P.h2 : ℝ) / (W_INT : ℝ)
  d3_le : |δ 3| ≤ (P.h3 : ℝ) / (W_INT : ℝ)
  d4_le : |δ 4| ≤ (P.h4 : ℝ) / (W_INT : ℝ)
  d5_le : |δ 5| ≤ (P.h5 : ℝ) / (W_INT : ℝ)
  d6_le : |δ 6| ≤ (P.h6 : ℝ) / (W_INT : ℝ)
  d7_le : |δ 7| ≤ (P.h7 : ℝ) / (W_INT : ℝ)
  h4_eq : P.h4 = P.hphi2
  h7_eq : P.h7 = P.hphi3
  hxy1_ge : ‖(⟨δ 0, δ 1⟩ : ℂ)‖ ≤ (P.hxy1 : ℝ) / (W_INT : ℝ)
  hxy2_ge : ‖(⟨δ 2, δ 3⟩ : ℂ)‖ ≤ (P.hxy2 : ℝ) / (W_INT : ℝ)
  hxy3_ge : ‖(⟨δ 5, δ 6⟩ : ℂ)‖ ≤ (P.hxy3 : ℝ) / (W_INT : ℝ)
  hxy1_le : P.hxy1 ≤ W_INT / 2
  hxy2_le : P.hxy2 ≤ W_INT / 2
  hxy3_le : P.hxy3 ≤ W_INT / 2
  hphi2_le : P.hphi2 ≤ 2 * W_INT
  hphi3_le : P.hphi3 ≤ 2 * W_INT
  t3_seg_norm : ∀ s ∈ Icc (0 : ℝ) 1, ‖c.t3 + (s : ℂ) * ⟨δ 0, δ 1⟩‖ ≤ 3 / 8
  t5_seg_norm : ∀ s ∈ Icc (0 : ℝ) 1, ‖c.t5 + (s : ℂ) * ⟨δ 2, δ 3⟩‖ ≤ 3 / 8
  t7_seg_norm : ∀ s ∈ Icc (0 : ℝ) 1, ‖c.t7 + (s : ℂ) * ⟨δ 5, δ 6⟩‖ ≤ 3 / 8

private lemma fromBiased_mul_lift_div_W (n : Nat) :
    (sMulNat (fromBiased n) LIFT).toReal / (W_INT : ℝ) = boxCoord n := by
  have hW : (W_INT : ℝ) = (LIFT : ℝ) * (S_INT : ℝ) := by unfold W_INT LIFT S_INT; norm_num
  have hL : (LIFT : ℝ) ≠ 0 := by unfold LIFT; norm_num
  rw [SInt.toReal_sMulNat, SInt.toReal, SInt.toInt_fromBiased, hW, boxCoord]
  push_cast; field_simp [hL]

private lemma fromBiased_mag_le {n : Nat} (h1 : 786432 ≤ n) (h2 : n ≤ 1310720) :
    (sMulNat (fromBiased n) LIFT).mag ≤ W_INT / 4 := by
  have hB : BOX_BIAS = 1048576 := rfl
  have hL : LIFT = 64 := rfl
  have hW : W_INT = 67108864 := rfl
  unfold sMulNat fromBiased
  by_cases h : BOX_BIAS ≤ n
  · have hb : Nat.ble BOX_BIAS n = true := natBle_true.mpr h
    simp only [hb, ↓reduceIte, natSub_eq, natMul_eq]; rw [hB, hL, hW]; omega
  · have hb : Nat.ble BOX_BIAS n = false := natBle_false.mpr (by omega)
    simp only [hb, Bool.false_eq_true, ↓reduceIte, natSub_eq, natMul_eq]; rw [hB, hL, hW]; omega

private lemma diff_le_half_W {l h : Nat} {x : ℝ} (hlh : l ≤ h) (heven : (h - l) % 2 = 0)
    (hx0 : boxCoord l ≤ x) (hx1 : x ≤ boxCoord h) :
    |x - boxCoord ((l + h) / 2)| ≤ (((h - l) / 2 * LIFT : Nat) : ℝ) / (W_INT : ℝ) := by
  have hS : (0 : ℝ) < (S_INT : ℝ) := by unfold S_INT; norm_num
  have hW : (W_INT : ℝ) = (LIFT : ℝ) * (S_INT : ℝ) := by unfold W_INT LIFT S_INT; norm_num
  have hL : (LIFT : ℝ) ≠ 0 := by unfold LIFT; norm_num
  set m := (l + h) / 2
  set d := (h - l) / 2
  have hm1 : l + d = m ∧ m + d = h := by omega
  have hrhs : ((d * LIFT : Nat) : ℝ) / (W_INT : ℝ) = (d : ℝ) / (S_INT : ℝ) := by
    rw [Nat.cast_mul, hW]; field_simp [hL]
  rw [hrhs, abs_le]
  have h1r : (l : ℝ) + (d : ℝ) = (m : ℝ) := by exact_mod_cast hm1.1
  have h2r : (m : ℝ) + (d : ℝ) = (h : ℝ) := by exact_mod_cast hm1.2
  have hlo : boxCoord m - (d : ℝ) / (S_INT : ℝ) = boxCoord l := by
    unfold boxCoord; rw [← sub_div]; congr 1; linarith
  have hhi : boxCoord m + (d : ℝ) / (S_INT : ℝ) = boxCoord h := by
    unfold boxCoord; rw [← add_div]; congr 1; linarith
  constructor <;> linarith

private lemma norm_le_three_eighths_of_box {lx hx ly hy : Nat} {t : ℂ}
    (hlx : 786432 ≤ lx) (hhx : hx ≤ 1310720) (hly : 786432 ≤ ly) (hhy : hy ≤ 1310720)
    (hx0 : boxCoord lx ≤ t.re) (hx1 : t.re ≤ boxCoord hx)
    (hy0 : boxCoord ly ≤ t.im) (hy1 : t.im ≤ boxCoord hy) :
    ‖t‖ ≤ 3 / 8 := by
  have hS : (S_INT : ℝ) = 1048576 := by unfold S_INT; norm_num
  have hB : (BOX_BIAS : ℝ) = 1048576 := by unfold BOX_BIAS; norm_num
  have hlo_x : (-1 / 4 : ℝ) ≤ boxCoord lx := by
    unfold boxCoord; rw [hS, hB]
    have : (786432 : ℝ) ≤ (lx : ℝ) := by exact_mod_cast hlx
    linarith
  have hhi_x : boxCoord hx ≤ 1 / 4 := by
    unfold boxCoord; rw [hS, hB]
    have : (hx : ℝ) ≤ 1310720 := by exact_mod_cast hhx
    linarith
  have hlo_y : (-1 / 4 : ℝ) ≤ boxCoord ly := by
    unfold boxCoord; rw [hS, hB]
    have : (786432 : ℝ) ≤ (ly : ℝ) := by exact_mod_cast hly
    linarith
  have hhi_y : boxCoord hy ≤ 1 / 4 := by
    unfold boxCoord; rw [hS, hB]
    have : (hy : ℝ) ≤ 1310720 := by exact_mod_cast hhy
    linarith
  have hsq : ‖t‖ ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith only [hx0, hx1, hy0, hy1, hlo_x, hhi_x, hlo_y, hhi_y]
  nlinarith only [hsq, norm_nonneg t]

private lemma weierstrass_approx {c : Nat} (hc0 : BOX_BIAS ≤ c) (hc1 : c ≤ BOX_BIAS + S_INT) :
    let cu := c - BOX_BIAS
    let den := S2_INT + cu * cu
    let cs := Nat.div (W_INT * (S2_INT - cu * cu)) den
    let sn := Nat.div (W_INT * (2 * (S_INT * cu))) den
    let φ := 2 * Real.arctan (boxCoord c)
    |(cs : ℝ) / (W_INT : ℝ) - Real.cos φ| ≤ 1 / (W_INT : ℝ) ∧
    |(sn : ℝ) / (W_INT : ℝ) - Real.sin φ| ≤ 1 / (W_INT : ℝ) ∧
    cs ≤ W_INT ∧ sn ≤ W_INT := by
  have hS_pos : (0 : ℝ) < (S_INT : ℝ) := by unfold S_INT; norm_num
  have hW_pos : (0 : ℝ) < (W_INT : ℝ) := by unfold W_INT; norm_num
  have hS_val : S_INT = 1048576 := rfl
  have hS2_val : S2_INT = 1099511627776 := rfl
  set cu := c - BOX_BIAS
  have hcu_le : cu ≤ S_INT := by omega
  have hcu_sq : cu * cu ≤ S2_INT := by
    have : S2_INT = S_INT * S_INT := rfl
    rw [this]; exact Nat.mul_le_mul hcu_le hcu_le
  set den := S2_INT + cu * cu
  have hden_pos : 0 < den := by unfold den; omega
  have hden_r : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
  have hu_eq : boxCoord c = (cu : ℝ) / (S_INT : ℝ) := by
    unfold boxCoord; congr 1; rw [Nat.cast_sub hc0]
  have hS2_r : (S2_INT : ℝ) = (S_INT : ℝ) ^ 2 := by unfold S2_INT S_INT; norm_num
  have hden_eq : (den : ℝ) = (S_INT : ℝ) ^ 2 + (cu : ℝ) ^ 2 := by
    dsimp only [den]; rw [Nat.cast_add, Nat.cast_mul, hS2_r]; ring
  have hnum_cos : ((S2_INT - cu * cu : Nat) : ℝ) = (S_INT : ℝ) ^ 2 - (cu : ℝ) ^ 2 := by
    rw [Nat.cast_sub hcu_sq, Nat.cast_mul, hS2_r]; ring
  have hnum_sin : ((2 * (S_INT * cu) : Nat) : ℝ) = 2 * (S_INT : ℝ) * (cu : ℝ) := by
    push_cast; ring
  have hcos_eq : Real.cos (2 * Real.arctan (boxCoord c)) =
      ((S2_INT - cu * cu : Nat) : ℝ) / (den : ℝ) := by
    rw [weierstrass_cos, hu_eq, hnum_cos, hden_eq]
    have hS2_ne : (S_INT : ℝ) ^ 2 ≠ 0 := by positivity
    rw [div_pow, one_sub_div hS2_ne, one_add_div hS2_ne, div_div_div_cancel_right₀ hS2_ne]
  have hsin_eq : Real.sin (2 * Real.arctan (boxCoord c)) =
      ((2 * (S_INT * cu) : Nat) : ℝ) / (den : ℝ) := by
    rw [weierstrass_sin, hu_eq, hnum_sin, hden_eq]
    have hS2_ne : (S_INT : ℝ) ^ 2 ≠ 0 := by positivity
    rw [div_pow, one_add_div hS2_ne, div_div_eq_mul_div]
    congr 1
    rw [sq, ← mul_assoc, mul_assoc 2, div_mul_cancel₀ _ (ne_of_gt hS_pos)]; ring
  have hdiv_err : ∀ a : Nat, |((a / den : Nat) : ℝ) / (W_INT : ℝ) - (a : ℝ) / ((W_INT : ℝ) * (den : ℝ))| ≤
      1 / (W_INT : ℝ) := by
    intro a
    have hmod : a = den * (a / den) + a % den := (Nat.div_add_mod a den).symm
    have hlt : a % den < den := Nat.mod_lt a hden_pos
    have h1 : (a : ℝ) = (den : ℝ) * ((a / den : Nat) : ℝ) + ((a % den : Nat) : ℝ) := by exact_mod_cast hmod
    have h2 : ((a % den : Nat) : ℝ) < (den : ℝ) := by exact_mod_cast hlt
    have hdiff : ((a / den : Nat) : ℝ) / (W_INT : ℝ) - (a : ℝ) / ((W_INT : ℝ) * (den : ℝ)) =
        -(((a % den : Nat) : ℝ) / ((W_INT : ℝ) * (den : ℝ))) := by
      rw [h1]; field_simp [ne_of_gt hW_pos, ne_of_gt hden_r]; ring
    rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
    have h3 : ((a % den : Nat) : ℝ) / ((W_INT : ℝ) * (den : ℝ)) ≤ (den : ℝ) / ((W_INT : ℝ) * (den : ℝ)) :=
      div_le_div_of_nonneg_right (le_of_lt h2) (by positivity)
    have h4 : (den : ℝ) / ((W_INT : ℝ) * (den : ℝ)) = 1 / (W_INT : ℝ) := by
      field_simp [ne_of_gt hW_pos, ne_of_gt hden_r]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hdiv_err (W_INT * (S2_INT - cu * cu))
    have hsimp : ((W_INT * (S2_INT - cu * cu) : Nat) : ℝ) / ((W_INT : ℝ) * (den : ℝ)) =
        ((S2_INT - cu * cu : Nat) : ℝ) / (den : ℝ) := by
      rw [Nat.cast_mul]; exact mul_div_mul_left _ _ (ne_of_gt hW_pos)
    rw [hcos_eq, ← hsimp]; exact h
  · have h := hdiv_err (W_INT * (2 * (S_INT * cu)))
    have hsimp : ((W_INT * (2 * (S_INT * cu)) : Nat) : ℝ) / ((W_INT : ℝ) * (den : ℝ)) =
        ((2 * (S_INT * cu) : Nat) : ℝ) / (den : ℝ) := by
      rw [Nat.cast_mul]; exact mul_div_mul_left _ _ (ne_of_gt hW_pos)
    rw [hsin_eq, ← hsimp]; exact h
  · exact Nat.div_le_of_le_mul (by
      have : S2_INT - cu * cu ≤ den := by omega
      calc W_INT * (S2_INT - cu * cu) ≤ W_INT * den := Nat.mul_le_mul_left _ this
        _ = den * W_INT := Nat.mul_comm _ _)
  · exact Nat.div_le_of_le_mul (by
      have h2le : 2 * (S_INT * cu) ≤ den := by
        have hS2_nat : S2_INT = S_INT * S_INT := rfl
        have h1 : (2 * (S_INT * cu) : ℤ) ≤ (S_INT : ℤ) * (S_INT : ℤ) + (cu : ℤ) * (cu : ℤ) := by
          nlinarith only [sq_nonneg ((S_INT : ℤ) - (cu : ℤ))]
        have h2 : (den : ℤ) = (S_INT : ℤ) * (S_INT : ℤ) + (cu : ℤ) * (cu : ℤ) := by
          dsimp only [den]; rw [hS2_nat]; push_cast; rfl
        omega
      calc W_INT * (2 * (S_INT * cu)) ≤ W_INT * den := Nat.mul_le_mul_left _ h2le
        _ = den * W_INT := Nat.mul_comm _ _)

private lemma arctan_half_bound {l h : Nat} {u : ℝ} (hl0 : BOX_BIAS ≤ l) (hlh : l ≤ h)
    (heven : (h - l) % 2 = 0) (hu0 : boxCoord l ≤ u) (hu1 : u ≤ boxCoord h) :
    let hu := (h - l) / 2
    let um := l - BOX_BIAS
    let hp := ceilDivPos (2 * (hu * LIFT * S2_INT)) (S2_INT + um * um)
    |2 * Real.arctan u - 2 * Real.arctan (boxCoord ((l + h) / 2))| ≤ (hp : ℝ) / (W_INT : ℝ) := by
  have hS_pos : (0 : ℝ) < (S_INT : ℝ) := by unfold S_INT; norm_num
  have hW_pos : (0 : ℝ) < (W_INT : ℝ) := by unfold W_INT; norm_num
  have hS2_r : (S2_INT : ℝ) = (S_INT : ℝ) ^ 2 := by unfold S2_INT S_INT; norm_num
  have hW_eq : (W_INT : ℝ) = (LIFT : ℝ) * (S_INT : ℝ) := by unfold W_INT LIFT S_INT; norm_num
  set hu := (h - l) / 2
  set um := l - BOX_BIAS
  set m := (l + h) / 2
  have hum_eq : boxCoord l = (um : ℝ) / (S_INT : ℝ) := by
    unfold boxCoord; congr 1; rw [Nat.cast_sub hl0]
  have hl_le_m : l ≤ m := by omega
  have hbm : boxCoord l ≤ boxCoord m := by
    unfold boxCoord; apply div_le_div_of_nonneg_right _ (le_of_lt hS_pos)
    have : (l : ℝ) ≤ (m : ℝ) := by exact_mod_cast hl_le_m
    linarith
  have humin : 0 ≤ boxCoord l := by rw [hum_eq]; positivity
  have hlip := two_arctan_lip humin hu0 hbm
  rw [abs_sub_comm (2 * Real.arctan (boxCoord m)), abs_sub_comm (boxCoord m)] at hlip
  have hdiff : |u - boxCoord m| ≤ (hu : ℝ) / (S_INT : ℝ) := by
    have h1 := diff_le_half_W hlh heven hu0 hu1
    have h2 : ((hu * LIFT : Nat) : ℝ) / (W_INT : ℝ) = (hu : ℝ) / (S_INT : ℝ) := by
      rw [Nat.cast_mul, hW_eq]; field_simp [show (LIFT : ℝ) ≠ 0 by unfold LIFT; norm_num]
    rwa [h2] at h1
  have hden_pos : (0 : ℝ) < 1 + (boxCoord l) ^ 2 := by positivity
  have hden_nat : 0 < S2_INT + um * um := by have : S2_INT = 1099511627776 := rfl; omega
  have hstep1 : |2 * Real.arctan u - 2 * Real.arctan (boxCoord m)| ≤
      2 * ((hu : ℝ) / (S_INT : ℝ)) / (1 + (boxCoord l) ^ 2) := by
    have h1 : 2 / (1 + (boxCoord l) ^ 2) * |u - boxCoord m| ≤ 2 / (1 + (boxCoord l) ^ 2) * ((hu : ℝ) / (S_INT : ℝ)) :=
      mul_le_mul_of_nonneg_left hdiff (by positivity)
    have h2 : 2 / (1 + (boxCoord l) ^ 2) * ((hu : ℝ) / (S_INT : ℝ)) =
        2 * ((hu : ℝ) / (S_INT : ℝ)) / (1 + (boxCoord l) ^ 2) := by ring
    linarith
  have hstep2 : 2 * ((hu : ℝ) / (S_INT : ℝ)) / (1 + (boxCoord l) ^ 2) =
      (((2 * (hu * LIFT * S2_INT) : Nat) : ℝ) / ((S2_INT + um * um : Nat) : ℝ)) / (W_INT : ℝ) := by
    rw [hum_eq, hW_eq]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hS2_r]
    have hne : (S_INT : ℝ) ^ 2 + (um : ℝ) * (um : ℝ) ≠ 0 := by positivity
    field_simp [ne_of_gt hS_pos, show (LIFT : ℝ) ≠ 0 by unfold LIFT; norm_num, hne]
  have hceil : (((2 * (hu * LIFT * S2_INT) : Nat) : ℝ) / ((S2_INT + um * um : Nat) : ℝ)) ≤
      (ceilDivPos (2 * (hu * LIFT * S2_INT)) (S2_INT + um * um) : ℝ) :=
    ceilDivPos_ge (a := 2 * (hu * LIFT * S2_INT)) hden_nat
  calc |2 * Real.arctan u - 2 * Real.arctan (boxCoord m)|
      ≤ (((2 * (hu * LIFT * S2_INT) : Nat) : ℝ) / ((S2_INT + um * um : Nat) : ℝ)) / (W_INT : ℝ) := by
        rw [← hstep2]; exact hstep1
    _ ≤ (ceilDivPos (2 * (hu * LIFT * S2_INT)) (S2_INT + um * um) : ℝ) / (W_INT : ℝ) :=
        div_le_div_of_nonneg_right hceil (le_of_lt hW_pos)

/-- Proves all `PoseBounds` invariants for `mkPose8` on any even-width valid box. -/
theorem mkPose8_bounds {l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 : Nat}
    {p : Param8D}
    (hv : ValidBox l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7)
    (he0 : (h0 - l0) % 2 = 0) (he1 : (h1 - l1) % 2 = 0)
    (he2 : (h2 - l2) % 2 = 0) (he3 : (h3 - l3) % 2 = 0)
    (he4 : (h4 - l4) % 2 = 0) (he5 : (h5 - l5) % 2 = 0)
    (he6 : (h6 - l6) % 2 = 0) (he7 : (h7 - l7) % 2 = 0)
    (hp : InBox l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 p) :
    PoseBounds (mkPose8 l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7)
      (boxCenter l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7)
      (disp8 (boxCenter l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7) p) := by
  have hW_pos : (0 : ℝ) < (W_INT : ℝ) := by unfold W_INT; norm_num
  have hS_val : S_INT = 1048576 := rfl
  have hB_val : BOX_BIAS = 1048576 := rfl
  have hL_val : LIFT = 64 := rfl
  have hW_val : W_INT = 67108864 := rfl
  rcases hv with ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7,
                  hb0l, hb0h, hb1l, hb1h, hb2l, hb2h, hb3l, hb3h,
                  hb4l, hb4h, hb5l, hb5h, hb6l, hb6h, hb7l, hb7h⟩
  set P := mkPose8 l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7
  set c := boxCenter l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7
  set δ := disp8 c p
  have htx1_eq : P.tx1.toReal / (W_INT : ℝ) = c.x3 := by
    simpa [P, mkPose8, c, boxCenter, natAdd_eq, natDiv_eq] using fromBiased_mul_lift_div_W ((l0 + h0) / 2)
  have hty1_eq : P.ty1.toReal / (W_INT : ℝ) = c.y3 := by
    simpa [P, mkPose8, c, boxCenter, natAdd_eq, natDiv_eq] using fromBiased_mul_lift_div_W ((l1 + h1) / 2)
  have htx2_eq : P.tx2.toReal / (W_INT : ℝ) = c.x5 := by
    simpa [P, mkPose8, c, boxCenter, natAdd_eq, natDiv_eq] using fromBiased_mul_lift_div_W ((l2 + h2) / 2)
  have hty2_eq : P.ty2.toReal / (W_INT : ℝ) = c.y5 := by
    simpa [P, mkPose8, c, boxCenter, natAdd_eq, natDiv_eq] using fromBiased_mul_lift_div_W ((l3 + h3) / 2)
  have htx3_eq : P.tx3.toReal / (W_INT : ℝ) = c.x7 := by
    simpa [P, mkPose8, c, boxCenter, natAdd_eq, natDiv_eq] using fromBiased_mul_lift_div_W ((l5 + h5) / 2)
  have hty3_eq : P.ty3.toReal / (W_INT : ℝ) = c.y7 := by
    simpa [P, mkPose8, c, boxCenter, natAdd_eq, natDiv_eq] using fromBiased_mul_lift_div_W ((l6 + h6) / 2)
  have htx1_m : P.tx1.mag ≤ W_INT / 4 := by
    simpa [P, mkPose8, natAdd_eq, natDiv_eq] using fromBiased_mag_le (n := (l0 + h0) / 2) (by omega) (by omega)
  have hty1_m : P.ty1.mag ≤ W_INT / 4 := by
    simpa [P, mkPose8, natAdd_eq, natDiv_eq] using fromBiased_mag_le (n := (l1 + h1) / 2) (by omega) (by omega)
  have htx2_m : P.tx2.mag ≤ W_INT / 4 := by
    simpa [P, mkPose8, natAdd_eq, natDiv_eq] using fromBiased_mag_le (n := (l2 + h2) / 2) (by omega) (by omega)
  have hty2_m : P.ty2.mag ≤ W_INT / 4 := by
    simpa [P, mkPose8, natAdd_eq, natDiv_eq] using fromBiased_mag_le (n := (l3 + h3) / 2) (by omega) (by omega)
  have htx3_m : P.tx3.mag ≤ W_INT / 4 := by
    simpa [P, mkPose8, natAdd_eq, natDiv_eq] using fromBiased_mag_le (n := (l5 + h5) / 2) (by omega) (by omega)
  have hty3_m : P.ty3.mag ≤ W_INT / 4 := by
    simpa [P, mkPose8, natAdd_eq, natDiv_eq] using fromBiased_mag_le (n := (l6 + h6) / 2) (by omega) (by omega)
  have hnormUb_le : ∀ x y B : Nat, x ≤ B → y ≤ B → normUb x y ≤ 2 * B := by
    intro x y B hx hy; unfold normUb
    by_cases h : y ≤ x <;> simp only [natBle_true, natAdd_eq, natMul_eq, natDiv_eq] <;> split <;> omega
  have htn_ge : ∀ (tx ty : SInt) (t : ℂ),
      tx.toReal / (W_INT : ℝ) = t.re → ty.toReal / (W_INT : ℝ) = t.im →
      ‖t‖ ≤ (normUb tx.mag ty.mag : ℝ) / (W_INT : ℝ) := by
    intro tx ty t hre him
    have h1 : ‖((W_INT : ℝ) : ℂ) * t‖ ≤ (normUb tx.mag ty.mag : ℝ) := by
      apply norm_le_normUb
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
                   ← hre, mul_div_cancel₀ _ (ne_of_gt hW_pos), SInt.abs_toReal, le_refl]
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
                   ← him, mul_div_cancel₀ _ (ne_of_gt hW_pos), SInt.abs_toReal, le_refl]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hW_pos)] at h1
    exact (le_div_iff₀' hW_pos).mpr h1
  have hw5 := weierstrass_approx (c := (l4 + h4) / 2) (by omega) (by omega)
  have hw7 := weierstrass_approx (c := (l7 + h7) / 2) (by omega) (by omega)
  have hd0 : |δ 0| ≤ (P.h0 : ℝ) / (W_INT : ℝ) := by
    simpa [P, mkPose8, c, boxCenter, δ, disp8, natSub_eq, natAdd_eq, natDiv_eq, natMul_eq] using
      diff_le_half_W hl0 he0 hp.1 hp.2.1
  have hd1 : |δ 1| ≤ (P.h1 : ℝ) / (W_INT : ℝ) := by
    simpa [P, mkPose8, c, boxCenter, δ, disp8, natSub_eq, natAdd_eq, natDiv_eq, natMul_eq] using
      diff_le_half_W hl1 he1 hp.2.2.1 hp.2.2.2.1
  have hd2 : |δ 2| ≤ (P.h2 : ℝ) / (W_INT : ℝ) := by
    simpa [P, mkPose8, c, boxCenter, δ, disp8, natSub_eq, natAdd_eq, natDiv_eq, natMul_eq] using
      diff_le_half_W hl2 he2 hp.2.2.2.2.1 hp.2.2.2.2.2.1
  have hd3 : |δ 3| ≤ (P.h3 : ℝ) / (W_INT : ℝ) := by
    simpa [P, mkPose8, c, boxCenter, δ, disp8, natSub_eq, natAdd_eq, natDiv_eq, natMul_eq] using
      diff_le_half_W hl3 he3 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1
  have hd4 : |δ 4| ≤ (P.h4 : ℝ) / (W_INT : ℝ) := by
    have h := arctan_half_bound (by omega) hl4 he4 hp.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1
    simpa [P, mkPose8, c, boxCenter, δ, disp8, Param8D.phi5, natSub_eq, natAdd_eq, natDiv_eq, natMul_eq] using h
  have hd5 : |δ 5| ≤ (P.h5 : ℝ) / (W_INT : ℝ) := by
    simpa [P, mkPose8, c, boxCenter, δ, disp8, natSub_eq, natAdd_eq, natDiv_eq, natMul_eq] using
      diff_le_half_W hl5 he5 hp.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.1
  have hd6 : |δ 6| ≤ (P.h6 : ℝ) / (W_INT : ℝ) := by
    simpa [P, mkPose8, c, boxCenter, δ, disp8, natSub_eq, natAdd_eq, natDiv_eq, natMul_eq] using
      diff_le_half_W hl6 he6 hp.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd7 : |δ 7| ≤ (P.h7 : ℝ) / (W_INT : ℝ) := by
    have h := arctan_half_bound (by omega) hl7 he7 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    simpa [P, mkPose8, c, boxCenter, δ, disp8, Param8D.phi7, natSub_eq, natAdd_eq, natDiv_eq, natMul_eq] using h
  have hxy_ge : ∀ (dx dy : ℝ) (hx hy : Nat),
      |dx| ≤ (hx : ℝ) / (W_INT : ℝ) → |dy| ≤ (hy : ℝ) / (W_INT : ℝ) →
      ‖(⟨dx, dy⟩ : ℂ)‖ ≤ (normUb hx hy : ℝ) / (W_INT : ℝ) := by
    intro dx dy hx hy hdx hdy
    have h1 : ‖((W_INT : ℝ) : ℂ) * ⟨dx, dy⟩‖ ≤ (normUb hx hy : ℝ) := by
      apply norm_le_normUb
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
                   abs_mul, abs_of_pos hW_pos]
        exact (le_div_iff₀' hW_pos).mp hdx
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
                   abs_mul, abs_of_pos hW_pos]
        exact (le_div_iff₀' hW_pos).mp hdy
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hW_pos)] at h1
    exact (le_div_iff₀' hW_pos).mpr h1
  have hphi_le : ∀ (l h : Nat), 1048576 ≤ l → l ≤ h → h ≤ 2097152 →
      ceilDivPos (Nat.mul 2 (Nat.mul (Nat.mul (Nat.div (Nat.sub h l) 2) LIFT) S2_INT))
        (Nat.add S2_INT (Nat.mul (Nat.sub l BOX_BIAS) (Nat.sub l BOX_BIAS))) ≤ 2 * W_INT := by
    intro l h hlb hlh hhb
    have hS2 : S2_INT = 1099511627776 := rfl
    unfold ceilDivPos
    simp only [natSub_eq, natAdd_eq, natMul_eq, natDiv_eq]
    by_cases hz : 2 * ((h - l) / 2 * LIFT * S2_INT) = 0
    · simp [natBeq_true.mpr hz]
    · simp only [natBeq_false.mpr hz, Bool.false_eq_true, ↓reduceIte]
      have hden_ge : S2_INT ≤ S2_INT + (l - BOX_BIAS) * (l - BOX_BIAS) := Nat.le_add_right _ _
      have hnum_le : 2 * ((h - l) / 2 * LIFT * S2_INT) ≤ W_INT * S2_INT := by
        have h1 : 2 * ((h - l) / 2 * LIFT) ≤ W_INT := by
          have : h - l ≤ 1048576 := by omega
          have : (h - l) / 2 ≤ 524288 := by omega
          rw [hL_val, hW_val]; omega
        calc 2 * ((h - l) / 2 * LIFT * S2_INT)
            = (2 * ((h - l) / 2 * LIFT)) * S2_INT := by ring
          _ ≤ W_INT * S2_INT := Nat.mul_le_mul_right _ h1
      have hden_pos : 0 < S2_INT + (l - BOX_BIAS) * (l - BOX_BIAS) := by omega
      apply Nat.div_le_of_le_mul
      have hW_S2 : W_INT * S2_INT ≤ W_INT * (S2_INT + (l - BOX_BIAS) * (l - BOX_BIAS)) :=
        Nat.mul_le_mul_left _ hden_ge
      have h2W : W_INT * (S2_INT + (l - BOX_BIAS) * (l - BOX_BIAS)) +
          (S2_INT + (l - BOX_BIAS) * (l - BOX_BIAS)) ≤
          (S2_INT + (l - BOX_BIAS) * (l - BOX_BIAS)) * (2 * W_INT) := by
        have : 1 ≤ W_INT := by omega
        nlinarith only [this]
      omega
  have hseg : ∀ (lx hx ly hy : Nat) (tc tp : ℂ),
      786432 ≤ lx → hx ≤ 1310720 → 786432 ≤ ly → hy ≤ 1310720 →
      boxCoord lx ≤ tc.re → tc.re ≤ boxCoord hx → boxCoord ly ≤ tc.im → tc.im ≤ boxCoord hy →
      boxCoord lx ≤ tp.re → tp.re ≤ boxCoord hx → boxCoord ly ≤ tp.im → tp.im ≤ boxCoord hy →
      ∀ s ∈ Icc (0 : ℝ) 1, ‖tc + (s : ℂ) * (tp - tc)‖ ≤ 3 / 8 := by
    intro lx hx ly hy tc tp h1 h2 h3 h4 hcr0 hcr1 hci0 hci1 hpr0 hpr1 hpi0 hpi1 s ⟨hs0, hs1⟩
    have htc := norm_le_three_eighths_of_box h1 h2 h3 h4 hcr0 hcr1 hci0 hci1
    have htp := norm_le_three_eighths_of_box h1 h2 h3 h4 hpr0 hpr1 hpi0 hpi1
    have hcomb : tc + (s : ℂ) * (tp - tc) = ((1 - s : ℝ) : ℂ) * tc + (s : ℂ) * tp := by push_cast; ring
    rw [hcomb]
    calc ‖((1 - s : ℝ) : ℂ) * tc + (s : ℂ) * tp‖
        ≤ ‖((1 - s : ℝ) : ℂ) * tc‖ + ‖(s : ℂ) * tp‖ := norm_add_le _ _
      _ = (1 - s) * ‖tc‖ + s * ‖tp‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0]
      _ ≤ (1 - s) * (3 / 8) + s * (3 / 8) := by nlinarith only [htc, htp, hs0, hs1]
      _ = 3 / 8 := by ring
  have hd_half_le : ∀ (l h : Nat), 786432 ≤ l → h ≤ 1310720 →
      Nat.mul (Nat.div (Nat.sub h l) 2) LIFT ≤ W_INT / 4 := by
    intro l h _ _; simp only [natSub_eq, natDiv_eq, natMul_eq]; rw [hL_val, hW_val]; omega
  have h2W4 : 2 * (W_INT / 4) ≤ W_INT / 2 := by rw [hW_val]
  have hmid_box : ∀ {l h : Nat}, l ≤ h → boxCoord l ≤ boxCoord ((l + h) / 2) ∧ boxCoord ((l + h) / 2) ≤ boxCoord h := by
    intro l h hlh
    have hS_pos : (0 : ℝ) < (S_INT : ℝ) := by unfold S_INT; norm_num
    constructor <;> (unfold boxCoord; apply div_le_div_of_nonneg_right _ (le_of_lt hS_pos))
    · have : (l : ℝ) ≤ (((l + h) / 2 : Nat) : ℝ) := by exact_mod_cast (show l ≤ (l + h) / 2 by omega)
      linarith
    · have : (((l + h) / 2 : Nat) : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show (l + h) / 2 ≤ h by omega)
      linarith
  refine
    { tx1_eq := htx1_eq, ty1_eq := hty1_eq, tx2_eq := htx2_eq, ty2_eq := hty2_eq,
      tx3_eq := htx3_eq, ty3_eq := hty3_eq,
      tn2_ge := htn_ge P.tx2 P.ty2 c.t5 htx2_eq hty2_eq,
      tn3_ge := htn_ge P.tx3 P.ty3 c.t7 htx3_eq hty3_eq,
      tx1_mag := htx1_m, ty1_mag := hty1_m, tx2_mag := htx2_m, ty2_mag := hty2_m,
      tx3_mag := htx3_m, ty3_mag := hty3_m,
      tn2_le := by
        have h1 := hnormUb_le P.tx2.mag P.ty2.mag (W_INT / 4) htx2_m hty2_m
        change normUb P.tx2.mag P.ty2.mag ≤ W_INT / 2; omega,
      tn3_le := by
        have h1 := hnormUb_le P.tx3.mag P.ty3.mag (W_INT / 4) htx3_m hty3_m
        change normUb P.tx3.mag P.ty3.mag ≤ W_INT / 2; omega,
      cs2_err := by
        have h := hw5.1
        have heq : P.cs2.toReal = ((Nat.div (W_INT * (S2_INT - ((l4 + h4) / 2 - BOX_BIAS) * ((l4 + h4) / 2 - BOX_BIAS)))
            (S2_INT + ((l4 + h4) / 2 - BOX_BIAS) * ((l4 + h4) / 2 - BOX_BIAS)) : Nat) : ℝ) := by
          simp only [P, mkPose8, SInt.toReal, SInt.toInt_sPos, Int.cast_natCast, natAdd_eq, natSub_eq, natMul_eq, natDiv_eq]
        rw [heq]; exact h,
      sn2_err := by
        have h := hw5.2.1
        have heq : P.sn2.toReal = ((Nat.div (W_INT * (2 * (S_INT * ((l4 + h4) / 2 - BOX_BIAS))))
            (S2_INT + ((l4 + h4) / 2 - BOX_BIAS) * ((l4 + h4) / 2 - BOX_BIAS)) : Nat) : ℝ) := by
          simp only [P, mkPose8, SInt.toReal, SInt.toInt_sPos, Int.cast_natCast, natAdd_eq, natSub_eq, natMul_eq, natDiv_eq]
        rw [heq]; exact h,
      cs3_err := by
        have h := hw7.1
        have heq : P.cs3.toReal = ((Nat.div (W_INT * (S2_INT - ((l7 + h7) / 2 - BOX_BIAS) * ((l7 + h7) / 2 - BOX_BIAS)))
            (S2_INT + ((l7 + h7) / 2 - BOX_BIAS) * ((l7 + h7) / 2 - BOX_BIAS)) : Nat) : ℝ) := by
          simp only [P, mkPose8, SInt.toReal, SInt.toInt_sPos, Int.cast_natCast, natAdd_eq, natSub_eq, natMul_eq, natDiv_eq]
        rw [heq]; exact h,
      sn3_err := by
        have h := hw7.2.1
        have heq : P.sn3.toReal = ((Nat.div (W_INT * (2 * (S_INT * ((l7 + h7) / 2 - BOX_BIAS))))
            (S2_INT + ((l7 + h7) / 2 - BOX_BIAS) * ((l7 + h7) / 2 - BOX_BIAS)) : Nat) : ℝ) := by
          simp only [P, mkPose8, SInt.toReal, SInt.toInt_sPos, Int.cast_natCast, natAdd_eq, natSub_eq, natMul_eq, natDiv_eq]
        rw [heq]; exact h,
      cs2_mag := by simpa [P, mkPose8, sPos, natAdd_eq, natSub_eq, natMul_eq, natDiv_eq] using hw5.2.2.1,
      sn2_mag := by simpa [P, mkPose8, sPos, natAdd_eq, natSub_eq, natMul_eq, natDiv_eq] using hw5.2.2.2,
      cs3_mag := by simpa [P, mkPose8, sPos, natAdd_eq, natSub_eq, natMul_eq, natDiv_eq] using hw7.2.2.1,
      sn3_mag := by simpa [P, mkPose8, sPos, natAdd_eq, natSub_eq, natMul_eq, natDiv_eq] using hw7.2.2.2,
      d0_le := hd0, d1_le := hd1, d2_le := hd2, d3_le := hd3,
      d4_le := hd4, d5_le := hd5, d6_le := hd6, d7_le := hd7,
      h4_eq := rfl, h7_eq := rfl,
      hxy1_ge := hxy_ge (δ 0) (δ 1) P.h0 P.h1 hd0 hd1,
      hxy2_ge := hxy_ge (δ 2) (δ 3) P.h2 P.h3 hd2 hd3,
      hxy3_ge := hxy_ge (δ 5) (δ 6) P.h5 P.h6 hd5 hd6,
      hxy1_le := le_trans (hnormUb_le _ _ (W_INT / 4) (hd_half_le l0 h0 hb0l hb0h) (hd_half_le l1 h1 hb1l hb1h)) h2W4,
      hxy2_le := le_trans (hnormUb_le _ _ (W_INT / 4) (hd_half_le l2 h2 hb2l hb2h) (hd_half_le l3 h3 hb3l hb3h)) h2W4,
      hxy3_le := le_trans (hnormUb_le _ _ (W_INT / 4) (hd_half_le l5 h5 hb5l hb5h) (hd_half_le l6 h6 hb6l hb6h)) h2W4,
      hphi2_le := hphi_le l4 h4 hb4l hl4 hb4h,
      hphi3_le := hphi_le l7 h7 hb7l hl7 hb7h,
      t3_seg_norm := by
        have h := hseg l0 h0 l1 h1 c.t3 p.t3 hb0l hb0h hb1l hb1h
          (hmid_box hl0).1 (hmid_box hl0).2 (hmid_box hl1).1 (hmid_box hl1).2
          hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
        simpa [show p.t3 - c.t3 = ⟨δ 0, δ 1⟩ from Complex.ext rfl rfl] using h,
      t5_seg_norm := by
        have h := hseg l2 h2 l3 h3 c.t5 p.t5 hb2l hb2h hb3l hb3h
          (hmid_box hl2).1 (hmid_box hl2).2 (hmid_box hl3).1 (hmid_box hl3).2
          hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1
        simpa [show p.t5 - c.t5 = ⟨δ 2, δ 3⟩ from Complex.ext rfl rfl] using h,
      t7_seg_norm := by
        have h := hseg l5 h5 l6 h6 c.t7 p.t7 hb5l hb5h hb6l hb6h
          (hmid_box hl5).1 (hmid_box hl5).2 (hmid_box hl6).1 (hmid_box hl6).2
          hp.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.1
          hp.2.2.2.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        simpa [show p.t7 - c.t7 = ⟨δ 5, δ 6⟩ from Complex.ext rfl rfl] using h }

/-- Any complex vector with `‖z‖ ≤ 1` satisfies `|z.re| + |z.im| ≤ 3 / 2` (since `√2 < 3/2`). -/
lemma abs_re_add_im_le_three_halves {z : ℂ} (hz : ‖z‖ ≤ 1) : |z.re| + |z.im| ≤ 3 / 2 := by
  have hsq : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h1 : ‖z‖ ^ 2 ≤ 1 := by nlinarith only [hz, norm_nonneg z]
    rw [Complex.sq_norm, Complex.normSq_apply] at h1; linarith
  have h2 : (|z.re| + |z.im|) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
    have ha : |z.re| ^ 2 = z.re ^ 2 := sq_abs _
    have hb : |z.im| ^ 2 = z.im ^ 2 := sq_abs _
    nlinarith only [hsq, ha, hb, sq_nonneg (|z.re| - |z.im|)]
  nlinarith only [h2, abs_nonneg z.re, abs_nonneg z.im]

/-- Exact `EPS_ROT = 5` approximation lemma for `rotVec P b vx vy`. -/
lemma rotVec_approx {P : Pose8} {c : Param8D} {δ : Fin 8 → ℝ} (hP : PoseBounds P c δ)
    (b : BodyId) (vx vy : SInt)
    (hv : ‖(⟨vx.toReal / (S_INT : ℝ), vy.toReal / (S_INT : ℝ)⟩ : ℂ)‖ ≤ 1) :
    let (rx, ry) := rotVec P b vx vy
    let v : ℂ := ⟨vx.toReal / (S_INT : ℝ), vy.toReal / (S_INT : ℝ)⟩
    let φ : ℝ := match b with | .b5 => c.phi5 | .b7 => c.phi7 | _ => 0
    let eps : Nat := match b with | .b5 | .b7 => EPS_ROT | _ => 0
    |rx.toReal / (W_INT : ℝ) - (unitVec φ * v).re| ≤ (eps : ℝ) / (W_INT : ℝ) ∧
    |ry.toReal / (W_INT : ℝ) - (unitVec φ * v).im| ≤ (eps : ℝ) / (W_INT : ℝ) ∧
    ‖(⟨rx.toReal / (W_INT : ℝ), ry.toReal / (W_INT : ℝ)⟩ : ℂ) - unitVec φ * v‖ ≤ (eps : ℝ) / (W_INT : ℝ) := by
  have hS_pos : (0 : ℝ) < (S_INT : ℝ) := by unfold S_INT; norm_num
  have hW_pos : (0 : ℝ) < (W_INT : ℝ) := by unfold W_INT; norm_num
  have hW_eq : (W_INT : ℝ) = (LIFT : ℝ) * (S_INT : ℝ) := by unfold W_INT LIFT S_INT; norm_num
  have hL_ne : (LIFT : ℝ) ≠ 0 := by unfold LIFT; norm_num
  have hS_nat : 0 < S_INT := by unfold S_INT; norm_num
  have hrot_gen : ∀ (cs sn : SInt) (φ : ℝ),
      |cs.toReal / (W_INT : ℝ) - Real.cos φ| ≤ 1 / (W_INT : ℝ) →
      |sn.toReal / (W_INT : ℝ) - Real.sin φ| ≤ 1 / (W_INT : ℝ) →
      let rx := sDivPos (sSub (sMul cs vx) (sMul sn vy)) S_INT
      let ry := sDivPos (sAdd (sMul sn vx) (sMul cs vy)) S_INT
      let v : ℂ := ⟨vx.toReal / (S_INT : ℝ), vy.toReal / (S_INT : ℝ)⟩
      |rx.toReal / (W_INT : ℝ) - (unitVec φ * v).re| ≤ (5 : ℝ) / (2 * (W_INT : ℝ)) ∧
      |ry.toReal / (W_INT : ℝ) - (unitVec φ * v).im| ≤ (5 : ℝ) / (2 * (W_INT : ℝ)) := by
    intro cs sn φ hcs hsn
    set v : ℂ := ⟨vx.toReal / (S_INT : ℝ), vy.toReal / (S_INT : ℝ)⟩
    have hv15 : |v.re| + |v.im| ≤ 3 / 2 := abs_re_add_im_le_three_halves hv
    have hre_u : (unitVec φ * v).re = Real.cos φ * v.re - Real.sin φ * v.im := by
      simp [unitVec, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re, v]
    have him_u : (unitVec φ * v).im = Real.sin φ * v.re + Real.cos φ * v.im := by
      simp [unitVec, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re, v]; ring
    have hdiv_r : ∀ a : SInt, |(sDivPos a S_INT).toReal / (W_INT : ℝ) - a.toReal / ((W_INT : ℝ) * (S_INT : ℝ))| ≤
        1 / (W_INT : ℝ) := by
      intro a
      have he : |(sDivPos a S_INT).toReal - a.toReal / (S_INT : ℝ)| < 1 := SInt.sDivPos_err a hS_nat
      have h2 : (sDivPos a S_INT).toReal / (W_INT : ℝ) - a.toReal / ((W_INT : ℝ) * (S_INT : ℝ)) =
          ((sDivPos a S_INT).toReal - a.toReal / (S_INT : ℝ)) / (W_INT : ℝ) := by
        field_simp [ne_of_gt hW_pos, ne_of_gt hS_pos]
      rw [h2, abs_div, abs_of_pos hW_pos]
      exact div_le_div_of_nonneg_right (le_of_lt he) (le_of_lt hW_pos)
    constructor
    · have h1 := hdiv_r (sSub (sMul cs vx) (sMul sn vy))
      have h2 : (sSub (sMul cs vx) (sMul sn vy)).toReal / ((W_INT : ℝ) * (S_INT : ℝ)) - (unitVec φ * v).re =
          (cs.toReal / (W_INT : ℝ) - Real.cos φ) * v.re - (sn.toReal / (W_INT : ℝ) - Real.sin φ) * v.im := by
        rw [hre_u, SInt.toReal_sSub, SInt.toReal_sMul, SInt.toReal_sMul]; simp only [v]; ring
      have h3 : |(sSub (sMul cs vx) (sMul sn vy)).toReal / ((W_INT : ℝ) * (S_INT : ℝ)) - (unitVec φ * v).re| ≤
          (3 / 2 : ℝ) / (W_INT : ℝ) := by
        rw [h2]
        calc |(cs.toReal / (W_INT : ℝ) - Real.cos φ) * v.re - (sn.toReal / (W_INT : ℝ) - Real.sin φ) * v.im|
            ≤ |(cs.toReal / (W_INT : ℝ) - Real.cos φ) * v.re| + |(sn.toReal / (W_INT : ℝ) - Real.sin φ) * v.im| :=
              abs_sub _ _
          _ = |cs.toReal / (W_INT : ℝ) - Real.cos φ| * |v.re| + |sn.toReal / (W_INT : ℝ) - Real.sin φ| * |v.im| := by
              rw [abs_mul, abs_mul]
          _ ≤ (1 / (W_INT : ℝ)) * |v.re| + (1 / (W_INT : ℝ)) * |v.im| :=
              add_le_add (mul_le_mul_of_nonneg_right hcs (abs_nonneg _))
                         (mul_le_mul_of_nonneg_right hsn (abs_nonneg _))
          _ = (|v.re| + |v.im|) / (W_INT : ℝ) := by ring
          _ ≤ (3 / 2 : ℝ) / (W_INT : ℝ) := div_le_div_of_nonneg_right hv15 (le_of_lt hW_pos)
      have htri : |(sDivPos (sSub (sMul cs vx) (sMul sn vy)) S_INT).toReal / (W_INT : ℝ) - (unitVec φ * v).re| ≤
          |(sDivPos (sSub (sMul cs vx) (sMul sn vy)) S_INT).toReal / (W_INT : ℝ) -
            (sSub (sMul cs vx) (sMul sn vy)).toReal / ((W_INT : ℝ) * (S_INT : ℝ))| +
          |(sSub (sMul cs vx) (sMul sn vy)).toReal / ((W_INT : ℝ) * (S_INT : ℝ)) - (unitVec φ * v).re| := by
        have := abs_add_le ((sDivPos (sSub (sMul cs vx) (sMul sn vy)) S_INT).toReal / (W_INT : ℝ) -
            (sSub (sMul cs vx) (sMul sn vy)).toReal / ((W_INT : ℝ) * (S_INT : ℝ)))
          ((sSub (sMul cs vx) (sMul sn vy)).toReal / ((W_INT : ℝ) * (S_INT : ℝ)) - (unitVec φ * v).re)
        simpa [sub_add_sub_cancel] using this
      have : 1 / (W_INT : ℝ) + (3 / 2 : ℝ) / (W_INT : ℝ) = (5 : ℝ) / (2 * (W_INT : ℝ)) := by ring
      linarith
    · have h1 := hdiv_r (sAdd (sMul sn vx) (sMul cs vy))
      have h2 : (sAdd (sMul sn vx) (sMul cs vy)).toReal / ((W_INT : ℝ) * (S_INT : ℝ)) - (unitVec φ * v).im =
          (sn.toReal / (W_INT : ℝ) - Real.sin φ) * v.re + (cs.toReal / (W_INT : ℝ) - Real.cos φ) * v.im := by
        rw [him_u, SInt.toReal_sAdd, SInt.toReal_sMul, SInt.toReal_sMul]; simp only [v]; ring
      have h3 : |(sAdd (sMul sn vx) (sMul cs vy)).toReal / ((W_INT : ℝ) * (S_INT : ℝ)) - (unitVec φ * v).im| ≤
          (3 / 2 : ℝ) / (W_INT : ℝ) := by
        rw [h2]
        calc |(sn.toReal / (W_INT : ℝ) - Real.sin φ) * v.re + (cs.toReal / (W_INT : ℝ) - Real.cos φ) * v.im|
            ≤ |(sn.toReal / (W_INT : ℝ) - Real.sin φ) * v.re| + |(cs.toReal / (W_INT : ℝ) - Real.cos φ) * v.im| :=
              abs_add_le _ _
          _ = |sn.toReal / (W_INT : ℝ) - Real.sin φ| * |v.re| + |cs.toReal / (W_INT : ℝ) - Real.cos φ| * |v.im| := by
              rw [abs_mul, abs_mul]
          _ ≤ (1 / (W_INT : ℝ)) * |v.re| + (1 / (W_INT : ℝ)) * |v.im| :=
              add_le_add (mul_le_mul_of_nonneg_right hsn (abs_nonneg _))
                         (mul_le_mul_of_nonneg_right hcs (abs_nonneg _))
          _ = (|v.re| + |v.im|) / (W_INT : ℝ) := by ring
          _ ≤ (3 / 2 : ℝ) / (W_INT : ℝ) := div_le_div_of_nonneg_right hv15 (le_of_lt hW_pos)
      have htri : |(sDivPos (sAdd (sMul sn vx) (sMul cs vy)) S_INT).toReal / (W_INT : ℝ) - (unitVec φ * v).im| ≤
          |(sDivPos (sAdd (sMul sn vx) (sMul cs vy)) S_INT).toReal / (W_INT : ℝ) -
            (sAdd (sMul sn vx) (sMul cs vy)).toReal / ((W_INT : ℝ) * (S_INT : ℝ))| +
          |(sAdd (sMul sn vx) (sMul cs vy)).toReal / ((W_INT : ℝ) * (S_INT : ℝ)) - (unitVec φ * v).im| := by
        have := abs_add_le ((sDivPos (sAdd (sMul sn vx) (sMul cs vy)) S_INT).toReal / (W_INT : ℝ) -
            (sAdd (sMul sn vx) (sMul cs vy)).toReal / ((W_INT : ℝ) * (S_INT : ℝ)))
          ((sAdd (sMul sn vx) (sMul cs vy)).toReal / ((W_INT : ℝ) * (S_INT : ℝ)) - (unitVec φ * v).im)
        simpa [sub_add_sub_cancel] using this
      have : 1 / (W_INT : ℝ) + (3 / 2 : ℝ) / (W_INT : ℝ) = (5 : ℝ) / (2 * (W_INT : ℝ)) := by ring
      linarith
  have hnorm_of_half : ∀ {z : ℂ}, |z.re| ≤ (5 : ℝ) / (2 * (W_INT : ℝ)) →
      |z.im| ≤ (5 : ℝ) / (2 * (W_INT : ℝ)) → ‖z‖ ≤ (EPS_ROT : ℝ) / (W_INT : ℝ) := by
    intro z hre him
    have hE : (EPS_ROT : ℝ) = 5 := by unfold EPS_ROT; norm_num
    rw [hE]
    have hsq : ‖z‖ ^ 2 ≤ (5 / (W_INT : ℝ)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h1 : z.re * z.re ≤ ((5 : ℝ) / (2 * (W_INT : ℝ))) ^ 2 := by
        have := sq_abs z.re; nlinarith only [hre, this, abs_nonneg z.re]
      have h2 : z.im * z.im ≤ ((5 : ℝ) / (2 * (W_INT : ℝ))) ^ 2 := by
        have := sq_abs z.im; nlinarith only [him, this, abs_nonneg z.im]
      have h3 : ((5 : ℝ) / (2 * (W_INT : ℝ))) ^ 2 + ((5 : ℝ) / (2 * (W_INT : ℝ))) ^ 2 =
          (1 / 2) * (5 / (W_INT : ℝ)) ^ 2 := by ring
      nlinarith only [h1, h2, h3, sq_nonneg (5 / (W_INT : ℝ))]
    nlinarith only [hsq, norm_nonneg z, div_nonneg (by norm_num : (0 : ℝ) ≤ 5) (le_of_lt hW_pos)]
  cases b with
  | d | b3 =>
    have hrx : (sMulNat vx LIFT).toReal / (W_INT : ℝ) = vx.toReal / (S_INT : ℝ) := by
      rw [SInt.toReal_sMulNat, hW_eq]; field_simp [hL_ne]
    have hry : (sMulNat vy LIFT).toReal / (W_INT : ℝ) = vy.toReal / (S_INT : ℝ) := by
      rw [SInt.toReal_sMulNat, hW_eq]; field_simp [hL_ne]
    simp [rotVec, unitVec_zero, hrx, hry]
  | b5 =>
    obtain ⟨hre, him⟩ := hrot_gen P.cs2 P.sn2 c.phi5 hP.cs2_err hP.sn2_err
    have hE : (EPS_ROT : ℝ) = 5 := by unfold EPS_ROT; norm_num
    have hhalf : (5 : ℝ) / (2 * (W_INT : ℝ)) ≤ 5 / (W_INT : ℝ) := by
      have : (5 : ℝ) / (2 * (W_INT : ℝ)) = (1 / 2) * (5 / (W_INT : ℝ)) := by ring
      linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 5) (le_of_lt hW_pos)]
    refine ⟨by dsimp only; rw [hE]; linarith [hre, hhalf],
            by dsimp only; rw [hE]; linarith [him, hhalf],
            hnorm_of_half (by simpa using hre) (by simpa using him)⟩
  | b7 =>
    obtain ⟨hre, him⟩ := hrot_gen P.cs3 P.sn3 c.phi7 hP.cs3_err hP.sn3_err
    have hE : (EPS_ROT : ℝ) = 5 := by unfold EPS_ROT; norm_num
    have hhalf : (5 : ℝ) / (2 * (W_INT : ℝ)) ≤ 5 / (W_INT : ℝ) := by
      have : (5 : ℝ) / (2 * (W_INT : ℝ)) = (1 / 2) * (5 / (W_INT : ℝ)) := by ring
      linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 5) (le_of_lt hW_pos)]
    refine ⟨by dsimp only; rw [hE]; linarith [hre, hhalf],
            by dsimp only; rw [hE]; linarith [him, hhalf],
            hnorm_of_half (by simpa using hre) (by simpa using him)⟩

-- ============================================================================
-- Section 4: 1D Taylor-2 Lower Bound, `applyDiagTerm`, `offDrop`, `finishTaylor`
-- ============================================================================

/-- Elementary 1D second-order Taylor lower bound on `[0, 1]`. -/
theorem taylor2_lb {f f' f'' : ℝ → ℝ} {M : ℝ}
    (hf1 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' s) s)
    (hf2 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' s) s)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, M ≤ f'' s) :
    f 0 + f' 0 + (1 / 2) * M ≤ f 1 := by
  let g : ℝ → ℝ := fun s => f s - f 0 - s * f' 0 - (1 / 2) * M * s ^ 2
  let g' : ℝ → ℝ := fun s => f' s - f' 0 - M * s
  have hg'd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g' (f'' s - M) s := by
    intro s hs
    have h1 : HasDerivAt (fun t => f' t - f' 0) (f'' s) s := (hf2 s hs).sub_const _
    have h2 : HasDerivAt (fun t => M * t) M s := by simpa using (hasDerivAt_id s).const_mul M
    exact h1.sub h2
  have hg'_mono : MonotoneOn g' (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun s hs => (hg'd s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hg'd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hg'd s (interior_subset hs)).deriv]
      linarith [hM s (interior_subset hs)]
  have hg'_nn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g' s := by
    intro s hs
    have h0 : g' 0 = 0 := by simp [g']
    rw [← h0]
    exact hg'_mono ⟨le_refl 0, zero_le_one⟩ hs hs.1
  have hgd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' s) s := by
    intro s hs
    have h1 : HasDerivAt (fun t => f t - f 0) (f' s) s := (hf1 s hs).sub_const _
    have h2 : HasDerivAt (fun t => t * f' 0) (f' 0) s := by simpa using (hasDerivAt_id s).mul_const (f' 0)
    have h3 : HasDerivAt (fun t => (1 / 2) * M * t ^ 2) (M * s) s := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      have hm := hsq.const_mul ((1 / 2 : ℝ) * M)
      convert hm using 1; ring
    exact (h1.sub h2).sub h3
  have hg_mono : MonotoneOn g (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun s hs => (hgd s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hgd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hgd s (interior_subset hs)).deriv]
      exact hg'_nn s (interior_subset hs)
  have h01 := hg_mono ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ zero_le_one
  simp only [g, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
             mul_zero, sub_self, one_mul, one_pow, mul_one] at h01
  linarith

/-- Upper bound on `applyDiagTerm` for proving non-underflow of `v1` from `ACC_BIAS ≤ v2`. -/
lemma applyDiagTerm_le (val gk gek hk hkk rkk : Nat) (hhk : hk ≤ 2 * W_INT) :
    applyDiagTerm val gk gek hk hkk rkk ≤ val + 2 * (hkk - ACC_BIAS) := by
  have hW_val : W_INT = 67108864 := rfl
  have hW2_val : W2_INT = W_INT * W_INT := rfl
  unfold applyDiagTerm
  by_cases hhk0 : hk = 0
  · simp [natBeq_true.mpr hhk0]
  · simp only [natBeq_false.mpr hhk0, Bool.false_eq_true, ↓reduceIte, natAdd_eq, natMul_eq, natSub_eq, natDiv_eq]
    by_cases hpos : ACC_BIAS + rkk < hkk
    · have hble_f : Nat.ble hkk (ACC_BIAS + rkk) = false := natBle_false.mpr hpos
      simp only [hble_f, Bool.not_false, ↓reduceIte]
      split
      · exact le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)
      · have ha2m : hkk - (ACC_BIAS + rkk) ≤ hkk - ACC_BIAS := by omega
        have hhk2 : hk * hk ≤ 4 * W2_INT := by
          rw [hW2_val]; nlinarith only [hhk]
        have hgain : (hkk - (ACC_BIAS + rkk)) * (hk * hk) / (2 * W2_INT) ≤ 2 * (hkk - ACC_BIAS) := by
          apply Nat.div_le_of_le_mul
          have h1 : (hkk - (ACC_BIAS + rkk)) * (hk * hk) ≤ (hkk - ACC_BIAS) * (4 * W2_INT) :=
            Nat.mul_le_mul ha2m hhk2
          linarith
        exact le_trans (Nat.sub_le _ _) (Nat.add_le_add_left hgain val)
    · have hble_t : Nat.ble hkk (ACC_BIAS + rkk) = true := natBle_true.mpr (by omega)
      simp only [hble_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)

/-- Soundness of the 1D quadratic minimum step `applyDiagTerm` (for `φ5` or `φ7`),
given that the result is positive (`0 < applyDiagTerm ...`, ruling out `Nat.sub` underflow). -/
lemma applyDiagTerm_sound {val gk gek hk hkk rkk : Nat} {G H d : ℝ}
    (hpos_res : 0 < applyDiagTerm val gk gek hk hkk rkk)
    (hG : |G| ≤ ((bAbs gk + gek : Nat) : ℝ) / (W_INT : ℝ) ^ 2)
    (hH : (((hkk : ℤ) - (ACC_BIAS : ℤ) - (rkk : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 ≤ H)
    (hd : |d| ≤ (hk : ℝ) / (W_INT : ℝ)) :
    ((((applyDiagTerm val gk gek hk hkk rkk : Nat) : ℝ) - (val : ℝ)) / (W_INT : ℝ) ^ 2) ≤
      G * d + (1 / 2) * H * d ^ 2 := by
  have hW_pos : (0 : ℝ) < (W_INT : ℝ) := by unfold W_INT; norm_num
  have hW2_pos : (0 : ℝ) < (W_INT : ℝ) ^ 2 := sq_pos_of_pos hW_pos
  have hW2_eq : (W2_INT : ℝ) = (W_INT : ℝ) ^ 2 := by unfold W2_INT W_INT; norm_num
  have hG_drop : -(((bAbs gk + gek : Nat) : ℝ) / (W_INT : ℝ) ^ 2) * |d| ≤ G * d := by
    have h1 : |G * d| ≤ (((bAbs gk + gek : Nat) : ℝ) / (W_INT : ℝ) ^ 2) * |d| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hG (abs_nonneg d)
    have h2 := (abs_le.mp h1).1
    rw [← neg_mul] at h2; exact h2
  have hH_drop : (1 / 2) * ((((hkk : ℤ) - (ACC_BIAS : ℤ) - (rkk : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2) * |d| ^ 2 ≤
      (1 / 2) * H * d ^ 2 := by
    rw [sq_abs]
    have : 0 ≤ (1 / 2 : ℝ) * d ^ 2 := by positivity
    nlinarith only [hH, this]
  unfold applyDiagTerm at hpos_res ⊢
  by_cases hhk0 : hk = 0
  · simp only [natBeq_true.mpr hhk0, ↓reduceIte, sub_self, zero_div]
    rw [hhk0, Nat.cast_zero, zero_div] at hd
    have hd0 : d = 0 := abs_nonpos_iff.mp hd
    rw [hd0]; norm_num
  · simp only [natBeq_false.mpr hhk0, Bool.false_eq_true, ↓reduceIte, natAdd_eq, natMul_eq, natSub_eq, natDiv_eq] at hpos_res ⊢
    set Gk := bAbs gk + gek
    set a2Pos := ACC_BIAS + rkk
    by_cases hpos : a2Pos < hkk
    · have hble_f : Nat.ble hkk a2Pos = false := natBle_false.mpr hpos
      simp only [hble_f, Bool.not_false, ↓reduceIte] at hpos_res ⊢
      set a2m := hkk - a2Pos
      have ha2m_pos : 0 < a2m := by omega
      have ha2m_r : (0 : ℝ) < (a2m : ℝ) := by exact_mod_cast ha2m_pos
      have ha2m_eq : (((hkk : ℤ) - (ACC_BIAS : ℤ) - (rkk : ℤ) : ℤ) : ℝ) = (a2m : ℝ) := by
        have : (hkk : ℤ) - (ACC_BIAS : ℤ) - (rkk : ℤ) = (a2m : ℤ) := by omega
        exact_mod_cast this
      by_cases hvert : Gk * W_INT < a2m * hk
      · have hvb : Nat.ble (a2m * hk) (Gk * W_INT) = false := natBle_false.mpr hvert
        simp only [hvb, Bool.not_false, ↓reduceIte] at hpos_res ⊢
        have hle_val : ceilDivPos (Gk * Gk) (2 * a2m) ≤ val := by omega
        have hceil : ((Gk : ℝ) ^ 2 / (2 * (a2m : ℝ))) ≤ (ceilDivPos (Gk * Gk) (2 * a2m) : ℝ) := by
          have h1 := ceilDivPos_ge (a := Gk * Gk) (show 0 < 2 * a2m by omega)
          push_cast at h1; simpa [sq] using h1
        have hquad : -((Gk : ℝ) ^ 2 / (2 * (a2m : ℝ))) / (W_INT : ℝ) ^ 2 ≤
            -((Gk : ℝ) / (W_INT : ℝ) ^ 2) * |d| + (1 / 2) * ((a2m : ℝ) / (W_INT : ℝ) ^ 2) * |d| ^ 2 := by
          have hsq : 0 ≤ (a2m : ℝ) * |d| ^ 2 - 2 * (Gk : ℝ) * |d| + (Gk : ℝ) ^ 2 / (a2m : ℝ) := by
            have heq : (a2m : ℝ) * |d| ^ 2 - 2 * (Gk : ℝ) * |d| + (Gk : ℝ) ^ 2 / (a2m : ℝ) =
                (a2m : ℝ) * (|d| - (Gk : ℝ) / (a2m : ℝ)) ^ 2 := by
              field_simp [ne_of_gt ha2m_r]; ring
            rw [heq]; positivity
          have hdiv := div_nonneg hsq (le_of_lt (mul_pos (by norm_num : (0 : ℝ) < 2) hW2_pos))
          have halg : ((a2m : ℝ) * |d| ^ 2 - 2 * (Gk : ℝ) * |d| + (Gk : ℝ) ^ 2 / (a2m : ℝ)) / (2 * (W_INT : ℝ) ^ 2) =
              (-((Gk : ℝ) / (W_INT : ℝ) ^ 2) * |d| + (1 / 2) * ((a2m : ℝ) / (W_INT : ℝ) ^ 2) * |d| ^ 2) -
              (-((Gk : ℝ) ^ 2 / (2 * (a2m : ℝ))) / (W_INT : ℝ) ^ 2) := by
            field_simp [ne_of_gt ha2m_r, ne_of_gt hW2_pos]; ring
          linarith
        have hstep1 : (((val - ceilDivPos (Gk * Gk) (2 * a2m) : Nat) : ℝ) - (val : ℝ)) / (W_INT : ℝ) ^ 2 =
            -((ceilDivPos (Gk * Gk) (2 * a2m) : ℝ)) / (W_INT : ℝ) ^ 2 := by
          rw [Nat.cast_sub hle_val]; ring
        have hstep2 : -((ceilDivPos (Gk * Gk) (2 * a2m) : ℝ)) / (W_INT : ℝ) ^ 2 ≤
            -((Gk : ℝ) ^ 2 / (2 * (a2m : ℝ))) / (W_INT : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hW2_pos)
        rw [ha2m_eq] at hH_drop
        linarith
      · have hvb : Nat.ble (a2m * hk) (Gk * W_INT) = true := natBle_true.mpr (by omega)
        simp only [hvb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpos_res ⊢
        set lin := ceilDivPos (Gk * hk) W_INT
        set gain := a2m * (hk * hk) / (2 * W2_INT)
        have hle_vg : lin ≤ val + gain := by omega
        have hlin : (Gk : ℝ) * (hk : ℝ) / (W_INT : ℝ) ≤ (lin : ℝ) := by
          have h1 := ceilDivPos_ge (a := Gk * hk) (show 0 < W_INT by unfold W_INT; norm_num)
          push_cast at h1; exact h1
        have hgain : (gain : ℝ) ≤ (a2m : ℝ) * (hk : ℝ) ^ 2 / (2 * (W_INT : ℝ) ^ 2) := by
          have h1 : gain * (2 * W2_INT) ≤ a2m * (hk * hk) := Nat.div_mul_le_self _ _
          have h2 : (gain : ℝ) * (2 * (W2_INT : ℝ)) ≤ (a2m : ℝ) * ((hk : ℝ) * (hk : ℝ)) := by exact_mod_cast h1
          rw [le_div_iff₀ (by positivity), ← hW2_eq]; nlinarith only [h2]
        have hsub : (((val + gain - lin : Nat) : ℝ) - (val : ℝ)) = (gain : ℝ) - (lin : ℝ) := by
          rw [Nat.cast_sub hle_vg, Nat.cast_add]; ring
        have hdec : -((Gk : ℝ) / (W_INT : ℝ) ^ 2) * ((hk : ℝ) / (W_INT : ℝ)) +
            (1 / 2) * ((a2m : ℝ) / (W_INT : ℝ) ^ 2) * ((hk : ℝ) / (W_INT : ℝ)) ^ 2 ≤
            -((Gk : ℝ) / (W_INT : ℝ) ^ 2) * |d| + (1 / 2) * ((a2m : ℝ) / (W_INT : ℝ) ^ 2) * |d| ^ 2 := by
          have hslope : (a2m : ℝ) * (hk : ℝ) ≤ (Gk : ℝ) * (W_INT : ℝ) := by
            have : a2m * hk ≤ Gk * W_INT := by omega
            exact_mod_cast this
          have hdiff_nn : 0 ≤ (hk : ℝ) / (W_INT : ℝ) - |d| := by linarith
          have hbr_nn : 0 ≤ (Gk : ℝ) - (1 / 2) * (a2m : ℝ) * ((hk : ℝ) / (W_INT : ℝ) + |d|) := by
            have h1 : (a2m : ℝ) * ((hk : ℝ) / (W_INT : ℝ) + |d|) ≤ 2 * (a2m : ℝ) * ((hk : ℝ) / (W_INT : ℝ)) := by
              nlinarith only [hd, ha2m_r]
            have h2 : (a2m : ℝ) * ((hk : ℝ) / (W_INT : ℝ)) ≤ (Gk : ℝ) := by
              rw [mul_div_assoc', div_le_iff₀ hW_pos]; exact hslope
            linarith
          have hfac : (-((Gk : ℝ) / (W_INT : ℝ) ^ 2) * |d| + (1 / 2) * ((a2m : ℝ) / (W_INT : ℝ) ^ 2) * |d| ^ 2) -
              (-((Gk : ℝ) / (W_INT : ℝ) ^ 2) * ((hk : ℝ) / (W_INT : ℝ)) +
               (1 / 2) * ((a2m : ℝ) / (W_INT : ℝ) ^ 2) * ((hk : ℝ) / (W_INT : ℝ)) ^ 2) =
              ((hk : ℝ) / (W_INT : ℝ) - |d|) *
                ((Gk : ℝ) - (1 / 2) * (a2m : ℝ) * ((hk : ℝ) / (W_INT : ℝ) + |d|)) / (W_INT : ℝ) ^ 2 := by
            ring
          have hnn := div_nonneg (mul_nonneg hdiff_nn hbr_nn) (le_of_lt hW2_pos)
          linarith
        have hstep1 : (((val + gain - lin : Nat) : ℝ) - (val : ℝ)) / (W_INT : ℝ) ^ 2 =
            ((gain : ℝ) - (lin : ℝ)) / (W_INT : ℝ) ^ 2 := by rw [hsub]
        have hstep2 : ((gain : ℝ) - (lin : ℝ)) / (W_INT : ℝ) ^ 2 ≤
            -((Gk : ℝ) / (W_INT : ℝ) ^ 2) * ((hk : ℝ) / (W_INT : ℝ)) +
            (1 / 2) * ((a2m : ℝ) / (W_INT : ℝ) ^ 2) * ((hk : ℝ) / (W_INT : ℝ)) ^ 2 := by
          have hr : -((Gk : ℝ) / (W_INT : ℝ) ^ 2) * ((hk : ℝ) / (W_INT : ℝ)) +
              (1 / 2) * ((a2m : ℝ) / (W_INT : ℝ) ^ 2) * ((hk : ℝ) / (W_INT : ℝ)) ^ 2 =
              ((a2m : ℝ) * (hk : ℝ) ^ 2 / (2 * (W_INT : ℝ) ^ 2) - (Gk : ℝ) * (hk : ℝ) / (W_INT : ℝ)) / (W_INT : ℝ) ^ 2 := by
            field_simp [ne_of_gt hW_pos]; ring
          rw [hr]
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hW2_pos)
        rw [ha2m_eq] at hH_drop
        linarith
    · have hble_t : Nat.ble hkk a2Pos = true := natBle_true.mpr (by omega)
      simp only [hble_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpos_res ⊢
      set a2m := a2Pos - hkk
      have ha2m_eq : (((hkk : ℤ) - (ACC_BIAS : ℤ) - (rkk : ℤ) : ℤ) : ℝ) = -(a2m : ℝ) := by
        have : (hkk : ℤ) - (ACC_BIAS : ℤ) - (rkk : ℤ) = -(a2m : ℤ) := by omega
        exact_mod_cast this
      set lin := ceilDivPos (Gk * hk) W_INT
      set loss := ceilDivPos (a2m * (hk * hk)) (2 * W2_INT)
      have hle_val : lin + loss ≤ val := by omega
      have hlin : (Gk : ℝ) * (hk : ℝ) / (W_INT : ℝ) ≤ (lin : ℝ) := by
        have h1 := ceilDivPos_ge (a := Gk * hk) (show 0 < W_INT by unfold W_INT; norm_num)
        push_cast at h1; exact h1
      have hloss : (a2m : ℝ) * (hk : ℝ) ^ 2 / (2 * (W_INT : ℝ) ^ 2) ≤ (loss : ℝ) := by
        have h1 := ceilDivPos_ge (a := a2m * (hk * hk)) (show 0 < 2 * W2_INT by unfold W2_INT W_INT; norm_num)
        push_cast at h1; rw [hW2_eq] at h1; simpa [sq] using h1
      have hlin_d : -((lin : ℝ) / (W_INT : ℝ) ^ 2) ≤ -((Gk : ℝ) / (W_INT : ℝ) ^ 2) * |d| := by
        have h1 : ((Gk : ℝ) / (W_INT : ℝ) ^ 2) * |d| ≤ ((Gk : ℝ) / (W_INT : ℝ) ^ 2) * ((hk : ℝ) / (W_INT : ℝ)) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
        have h2 : ((Gk : ℝ) / (W_INT : ℝ) ^ 2) * ((hk : ℝ) / (W_INT : ℝ)) =
            ((Gk : ℝ) * (hk : ℝ) / (W_INT : ℝ)) / (W_INT : ℝ) ^ 2 := by ring
        have h3 : ((Gk : ℝ) * (hk : ℝ) / (W_INT : ℝ)) / (W_INT : ℝ) ^ 2 ≤ (lin : ℝ) / (W_INT : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hlin (le_of_lt hW2_pos)
        linarith
      have hloss_d : -((loss : ℝ) / (W_INT : ℝ) ^ 2) ≤ -(1 / 2) * ((a2m : ℝ) / (W_INT : ℝ) ^ 2) * |d| ^ 2 := by
        have hd2 : |d| ^ 2 ≤ ((hk : ℝ) / (W_INT : ℝ)) ^ 2 := by
          nlinarith only [hd, abs_nonneg d, div_nonneg (Nat.cast_nonneg hk) (le_of_lt hW_pos)]
        have h1 : (1 / 2) * ((a2m : ℝ) / (W_INT : ℝ) ^ 2) * |d| ^ 2 ≤
            (1 / 2) * ((a2m : ℝ) / (W_INT : ℝ) ^ 2) * ((hk : ℝ) / (W_INT : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hd2 (by positivity)
        have h2 : (1 / 2) * ((a2m : ℝ) / (W_INT : ℝ) ^ 2) * ((hk : ℝ) / (W_INT : ℝ)) ^ 2 =
            ((a2m : ℝ) * (hk : ℝ) ^ 2 / (2 * (W_INT : ℝ) ^ 2)) / (W_INT : ℝ) ^ 2 := by ring
        have h3 : ((a2m : ℝ) * (hk : ℝ) ^ 2 / (2 * (W_INT : ℝ) ^ 2)) / (W_INT : ℝ) ^ 2 ≤
            (loss : ℝ) / (W_INT : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hloss (le_of_lt hW2_pos)
        linarith
      have hstep1 : (((val - (lin + loss) : Nat) : ℝ) - (val : ℝ)) / (W_INT : ℝ) ^ 2 =
          -((lin : ℝ) / (W_INT : ℝ) ^ 2) - ((loss : ℝ) / (W_INT : ℝ) ^ 2) := by
        rw [Nat.cast_sub hle_val, Nat.cast_add]; ring
      rw [ha2m_eq] at hH_drop
      have hneg : (1 / 2) * (-(a2m : ℝ) / (W_INT : ℝ) ^ 2) * |d| ^ 2 =
          -(1 / 2) * ((a2m : ℝ) / (W_INT : ℝ) ^ 2) * |d| ^ 2 := by ring
      linarith

/-- Soundness of the off-diagonal Hessian drop `offDrop hkl rkl hk hl`. -/
lemma offDrop_sound {hkl rkl hk hl : Nat} {H dk dl : ℝ}
    (hH : |H| ≤ ((bAbs hkl + rkl : Nat) : ℝ) / (W_INT : ℝ) ^ 2)
    (hdk : |dk| ≤ (hk : ℝ) / (W_INT : ℝ)) (hdl : |dl| ≤ (hl : ℝ) / (W_INT : ℝ)) :
    -((offDrop hkl rkl hk hl : ℝ) / (W_INT : ℝ) ^ 2) ≤ H * (dk * dl) := by
  have hW_pos : (0 : ℝ) < (W_INT : ℝ) := by unfold W_INT; norm_num
  have hW2_pos : (0 : ℝ) < (W_INT : ℝ) ^ 2 := sq_pos_of_pos hW_pos
  have hW2_eq : (W2_INT : ℝ) = (W_INT : ℝ) ^ 2 := by unfold W2_INT W_INT; norm_num
  have hprod : |H * (dk * dl)| ≤ (((bAbs hkl + rkl : Nat) : ℝ) * (hk : ℝ) * (hl : ℝ) / (W_INT : ℝ) ^ 2) / (W_INT : ℝ) ^ 2 := by
    rw [abs_mul, abs_mul]
    calc |H| * (|dk| * |dl|)
        ≤ (((bAbs hkl + rkl : Nat) : ℝ) / (W_INT : ℝ) ^ 2) * (((hk : ℝ) / (W_INT : ℝ)) * ((hl : ℝ) / (W_INT : ℝ))) :=
          mul_le_mul hH (mul_le_mul hdk hdl (abs_nonneg dl) (by positivity)) (by positivity) (by positivity)
      _ = (((bAbs hkl + rkl : Nat) : ℝ) * (hk : ℝ) * (hl : ℝ) / (W_INT : ℝ) ^ 2) / (W_INT : ℝ) ^ 2 := by ring
  unfold offDrop
  simp only [natAdd_eq, natMul_eq]
  by_cases hz : bAbs hkl + rkl = 0 ∨ hk = 0 ∨ hl = 0
  · have hb : (Nat.beq (bAbs hkl + rkl) 0 || Nat.beq hk 0 || Nat.beq hl 0) = true := by
      rcases hz with h | h | h <;> simp [natBeq_true.mpr h]
    rw [hb]; simp only [↓reduceIte, Nat.cast_zero, zero_div, neg_zero]
    have h0 : |H * (dk * dl)| ≤ 0 := by
      rcases hz with h | h | h <;> (rw [h] at hprod; simpa using hprod)
    linarith [(abs_le.mp h0).1]
  · push Not at hz
    have hb : (Nat.beq (bAbs hkl + rkl) 0 || Nat.beq hk 0 || Nat.beq hl 0) = false := by
      simp [natBeq_false.mpr hz.1, natBeq_false.mpr hz.2.1, natBeq_false.mpr hz.2.2]
    rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hceil : (((bAbs hkl + rkl : Nat) : ℝ) * (hk : ℝ) * (hl : ℝ) / (W_INT : ℝ) ^ 2) ≤
        (ceilDivPos ((bAbs hkl + rkl) * (hk * hl)) W2_INT : ℝ) := by
      have h1 := ceilDivPos_ge (a := (bAbs hkl + rkl) * (hk * hl)) (show 0 < W2_INT by unfold W2_INT W_INT; norm_num)
      rw [Nat.cast_mul, Nat.cast_mul, hW2_eq] at h1
      simpa [mul_assoc] using h1
    have hle : |H * (dk * dl)| ≤ (ceilDivPos ((bAbs hkl + rkl) * (hk * hl)) W2_INT : ℝ) / (W_INT : ℝ) ^ 2 :=
      le_trans hprod (div_le_div_of_nonneg_right hceil (le_of_lt hW2_pos))
    exact (abs_le.mp hle).1

/-- Soundness of a linear gradient drop `ceilDivPos ((bAbs g + ge) * h) W_INT`. -/
lemma linDrop_sound {g ge h : Nat} {G d : ℝ}
    (hG : |G| ≤ ((bAbs g + ge : Nat) : ℝ) / (W_INT : ℝ) ^ 2)
    (hd : |d| ≤ (h : ℝ) / (W_INT : ℝ)) :
    -((ceilDivPos ((bAbs g + ge) * h) W_INT : ℝ) / (W_INT : ℝ) ^ 2) ≤ G * d := by
  have hW_pos : (0 : ℝ) < (W_INT : ℝ) := by unfold W_INT; norm_num
  have hW2_pos : (0 : ℝ) < (W_INT : ℝ) ^ 2 := sq_pos_of_pos hW_pos
  have hprod : |G * d| ≤ (((bAbs g + ge : Nat) : ℝ) * (h : ℝ) / (W_INT : ℝ)) / (W_INT : ℝ) ^ 2 := by
    rw [abs_mul]
    calc |G| * |d|
        ≤ (((bAbs g + ge : Nat) : ℝ) / (W_INT : ℝ) ^ 2) * ((h : ℝ) / (W_INT : ℝ)) :=
          mul_le_mul hG hd (abs_nonneg d) (by positivity)
      _ = (((bAbs g + ge : Nat) : ℝ) * (h : ℝ) / (W_INT : ℝ)) / (W_INT : ℝ) ^ 2 := by ring
  have hceil : (((bAbs g + ge : Nat) : ℝ) * (h : ℝ) / (W_INT : ℝ)) ≤
      (ceilDivPos ((bAbs g + ge) * h) W_INT : ℝ) := by
    have h1 := ceilDivPos_ge (a := (bAbs g + ge) * h) (show 0 < W_INT by unfold W_INT; norm_num)
    rw [Nat.cast_mul] at h1; exact h1
  have hle : |G * d| ≤ (ceilDivPos ((bAbs g + ge) * h) W_INT : ℝ) / (W_INT : ℝ) ^ 2 :=
    le_trans hprod (div_le_div_of_nonneg_right hceil (le_of_lt hW2_pos))
  exact (abs_le.mp hle).1

/-- Helper: extract `|x| ≤ (bAbs a + r) / W^2` from `|x - (a - ACC_BIAS) / W^2| ≤ r / W^2`. -/
lemma abs_le_bAbs_add {a r : Nat} {x : ℝ}
    (h : |x - (((a : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (r : ℝ) / (W_INT : ℝ) ^ 2) :
    |x| ≤ ((bAbs a + r : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
  have hW2_pos : (0 : ℝ) < (W_INT : ℝ) ^ 2 := by unfold W_INT; norm_num
  have hb : |(((a : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ)| = (bAbs a : ℝ) := by
    have h1 : (((bAbs a : Nat) : ℤ) : ℝ) = ((|(a : ℤ) - (ACC_BIAS : ℤ)| : ℤ) : ℝ) := by
      exact_mod_cast bAbs_toInt a
    simpa [Int.cast_abs] using h1.symm
  have htri : |x| ≤ |x - (((a : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| +
      |(((a : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| := by
    have := abs_add_le (x - (((a : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2)
      ((((a : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2)
    simpa [sub_add_cancel] using this
  rw [abs_div, hb, abs_of_pos hW2_pos] at htri
  rw [Nat.cast_add, add_div]
  linarith

/-- Clean composable specification of a `TayAcc` relative to a `C²` function `f : ℝ → ℝ`
along the 8D angle-linear segment `s ∈ [0, 1]` with displacement `δ : Fin 8 → ℝ`. -/
structure TayBound (lk : LeafK) (δ : Fin 8 → ℝ) (f : ℝ → ℝ) (acc : TayAcc) : Type where
  f' : ℝ → ℝ
  f'' : ℝ → ℝ
  hf1 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' s) s
  hf2 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' s) s
  G : Fin 8 → ℝ
  hf'0 : f' 0 = ∑ k : Fin 8, G k * δ k
  H44 : ℝ → ℝ
  H24 : ℝ → ℝ
  H34 : ℝ → ℝ
  H03 : ℝ → ℝ
  H12 : ℝ → ℝ
  H04 : ℝ → ℝ
  H14 : ℝ → ℝ
  H77 : ℝ → ℝ
  H57 : ℝ → ℝ
  H67 : ℝ → ℝ
  H06 : ℝ → ℝ
  H15 : ℝ → ℝ
  H07 : ℝ → ℝ
  H17 : ℝ → ℝ
  H26 : ℝ → ℝ
  H35 : ℝ → ℝ
  H27 : ℝ → ℝ
  H37 : ℝ → ℝ
  H45 : ℝ → ℝ
  H46 : ℝ → ℝ
  H47 : ℝ → ℝ
  hf'' : ∀ s ∈ Icc (0 : ℝ) 1, f'' s =
    (match lk with
      | .l0 => 0
      | _ =>
        H44 s * (δ 4) ^ 2 + 2 * (H24 s * (δ 2 * δ 4) + H34 s * (δ 3 * δ 4) +
          H03 s * (δ 0 * δ 3) + H12 s * (δ 1 * δ 2) + H04 s * (δ 0 * δ 4) + H14 s * (δ 1 * δ 4))) +
    (match lk with
      | .l2 =>
        H77 s * (δ 7) ^ 2 + 2 * (H57 s * (δ 5 * δ 7) + H67 s * (δ 6 * δ 7) +
          H06 s * (δ 0 * δ 6) + H15 s * (δ 1 * δ 5) + H07 s * (δ 0 * δ 7) + H17 s * (δ 1 * δ 7) +
          H26 s * (δ 2 * δ 6) + H35 s * (δ 3 * δ 5) + H27 s * (δ 2 * δ 7) + H37 s * (δ 3 * δ 7) +
          H45 s * (δ 4 * δ 5) + H46 s * (δ 4 * δ 6) + H47 s * (δ 4 * δ 7))
      | _ => 0)
  hval : (((acc.valLb : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 ≤ f 0
  hg0 : |G 0 - (((acc.gb3.g0 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (acc.gb3.ge0 : ℝ) / (W_INT : ℝ) ^ 2
  hg1 : |G 1 - (((acc.gb3.g1 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (acc.gb3.ge1 : ℝ) / (W_INT : ℝ) ^ 2
  hg2 : lk = .l0 ∧ G 2 = 0 ∨ lk ≠ .l0 ∧ |G 2 - (((acc.gb5.g2 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (acc.gb5.ge2 : ℝ) / (W_INT : ℝ) ^ 2
  hg3 : lk = .l0 ∧ G 3 = 0 ∨ lk ≠ .l0 ∧ |G 3 - (((acc.gb5.g3 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (acc.gb5.ge3 : ℝ) / (W_INT : ℝ) ^ 2
  hg4 : lk = .l0 ∧ G 4 = 0 ∨ lk ≠ .l0 ∧ |G 4 - (((acc.gb5.g4 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (acc.gb5.ge4 : ℝ) / (W_INT : ℝ) ^ 2
  hg5 : lk ≠ .l2 ∧ G 5 = 0 ∨ lk = .l2 ∧ |G 5 - (((acc.gb7.g5 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (acc.gb7.ge5 : ℝ) / (W_INT : ℝ) ^ 2
  hg6 : lk ≠ .l2 ∧ G 6 = 0 ∨ lk = .l2 ∧ |G 6 - (((acc.gb7.g6 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (acc.gb7.ge6 : ℝ) / (W_INT : ℝ) ^ 2
  hg7 : lk ≠ .l2 ∧ G 7 = 0 ∨ lk = .l2 ∧ |G 7 - (((acc.gb7.g7 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (acc.gb7.ge7 : ℝ) / (W_INT : ℝ) ^ 2
  hH44 : lk ≠ .l0 → ∀ s ∈ Icc (0 : ℝ) 1, |H44 s - (((acc.hl1.h44 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (acc.hl1.r44 : ℝ) / (W_INT : ℝ) ^ 2
  hH24 : lk ≠ .l0 → ∀ s ∈ Icc (0 : ℝ) 1, |H24 s - (((acc.hl1.h24 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (acc.hl1.r24 : ℝ) / (W_INT : ℝ) ^ 2
  hH34 : lk ≠ .l0 → ∀ s ∈ Icc (0 : ℝ) 1, |H34 s - (((acc.hl1.h34 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (acc.hl1.r34 : ℝ) / (W_INT : ℝ) ^ 2
  hH03 : lk ≠ .l0 → ∀ s ∈ Icc (0 : ℝ) 1, H03 s = (((acc.hl1.h03 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2
  hH12 : lk ≠ .l0 → ∀ s ∈ Icc (0 : ℝ) 1, H12 s = (((acc.hl1.h12 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2
  hH04 : lk ≠ .l0 → ∀ s ∈ Icc (0 : ℝ) 1, |H04 s - (((acc.hl1.h04 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (acc.hl1.r04 : ℝ) / (W_INT : ℝ) ^ 2
  hH14 : lk ≠ .l0 → ∀ s ∈ Icc (0 : ℝ) 1, |H14 s - (((acc.hl1.h14 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (acc.hl1.r14 : ℝ) / (W_INT : ℝ) ^ 2
  hH77 : lk = .l2 → ∀ s ∈ Icc (0 : ℝ) 1, |H77 s - (((acc.hl2.h77 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (acc.hl2.r77 : ℝ) / (W_INT : ℝ) ^ 2
  hH57 : lk = .l2 → ∀ s ∈ Icc (0 : ℝ) 1, |H57 s - (((acc.hl2.h57 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (acc.hl2.r57 : ℝ) / (W_INT : ℝ) ^ 2
  hH67 : lk = .l2 → ∀ s ∈ Icc (0 : ℝ) 1, |H67 s - (((acc.hl2.h67 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (acc.hl2.r67 : ℝ) / (W_INT : ℝ) ^ 2
  hH06 : lk = .l2 → ∀ s ∈ Icc (0 : ℝ) 1, H06 s = (((acc.hl2.h06 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2
  hH15 : lk = .l2 → ∀ s ∈ Icc (0 : ℝ) 1, H15 s = (((acc.hl2.h15 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2
  hH07 : lk = .l2 → ∀ s ∈ Icc (0 : ℝ) 1, |H07 s - (((acc.hl2.h07 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (acc.hl2.r07 : ℝ) / (W_INT : ℝ) ^ 2
  hH17 : lk = .l2 → ∀ s ∈ Icc (0 : ℝ) 1, |H17 s - (((acc.hl2.h17 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (acc.hl2.r17 : ℝ) / (W_INT : ℝ) ^ 2
  hH26 : lk = .l2 → ∀ s ∈ Icc (0 : ℝ) 1, H26 s = (((acc.hl2.h26 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2
  hH35 : lk = .l2 → ∀ s ∈ Icc (0 : ℝ) 1, H35 s = (((acc.hl2.h35 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2
  hH27 : lk = .l2 → ∀ s ∈ Icc (0 : ℝ) 1, |H27 s - (((acc.hl2.h27 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (acc.hl2.r27 : ℝ) / (W_INT : ℝ) ^ 2
  hH37 : lk = .l2 → ∀ s ∈ Icc (0 : ℝ) 1, |H37 s - (((acc.hl2.h37 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (acc.hl2.r37 : ℝ) / (W_INT : ℝ) ^ 2
  hH45 : lk = .l2 → ∀ s ∈ Icc (0 : ℝ) 1, |H45 s - (((acc.hl2.h45 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (acc.hl2.r45 : ℝ) / (W_INT : ℝ) ^ 2
  hH46 : lk = .l2 → ∀ s ∈ Icc (0 : ℝ) 1, |H46 s - (((acc.hl2.h46 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (acc.hl2.r46 : ℝ) / (W_INT : ℝ) ^ 2
  hH47 : lk = .l2 → ∀ s ∈ Icc (0 : ℝ) 1, |H47 s - (((acc.hl2.h47 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (acc.hl2.r47 : ℝ) / (W_INT : ℝ) ^ 2

/-- Soundness of `finishTaylor`: if `TayBound lk δ f acc`, `acc.hl2.h77 ≤ ACC_BIAS + ACC_BIAS / 4`,
and `finishTaylor P lk wsum acc = true`, then `(TARGET_2A_W2 * wsum) / W^2 ≤ f 1`. -/
theorem finishTaylor_sound {P : Pose8} {c : Param8D} {δ : Fin 8 → ℝ}
    (hP : PoseBounds P c δ) {lk : LeafK} {wsum : Nat} {f : ℝ → ℝ} {acc : TayAcc}
    (htb : TayBound lk δ f acc)
    (hh77_ub : lk = .l2 → acc.hl2.h77 ≤ ACC_BIAS + ACC_BIAS / 4)
    (hfin : finishTaylor P lk wsum acc = true) :
    ((TARGET_2A_W2 * wsum : Nat) : ℝ) / (W_INT : ℝ) ^ 2 ≤ f 1 := by
  have hW2_pos : (0 : ℝ) < (W_INT : ℝ) ^ 2 := by unfold W_INT; norm_num
  have hbias_val : ACC_BIAS = 1000000000000000000000000 := rfl
  unfold finishTaylor at hfin
  simp only [natAdd_eq, natMul_eq, natBle_true] at hfin
  set d0 := ceilDivPos ((bAbs acc.gb3.g0 + acc.gb3.ge0) * P.h0) W_INT
  set d1 := ceilDivPos ((bAbs acc.gb3.g1 + acc.gb3.ge1) * P.h1) W_INT
  set d2 := match lk with | .l0 => 0 | _ => ceilDivPos ((bAbs acc.gb5.g2 + acc.gb5.ge2) * P.h2) W_INT
  set d3 := match lk with | .l0 => 0 | _ => ceilDivPos ((bAbs acc.gb5.g3 + acc.gb5.ge3) * P.h3) W_INT
  set d5 := match lk with | .l2 => ceilDivPos ((bAbs acc.gb7.g5 + acc.gb7.ge5) * P.h5) W_INT | _ => 0
  set d6 := match lk with | .l2 => ceilDivPos ((bAbs acc.gb7.g6 + acc.gb7.ge6) * P.h6) W_INT | _ => 0
  set v1 := match lk with | .l0 => acc.valLb | _ => applyDiagTerm acc.valLb acc.gb5.g4 acc.gb5.ge4 P.h4 acc.hl1.h44 acc.hl1.r44
  set v2 := match lk with | .l2 => applyDiagTerm v1 acc.gb7.g7 acc.gb7.ge7 P.h7 acc.hl2.h77 acc.hl2.r77 | _ => v1
  set off1 := match lk with
    | .l0 => 0
    | _ =>
      let h := acc.hl1
      (offDrop h.h24 h.r24 P.h2 P.h4 + offDrop h.h34 h.r34 P.h3 P.h4) +
        ((offDrop h.h03 0 P.h0 P.h3 + offDrop h.h12 0 P.h1 P.h2) +
          (offDrop h.h04 h.r04 P.h0 P.h4 + offDrop h.h14 h.r14 P.h1 P.h4))
  set off2 := match lk with
    | .l2 =>
      let h := acc.hl2
      let pA := offDrop h.h57 h.r57 P.h5 P.h7 + offDrop h.h67 h.r67 P.h6 P.h7
      let pB := offDrop h.h06 0 P.h0 P.h6 + offDrop h.h15 0 P.h1 P.h5
      let pC := offDrop h.h07 h.r07 P.h0 P.h7 + offDrop h.h17 h.r17 P.h1 P.h7
      let pD := offDrop h.h26 0 P.h2 P.h6 + offDrop h.h35 0 P.h3 P.h5
      let pE := offDrop h.h27 h.r27 P.h2 P.h7 + offDrop h.h37 h.r37 P.h3 P.h7
      let pF := offDrop h.h45 h.r45 P.h4 P.h5 + offDrop h.h46 h.r46 P.h4 P.h6
      ((pA + pB) + (pC + pD)) + ((pE + pF) + offDrop h.h47 h.r47 P.h4 P.h7)
    | _ => 0
  change ACC_BIAS + (TARGET_2A_W2 * wsum + (((d0 + d1) + (d2 + d3)) + ((d5 + d6) + (off1 + off2)))) ≤ v2 at hfin
  have hv2_ge : ACC_BIAS ≤ v2 := by omega
  have hv2_pos : 0 < v2 := by omega
  have hv1_pos : 0 < v1 := by
    cases lk with
    | l2 =>
      have hle := applyDiagTerm_le v1 acc.gb7.g7 acc.gb7.ge7 P.h7 acc.hl2.h77 acc.hl2.r77 (by rw [hP.h7_eq]; exact hP.hphi3_le)
      have hub := hh77_ub rfl
      change v2 ≤ v1 + 2 * (acc.hl2.h77 - ACC_BIAS) at hle
      omega
    | wedge | cut | l0 | l1 =>
      change 0 < v2; exact hv2_pos
  let M4 : ℝ := (fun k : LeafK => match k with
    | .l0 => (0 : ℝ)
    | _ => ((((acc.hl1.h44 : ℤ) - (ACC_BIAS : ℤ) - (acc.hl1.r44 : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2) * (δ 4) ^ 2) lk
  let M7 : ℝ := (fun k : LeafK => match k with
    | .l2 => ((((acc.hl2.h77 : ℤ) - (ACC_BIAS : ℤ) - (acc.hl2.r77 : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2) * (δ 7) ^ 2
    | _ => (0 : ℝ)) lk
  let M : ℝ := M4 + M7 - 2 * ((off1 : ℝ) / (W_INT : ℝ) ^ 2) - 2 * ((off2 : ℝ) / (W_INT : ℝ) ^ 2)
  have hM_le : ∀ s ∈ Icc (0 : ℝ) 1, M ≤ htb.f'' s := by
    intro s hs
    rw [htb.hf'' s hs]
    have hL1 : M4 - 2 * ((off1 : ℝ) / (W_INT : ℝ) ^ 2) ≤
        ((fun k : LeafK => match k with
          | .l0 => (0 : ℝ)
          | _ =>
            htb.H44 s * (δ 4) ^ 2 + 2 * (htb.H24 s * (δ 2 * δ 4) + htb.H34 s * (δ 3 * δ 4) +
              htb.H03 s * (δ 0 * δ 3) + htb.H12 s * (δ 1 * δ 2) + htb.H04 s * (δ 0 * δ 4) + htb.H14 s * (δ 1 * δ 4))) lk) := by
      cases lk with
      | l0 => simp [M4, off1]
      | wedge | cut | l1 | l2 =>
        have h44 : ((((acc.hl1.h44 : ℤ) - (ACC_BIAS : ℤ) - (acc.hl1.r44 : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2) ≤ htb.H44 s := by
          have h := (abs_le.mp (htb.hH44 (by intro h; cases h) s hs)).1
          push_cast at h ⊢; rw [sub_div] at h; rw [sub_div, sub_div]; linarith
        have h44_mul : M4 ≤ htb.H44 s * (δ 4) ^ 2 := by
          dsimp only [M4]; exact mul_le_mul_of_nonneg_right h44 (sq_nonneg _)
        have h24 := offDrop_sound (abs_le_bAbs_add (htb.hH24 (by intro h; cases h) s hs)) hP.d2_le hP.d4_le
        have h34 := offDrop_sound (abs_le_bAbs_add (htb.hH34 (by intro h; cases h) s hs)) hP.d3_le hP.d4_le
        have h03 := offDrop_sound (abs_le_bAbs_add (x := htb.H03 s) (a := acc.hl1.h03) (r := 0) (by rw [htb.hH03 (by intro h; cases h) s hs]; simp)) hP.d0_le hP.d3_le
        have h12 := offDrop_sound (abs_le_bAbs_add (x := htb.H12 s) (a := acc.hl1.h12) (r := 0) (by rw [htb.hH12 (by intro h; cases h) s hs]; simp)) hP.d1_le hP.d2_le
        have h04 := offDrop_sound (abs_le_bAbs_add (htb.hH04 (by intro h; cases h) s hs)) hP.d0_le hP.d4_le
        have h14 := offDrop_sound (abs_le_bAbs_add (htb.hH14 (by intro h; cases h) s hs)) hP.d1_le hP.d4_le
        have hsplit : (off1 : ℝ) / (W_INT : ℝ) ^ 2 =
            (offDrop acc.hl1.h24 acc.hl1.r24 P.h2 P.h4 : ℝ) / (W_INT : ℝ) ^ 2 +
            (offDrop acc.hl1.h34 acc.hl1.r34 P.h3 P.h4 : ℝ) / (W_INT : ℝ) ^ 2 +
            (offDrop acc.hl1.h03 0 P.h0 P.h3 : ℝ) / (W_INT : ℝ) ^ 2 +
            (offDrop acc.hl1.h12 0 P.h1 P.h2 : ℝ) / (W_INT : ℝ) ^ 2 +
            (offDrop acc.hl1.h04 acc.hl1.r04 P.h0 P.h4 : ℝ) / (W_INT : ℝ) ^ 2 +
            (offDrop acc.hl1.h14 acc.hl1.r14 P.h1 P.h4 : ℝ) / (W_INT : ℝ) ^ 2 := by
          dsimp only [off1]; push_cast; ring
        linarith
    have hL2 : M7 - 2 * ((off2 : ℝ) / (W_INT : ℝ) ^ 2) ≤
        ((fun k : LeafK => match k with
          | .l2 =>
            htb.H77 s * (δ 7) ^ 2 + 2 * (htb.H57 s * (δ 5 * δ 7) + htb.H67 s * (δ 6 * δ 7) +
              htb.H06 s * (δ 0 * δ 6) + htb.H15 s * (δ 1 * δ 5) + htb.H07 s * (δ 0 * δ 7) + htb.H17 s * (δ 1 * δ 7) +
              htb.H26 s * (δ 2 * δ 6) + htb.H35 s * (δ 3 * δ 5) + htb.H27 s * (δ 2 * δ 7) + htb.H37 s * (δ 3 * δ 7) +
              htb.H45 s * (δ 4 * δ 5) + htb.H46 s * (δ 4 * δ 6) + htb.H47 s * (δ 4 * δ 7))
          | _ => (0 : ℝ)) lk) := by
      cases lk with
      | l2 =>
        have h77 : ((((acc.hl2.h77 : ℤ) - (ACC_BIAS : ℤ) - (acc.hl2.r77 : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2) ≤ htb.H77 s := by
          have h := (abs_le.mp (htb.hH77 rfl s hs)).1
          push_cast at h ⊢; rw [sub_div] at h; rw [sub_div, sub_div]; linarith
        have h77_mul : M7 ≤ htb.H77 s * (δ 7) ^ 2 := by
          dsimp only [M7]; exact mul_le_mul_of_nonneg_right h77 (sq_nonneg _)
        have h57 := offDrop_sound (abs_le_bAbs_add (htb.hH57 rfl s hs)) hP.d5_le hP.d7_le
        have h67 := offDrop_sound (abs_le_bAbs_add (htb.hH67 rfl s hs)) hP.d6_le hP.d7_le
        have h06 := offDrop_sound (abs_le_bAbs_add (x := htb.H06 s) (a := acc.hl2.h06) (r := 0) (by rw [htb.hH06 rfl s hs]; simp)) hP.d0_le hP.d6_le
        have h15 := offDrop_sound (abs_le_bAbs_add (x := htb.H15 s) (a := acc.hl2.h15) (r := 0) (by rw [htb.hH15 rfl s hs]; simp)) hP.d1_le hP.d5_le
        have h07 := offDrop_sound (abs_le_bAbs_add (htb.hH07 rfl s hs)) hP.d0_le hP.d7_le
        have h17 := offDrop_sound (abs_le_bAbs_add (htb.hH17 rfl s hs)) hP.d1_le hP.d7_le
        have h26 := offDrop_sound (abs_le_bAbs_add (x := htb.H26 s) (a := acc.hl2.h26) (r := 0) (by rw [htb.hH26 rfl s hs]; simp)) hP.d2_le hP.d6_le
        have h35 := offDrop_sound (abs_le_bAbs_add (x := htb.H35 s) (a := acc.hl2.h35) (r := 0) (by rw [htb.hH35 rfl s hs]; simp)) hP.d3_le hP.d5_le
        have h27 := offDrop_sound (abs_le_bAbs_add (htb.hH27 rfl s hs)) hP.d2_le hP.d7_le
        have h37 := offDrop_sound (abs_le_bAbs_add (htb.hH37 rfl s hs)) hP.d3_le hP.d7_le
        have h45 := offDrop_sound (abs_le_bAbs_add (htb.hH45 rfl s hs)) hP.d4_le hP.d5_le
        have h46 := offDrop_sound (abs_le_bAbs_add (htb.hH46 rfl s hs)) hP.d4_le hP.d6_le
        have h47 := offDrop_sound (abs_le_bAbs_add (htb.hH47 rfl s hs)) hP.d4_le hP.d7_le
        have hsplit : (off2 : ℝ) / (W_INT : ℝ) ^ 2 =
            (offDrop acc.hl2.h57 acc.hl2.r57 P.h5 P.h7 : ℝ) / (W_INT : ℝ) ^ 2 +
            (offDrop acc.hl2.h67 acc.hl2.r67 P.h6 P.h7 : ℝ) / (W_INT : ℝ) ^ 2 +
            (offDrop acc.hl2.h06 0 P.h0 P.h6 : ℝ) / (W_INT : ℝ) ^ 2 +
            (offDrop acc.hl2.h15 0 P.h1 P.h5 : ℝ) / (W_INT : ℝ) ^ 2 +
            (offDrop acc.hl2.h07 acc.hl2.r07 P.h0 P.h7 : ℝ) / (W_INT : ℝ) ^ 2 +
            (offDrop acc.hl2.h17 acc.hl2.r17 P.h1 P.h7 : ℝ) / (W_INT : ℝ) ^ 2 +
            (offDrop acc.hl2.h26 0 P.h2 P.h6 : ℝ) / (W_INT : ℝ) ^ 2 +
            (offDrop acc.hl2.h35 0 P.h3 P.h5 : ℝ) / (W_INT : ℝ) ^ 2 +
            (offDrop acc.hl2.h27 acc.hl2.r27 P.h2 P.h7 : ℝ) / (W_INT : ℝ) ^ 2 +
            (offDrop acc.hl2.h37 acc.hl2.r37 P.h3 P.h7 : ℝ) / (W_INT : ℝ) ^ 2 +
            (offDrop acc.hl2.h45 acc.hl2.r45 P.h4 P.h5 : ℝ) / (W_INT : ℝ) ^ 2 +
            (offDrop acc.hl2.h46 acc.hl2.r46 P.h4 P.h6 : ℝ) / (W_INT : ℝ) ^ 2 +
            (offDrop acc.hl2.h47 acc.hl2.r47 P.h4 P.h7 : ℝ) / (W_INT : ℝ) ^ 2 := by
          dsimp only [off2]; push_cast; ring
        linarith
      | wedge | cut | l0 | l1 => simp [M7, off2]
    cases lk <;> dsimp only [M] at * <;> linarith
  have htay := taylor2_lb htb.hf1 htb.hf2 hM_le
  have hsum8 : ∑ k : Fin 8, htb.G k * δ k =
      htb.G 0 * δ 0 + htb.G 1 * δ 1 + htb.G 2 * δ 2 + htb.G 3 * δ 3 +
      htb.G 4 * δ 4 + htb.G 5 * δ 5 + htb.G 6 * δ 6 + htb.G 7 * δ 7 := by
    simp [Fin.sum_univ_eight]
  have hd0_b : -((d0 : ℝ) / (W_INT : ℝ) ^ 2) ≤ htb.G 0 * δ 0 :=
    linDrop_sound (abs_le_bAbs_add htb.hg0) hP.d0_le
  have hd1_b : -((d1 : ℝ) / (W_INT : ℝ) ^ 2) ≤ htb.G 1 * δ 1 :=
    linDrop_sound (abs_le_bAbs_add htb.hg1) hP.d1_le
  have hd2_b : -((d2 : ℝ) / (W_INT : ℝ) ^ 2) ≤ htb.G 2 * δ 2 := by
    rcases htb.hg2 with ⟨hlk, hz⟩ | ⟨hne, hg⟩
    · subst hlk; simp [d2, hz]
    · cases lk with
      | l0 => exact absurd rfl hne
      | wedge | cut | l1 | l2 => exact linDrop_sound (abs_le_bAbs_add hg) hP.d2_le
  have hd3_b : -((d3 : ℝ) / (W_INT : ℝ) ^ 2) ≤ htb.G 3 * δ 3 := by
    rcases htb.hg3 with ⟨hlk, hz⟩ | ⟨hne, hg⟩
    · subst hlk; simp [d3, hz]
    · cases lk with
      | l0 => exact absurd rfl hne
      | wedge | cut | l1 | l2 => exact linDrop_sound (abs_le_bAbs_add hg) hP.d3_le
  have hd5_b : -((d5 : ℝ) / (W_INT : ℝ) ^ 2) ≤ htb.G 5 * δ 5 := by
    rcases htb.hg5 with ⟨hne, hz⟩ | ⟨hlk, hg⟩
    · cases lk with
      | l2 => exact absurd rfl hne
      | wedge | cut | l0 | l1 => simp [d5, hz]
    · subst hlk; exact linDrop_sound (abs_le_bAbs_add hg) hP.d5_le
  have hd6_b : -((d6 : ℝ) / (W_INT : ℝ) ^ 2) ≤ htb.G 6 * δ 6 := by
    rcases htb.hg6 with ⟨hne, hz⟩ | ⟨hlk, hg⟩
    · cases lk with
      | l2 => exact absurd rfl hne
      | wedge | cut | l0 | l1 => simp [d6, hz]
    · subst hlk; exact linDrop_sound (abs_le_bAbs_add hg) hP.d6_le
  have hv1_b : (((v1 : ℝ) - (acc.valLb : ℝ)) / (W_INT : ℝ) ^ 2) ≤ htb.G 4 * δ 4 + (1 / 2) * M4 := by
    rcases htb.hg4 with ⟨hlk, hz⟩ | ⟨hne, hg⟩
    · subst hlk; simp [v1, M4, hz]
    · cases lk with
      | l0 => exact absurd rfl hne
      | wedge | cut | l1 | l2 =>
        dsimp only [v1, M4]
        have h := applyDiagTerm_sound (val := acc.valLb) hv1_pos (abs_le_bAbs_add hg) (le_refl _) hP.d4_le
        simpa [mul_assoc] using h
  have hv2_b : (((v2 : ℝ) - (v1 : ℝ)) / (W_INT : ℝ) ^ 2) ≤ htb.G 7 * δ 7 + (1 / 2) * M7 := by
    rcases htb.hg7 with ⟨hne, hz⟩ | ⟨hlk, hg⟩
    · cases lk with
      | l2 => exact absurd rfl hne
      | wedge | cut | l0 | l1 => simp [v2, M7, hz]
    · subst hlk
      dsimp only [v2, M7]
      have h := applyDiagTerm_sound (val := v1) hv2_pos (abs_le_bAbs_add hg) (le_refl _) hP.d7_le
      simpa [mul_assoc] using h
  have hfin_r : ((TARGET_2A_W2 * wsum : Nat) : ℝ) +
      ((d0 : ℝ) + (d1 : ℝ) + (d2 : ℝ) + (d3 : ℝ) + (d5 : ℝ) + (d6 : ℝ) + (off1 : ℝ) + (off2 : ℝ)) ≤
      (v2 : ℝ) - (ACC_BIAS : ℝ) := by
    have h1 : ((ACC_BIAS + (TARGET_2A_W2 * wsum + (((d0 + d1) + (d2 + d3)) + ((d5 + d6) + (off1 + off2)))) : Nat) : ℝ) ≤
        (v2 : ℝ) := by exact_mod_cast hfin
    push_cast at h1 ⊢; linarith
  have hfin_div : ((TARGET_2A_W2 * wsum : Nat) : ℝ) / (W_INT : ℝ) ^ 2 ≤
      ((v2 : ℝ) - (ACC_BIAS : ℝ)) / (W_INT : ℝ) ^ 2 -
      ((d0 : ℝ) / (W_INT : ℝ) ^ 2 + (d1 : ℝ) / (W_INT : ℝ) ^ 2 +
       (d2 : ℝ) / (W_INT : ℝ) ^ 2 + (d3 : ℝ) / (W_INT : ℝ) ^ 2 +
       (d5 : ℝ) / (W_INT : ℝ) ^ 2 + (d6 : ℝ) / (W_INT : ℝ) ^ 2 +
       (off1 : ℝ) / (W_INT : ℝ) ^ 2 + (off2 : ℝ) / (W_INT : ℝ) ^ 2) := by
    have h1 : ((TARGET_2A_W2 * wsum : Nat) : ℝ) / (W_INT : ℝ) ^ 2 +
        ((d0 : ℝ) + (d1 : ℝ) + (d2 : ℝ) + (d3 : ℝ) + (d5 : ℝ) + (d6 : ℝ) + (off1 : ℝ) + (off2 : ℝ)) / (W_INT : ℝ) ^ 2 ≤
        ((v2 : ℝ) - (ACC_BIAS : ℝ)) / (W_INT : ℝ) ^ 2 := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hfin_r (le_of_lt hW2_pos)
    have h2 : ((d0 : ℝ) + (d1 : ℝ) + (d2 : ℝ) + (d3 : ℝ) + (d5 : ℝ) + (d6 : ℝ) + (off1 : ℝ) + (off2 : ℝ)) / (W_INT : ℝ) ^ 2 =
        (d0 : ℝ) / (W_INT : ℝ) ^ 2 + (d1 : ℝ) / (W_INT : ℝ) ^ 2 +
        (d2 : ℝ) / (W_INT : ℝ) ^ 2 + (d3 : ℝ) / (W_INT : ℝ) ^ 2 +
        (d5 : ℝ) / (W_INT : ℝ) ^ 2 + (d6 : ℝ) / (W_INT : ℝ) ^ 2 +
        (off1 : ℝ) / (W_INT : ℝ) ^ 2 + (off2 : ℝ) / (W_INT : ℝ) ^ 2 := by ring
    linarith
  have hv_tele : ((v2 : ℝ) - (ACC_BIAS : ℝ)) / (W_INT : ℝ) ^ 2 =
      (((acc.valLb : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 +
      ((v1 : ℝ) - (acc.valLb : ℝ)) / (W_INT : ℝ) ^ 2 +
      ((v2 : ℝ) - (v1 : ℝ)) / (W_INT : ℝ) ^ 2 := by push_cast; ring
  have hM_def : (1 / 2) * M = (1 / 2) * M4 + (1 / 2) * M7 -
      (off1 : ℝ) / (W_INT : ℝ) ^ 2 - (off2 : ℝ) / (W_INT : ℝ) ^ 2 := by dsimp only [M]; ring
  rw [htb.hf'0, hsum8, hM_def] at htay
  linarith [htb.hval]

end C13b
