/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license as described in the file LICENSE.
-/
module

public import C13b.Defs
import C13b.Cert.Master

/-!
# Main Lower Bound Theorems for Lebesgue's Convex Universal Covering Constant (`C_13b > 1671/2000`)

Combines:
1. Symmetry reduction (`reduce_weak_universal_cover`): normalizes any convex set `K` covering all
   convex compact planar sets of exact unit diameter so that `disk ⊆ K'`, unrotated `t3 + B_3 ⊆ K'`
   with `t3` in the first `60°` wedge `0 ≤ y3 ≤ √3 x3`, `t5 + e^{i φ5} B_5 ⊆ K'` with
   `φ5 ∈ [0, 2π/5)`, and `t7 + e^{i φ7} B_7 ⊆ K'` with `φ7 ∈ [0, 2π/7)`.
2. Analytic + 2D far-translation cutoffs (`far_cutoff_b3`, `far_cutoff_b5`, `far_cutoff_b7`):
   if `‖t3‖ ≥ 69632 / 2^20`, `‖t5‖ ≥ 69632 / 2^20`, or `‖t7‖ ≥ 65536 / 2^20`, then
   `volume K' ≥ 167101 / 200000`.
3. Exact 8D branch-and-bound certificate (`C13b.Cert.rootBox_bound`):
   for every remaining configuration inside the compact root box (Weierstrass-parameterized via
   `u5 = tan(φ5/2) ∈ [0, 761856/2^20]` and `u7 = tan(φ7/2) ∈ [0, 507904/2^20]`),
   `volume K' ≥ 167101 / 200000`.
4. Strict inequality `1671 / 2000 < 167101 / 200000 ≤ volume K` and infimum over `coverAreas`.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace C13b

/-- Certified quantitative lower bound `volume K ≥ 167101 / 200000 = 0.835505` for every convex set
covering all convex compact planar sets of exact diameter `1`. -/
theorem weak_universal_cover_volume_ge (K : Set Plane) (hK : IsWeakConvexUniversalCover K) :
    ENNReal.ofReal ((167101 : ℝ) / 200000) ≤ volume K := by
  obtain ⟨K', t3, t5, t7, φ5, φ7, hK'_conv, hK'_vol, hK'_D, hK'_B3, hK'_B5, hK'_B7,
    ht3_re, ht3_im, ht3_wedge, hφ5_0, hφ5_lt, hφ7_0, hφ7_lt⟩ := reduce_weak_universal_cover hK
  rw [← hK'_vol]
  by_cases h3 : (R3_INT : ℝ) / (S_INT : ℝ) ≤ ‖t3‖
  · have hB3' : (fun z => t3 + unitVec 0 * z) '' reuleaux 3 ⊆ K' := by
      simpa [unitVec_zero] using hK'_B3
    exact far_cutoff_b3 hK'_conv hK'_D hB3' h3
  by_cases h5 : (R5_INT : ℝ) / (S_INT : ℝ) ≤ ‖t5‖
  · exact far_cutoff_b5 hK'_conv hK'_D hK'_B5 h5
  by_cases h7 : (R7_INT : ℝ) / (S_INT : ℝ) ≤ ‖t7‖
  · exact far_cutoff_b7 hK'_conv hK'_D hK'_B7 h7
  push Not at h3 h5 h7
  -- Inside the compact 8D root box: parameterize via Weierstrass half-angle tangents
  let p : Param8D :=
    ⟨t3.re, t3.im, t5.re, t5.im, Real.tan (φ5 / 2), t7.re, t7.im, Real.tan (φ7 / 2)⟩
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hphi5_eq : p.phi5 = φ5 := by
    dsimp only [Param8D.phi5, p]
    rw [Real.arctan_tan (by linarith) (by linarith)]
    ring
  have hphi7_eq : p.phi7 = φ7 := by
    dsimp only [Param8D.phi7, p]
    rw [Real.arctan_tan (by linarith) (by linarith)]
    ring
  have hCov : CoversCore K' p := by
    refine ⟨hK'_conv, hK'_D, ?_, ?_, ?_, ht3_re, ht3_im, ht3_wedge⟩
    · simpa [Param8D.t3, p] using hK'_B3
    · simpa [Param8D.t5, p, hphi5_eq] using hK'_B5
    · simpa [Param8D.t7, p, hphi7_eq] using hK'_B7
  -- Coordinate bounds for `InBox 1048576 1048576 978944 978944 1048576 983040 983040 1048576
  --                              1118208 1110016 1118208 1118208 1810432 1114112 1114112 1556480 p`
  have hS_pos : (0 : ℝ) < (S_INT : ℝ) := by unfold S_INT; norm_num
  have hR3_val : (R3_INT : ℝ) / (S_INT : ℝ) = boxCoord 1118208 := by
    unfold boxCoord BOX_BIAS R3_INT S_INT; norm_num
  have hR5_val : (R5_INT : ℝ) / (S_INT : ℝ) = boxCoord 1118208 := by
    unfold boxCoord BOX_BIAS R5_INT S_INT; norm_num
  have hR7_val : (R7_INT : ℝ) / (S_INT : ℝ) = boxCoord 1114112 := by
    unfold boxCoord BOX_BIAS R7_INT S_INT; norm_num
  have hzero_box : boxCoord 1048576 = 0 := by unfold boxCoord BOX_BIAS S_INT; norm_num
  have hnegR5 : boxCoord 978944 = -((R5_INT : ℝ) / (S_INT : ℝ)) := by
    unfold boxCoord BOX_BIAS R5_INT S_INT; norm_num
  have hnegR7 : boxCoord 983040 = -((R7_INT : ℝ) / (S_INT : ℝ)) := by
    unfold boxCoord BOX_BIAS R7_INT S_INT; norm_num
  have ht3_re_le : t3.re ≤ boxCoord 1118208 := by
    rw [← hR3_val]
    exact le_trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm t3)) (le_of_lt h3)
  have ht3_im_le : t3.im ≤ boxCoord 1110016 := by
    have hnorm_sq : t3.re ^ 2 + t3.im ^ 2 = ‖t3‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hw_sq : t3.im ^ 2 ≤ 3 * t3.re ^ 2 := by
      have h1 : t3.im ^ 2 ≤ (Real.sqrt 3 * t3.re) ^ 2 := by
        nlinarith [ht3_im, ht3_wedge]
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h1
      exact h1
    have h4im : 4 * t3.im ^ 2 ≤ 3 * ‖t3‖ ^ 2 := by linarith
    have hnorm_lt : ‖t3‖ ^ 2 < ((R3_INT : ℝ) / (S_INT : ℝ)) ^ 2 := by
      nlinarith [norm_nonneg t3, h3]
    have hnum : 3 * ((R3_INT : ℝ) / (S_INT : ℝ)) ^ 2 < 4 * (boxCoord 1110016) ^ 2 := by
      unfold boxCoord BOX_BIAS R3_INT S_INT; norm_num
    have hbox_nn : 0 ≤ boxCoord 1110016 := by unfold boxCoord BOX_BIAS S_INT; norm_num
    nlinarith
  have ht5_re_ge : boxCoord 978944 ≤ t5.re := by
    rw [hnegR5]
    have h := (abs_le.mp (le_trans (Complex.abs_re_le_norm t5) (le_of_lt h5))).1
    linarith
  have ht5_re_le : t5.re ≤ boxCoord 1118208 := by
    rw [← hR5_val]
    exact le_trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm t5)) (le_of_lt h5)
  have ht5_im_ge : boxCoord 978944 ≤ t5.im := by
    rw [hnegR5]
    have h := (abs_le.mp (le_trans (Complex.abs_im_le_norm t5) (le_of_lt h5))).1
    linarith
  have ht5_im_le : t5.im ≤ boxCoord 1118208 := by
    rw [← hR5_val]
    exact le_trans (le_trans (le_abs_self _) (Complex.abs_im_le_norm t5)) (le_of_lt h5)
  have hu5_ge : boxCoord 1048576 ≤ Real.tan (φ5 / 2) := by
    rw [hzero_box]
    exact Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)
  have hu5_le : Real.tan (φ5 / 2) ≤ boxCoord 1810432 := by
    have hmono : Real.tan (φ5 / 2) ≤ Real.tan (Real.pi / 5) :=
      le_of_lt (Real.strictMonoOn_tan (Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩)
        (Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩) (by linarith))
    have hnum : (93 : ℝ) / 128 = boxCoord 1810432 := by unfold boxCoord BOX_BIAS S_INT; norm_num
    linarith [tan_pi_div_five_lt]
  have ht7_re_ge : boxCoord 983040 ≤ t7.re := by
    rw [hnegR7]
    have h := (abs_le.mp (le_trans (Complex.abs_re_le_norm t7) (le_of_lt h7))).1
    linarith
  have ht7_re_le : t7.re ≤ boxCoord 1114112 := by
    rw [← hR7_val]
    exact le_trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm t7)) (le_of_lt h7)
  have ht7_im_ge : boxCoord 983040 ≤ t7.im := by
    rw [hnegR7]
    have h := (abs_le.mp (le_trans (Complex.abs_im_le_norm t7) (le_of_lt h7))).1
    linarith
  have ht7_im_le : t7.im ≤ boxCoord 1114112 := by
    rw [← hR7_val]
    exact le_trans (le_trans (le_abs_self _) (Complex.abs_im_le_norm t7)) (le_of_lt h7)
  have hu7_ge : boxCoord 1048576 ≤ Real.tan (φ7 / 2) := by
    rw [hzero_box]
    exact Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)
  have hu7_le : Real.tan (φ7 / 2) ≤ boxCoord 1556480 := by
    have hmono : Real.tan (φ7 / 2) ≤ Real.tan (Real.pi / 7) :=
      le_of_lt (Real.strictMonoOn_tan (Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩)
        (Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩) (by linarith))
    have hnum : (482 : ℝ) / 1000 ≤ boxCoord 1556480 := by unfold boxCoord BOX_BIAS S_INT; norm_num
    linarith [tan_pi_div_seven_lt]
  have hp_box : InBox 1048576 1048576 978944 978944 1048576 983040 983040 1048576
                      1118208 1110016 1118208 1118208 1810432 1114112 1114112 1556480 p :=
    ⟨by rw [hzero_box]; exact ht3_re, ht3_re_le,
     by rw [hzero_box]; exact ht3_im, ht3_im_le,
     ht5_re_ge, ht5_re_le, ht5_im_ge, ht5_im_le, hu5_ge, hu5_le,
     ht7_re_ge, ht7_re_le, ht7_im_ge, ht7_im_le, hu7_ge, hu7_le⟩
  exact C13b.Cert.rootBox_bound hCov hp_box

/-- Unconditional strict lower bound for every convex set covering all convex compact planar sets
of diameter exactly `1`: `volume K > 1671 / 2000 = 0.8355`. -/
theorem weak_universal_cover_lb (K : Set Plane) (hK : IsWeakConvexUniversalCover K) :
    ENNReal.ofReal (1671 / 2000 : ℝ) < volume K := by
  have hge := weak_universal_cover_volume_ge K hK
  have hlt : ENNReal.ofReal (1671 / 2000 : ℝ) < ENNReal.ofReal ((167101 : ℝ) / 200000) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  exact lt_of_lt_of_le hlt hge

/-- Every convex universal cover (covering all sets of diameter `≤ 1`) is a weak convex universal
cover (covering all convex compact sets of diameter `= 1`). -/
theorem isWeakConvexUniversalCover_of_isConvexUniversalCover {K : Set Plane}
    (hK : IsConvexUniversalCover K) : IsWeakConvexUniversalCover K :=
  ⟨hK.1, fun S _ _ hS => hK.2 S hS.1⟩

/-- Unconditional lower bound for Lebesgue's convex universal covering constant `C_{13b}`:
`1671 / 2000 = 0.8355 < C_{13b}` (and `1671 / 2000 ≤ C_{13b}`). -/
theorem lebesgue_universal_cover_lb :
    ENNReal.ofReal (1671 / 2000 : ℝ) ≤ lebesgueUniversalCoverConst ∧
    ENNReal.ofReal (1671 / 2000 : ℝ) < lebesgueUniversalCoverConst := by
  have hge : ENNReal.ofReal ((167101 : ℝ) / 200000) ≤ lebesgueUniversalCoverConst := by
    apply le_sInf
    rintro a ⟨K, hK, rfl⟩
    exact weak_universal_cover_volume_ge K (isWeakConvexUniversalCover_of_isConvexUniversalCover hK)
  have hlt : ENNReal.ofReal (1671 / 2000 : ℝ) < ENNReal.ofReal ((167101 : ℝ) / 200000) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hstrict : ENNReal.ofReal (1671 / 2000 : ℝ) < lebesgueUniversalCoverConst :=
    lt_of_lt_of_le hlt hge
  exact ⟨le_of_lt hstrict, hstrict⟩

end C13b
