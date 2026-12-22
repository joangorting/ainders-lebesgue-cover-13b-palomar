/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license as described in the file LICENSE.
-/
module

public import C13b.VertTable
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Planar Isometries, Dihedral Symmetry Reduction, and Weierstrass Parametrization

Proves:
1. Classification of Euclidean isometries `g : ℂ ≃ᵢ ℂ` as rigid motions `z ↦ e^{iθ} z + t`
   or `z ↦ e^{iθ} star z + t`, preserving convexity and 2D Lebesgue measure `volume`.
2. Dihedral `D_n` wedge reduction moving any translation vector `t` into the fundamental wedge
   `0 ≤ x ∧ 0 ≤ y ≤ tan(π / n) * x` while preserving `disk`, `reuleaux n`, and `volume`.
3. Reduction from `IsWeakConvexUniversalCover K` to the normalized 4-body configuration
   `{D, B_3 + t_3, e^{i φ_5} B_5 + t_5, e^{i φ_7} B_7 + t_7}` with `t_3` in the `D_3` wedge
   and `φ_5 ∈ [0, 2π/5)`, `φ_7 ∈ [0, 2π/7)`.
4. Exact Weierstrass half-angle identities `u = tan(φ / 2)` and the Lipschitz bound on `2 arctan u`.
-/

@[expose] public section

open Set Metric MeasureTheory Complex Real
open scoped ENNReal

namespace C13b

-- ============================================================================
-- Section 1: Classification of Planar Isometries & Measure/Convexity Preservation
-- ============================================================================

/-- Every planar isometry `g : ℂ ≃ᵢ ℂ` is either a rotation-translation `z ↦ e^{iθ} z + t`
or a reflection-translation `z ↦ e^{iθ} star z + t`. -/
lemma isometry_plane_form (g : Plane ≃ᵢ Plane) :
    (∃ θ : ℝ, ∃ t : ℂ, ∀ z : ℂ, g z = unitVec θ * z + t) ∨
    (∃ θ : ℝ, ∃ t : ℂ, ∀ z : ℂ, g z = unitVec θ * star z + t) := by
  set t := g 0
  let f : ℂ → ℂ := fun z => g z - t
  have hf0 : f 0 = 0 := by simp [f, t]
  have hf_dist : ∀ x y : ℂ, ‖f x - f y‖ = ‖x - y‖ := by
    intro x y
    have : f x - f y = g x - g y := by simp [f]
    rw [this, ← dist_eq_norm, ← dist_eq_norm, g.dist_eq]
  have hf_norm : ∀ x : ℂ, ‖f x‖ = ‖x‖ := by
    intro x
    simpa [hf0] using hf_dist x 0
  set u := f 1
  set v := f Complex.I
  have hu : ‖u‖ = 1 := by simpa [u] using hf_norm 1
  have hv : ‖v‖ = 1 := by simpa [v] using hf_norm Complex.I
  have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
    rw [Complex.sq_norm, Complex.normSq_apply] at h1; linarith
  have hv2 : v.re ^ 2 + v.im ^ 2 = 1 := by
    have h1 : ‖v‖ ^ 2 = 1 := by rw [hv]; norm_num
    rw [Complex.sq_norm, Complex.normSq_apply] at h1; linarith
  have huv_dot : u.re * v.re + u.im * v.im = 0 := by
    have h1 : ‖u - v‖ ^ 2 = 2 := by
      have hd := hf_dist 1 Complex.I
      have h1I : ‖(1 : ℂ) - Complex.I‖ ^ 2 = 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
      simpa [u, v, hd] using h1I
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    simp only [Complex.sub_re, Complex.sub_im] at h1
    nlinarith
  have hfz : ∀ z : ℂ, f z = (z.re : ℂ) * u + (z.im : ℂ) * v := by
    intro z
    have hdu : (f z).re * u.re + (f z).im * u.im = z.re := by
      have h1 : ‖f z - u‖ ^ 2 = ‖z - 1‖ ^ 2 := by rw [hf_dist z 1]
      have h2 : ‖f z‖ ^ 2 = ‖z‖ ^ 2 := by rw [hf_norm z]
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h1 h2
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at h1
      nlinarith
    have hdv : (f z).re * v.re + (f z).im * v.im = z.im := by
      have h1 : ‖f z - v‖ ^ 2 = ‖z - Complex.I‖ ^ 2 := by rw [hf_dist z Complex.I]
      have h2 : ‖f z‖ ^ 2 = ‖z‖ ^ 2 := by rw [hf_norm z]
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h1 h2
      simp only [Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im] at h1
      nlinarith
    have hdet : (u.re * v.im - u.im * v.re) ^ 2 = 1 := by
      have hid : (u.re * v.im - u.im * v.re) ^ 2 + (u.re * v.re + u.im * v.im) ^ 2 =
          (u.re ^ 2 + u.im ^ 2) * (v.re ^ 2 + v.im ^ 2) := by ring
      rw [hu2, hv2, huv_dot] at hid; linarith
    have hdet_ne : u.re * v.im - u.im * v.re ≠ 0 := by
      intro h0; rw [h0] at hdet; norm_num at hdet
    have hd_u : ((f z).re - (z.re * u.re + z.im * v.re)) * u.re +
        ((f z).im - (z.re * u.im + z.im * v.im)) * u.im = 0 := by
      have hid : ((f z).re - (z.re * u.re + z.im * v.re)) * u.re +
          ((f z).im - (z.re * u.im + z.im * v.im)) * u.im =
          ((f z).re * u.re + (f z).im * u.im) - z.re * (u.re ^ 2 + u.im ^ 2) -
          z.im * (u.re * v.re + u.im * v.im) := by ring
      rw [hid, hdu, hu2, huv_dot]; ring
    have hd_v : ((f z).re - (z.re * u.re + z.im * v.re)) * v.re +
        ((f z).im - (z.re * u.im + z.im * v.im)) * v.im = 0 := by
      have hid : ((f z).re - (z.re * u.re + z.im * v.re)) * v.re +
          ((f z).im - (z.re * u.im + z.im * v.im)) * v.im =
          ((f z).re * v.re + (f z).im * v.im) - z.re * (u.re * v.re + u.im * v.im) -
          z.im * (v.re ^ 2 + v.im ^ 2) := by ring
      rw [hid, hdv, hv2, huv_dot]; ring
    have hre0 : (f z).re - (z.re * u.re + z.im * v.re) = 0 := by
      have hlin : (u.re * v.im - u.im * v.re) * ((f z).re - (z.re * u.re + z.im * v.re)) =
          v.im * (((f z).re - (z.re * u.re + z.im * v.re)) * u.re +
                  ((f z).im - (z.re * u.im + z.im * v.im)) * u.im) -
          u.im * (((f z).re - (z.re * u.re + z.im * v.re)) * v.re +
                  ((f z).im - (z.re * u.im + z.im * v.im)) * v.im) := by ring
      rw [hd_u, hd_v] at hlin
      exact (mul_eq_zero.mp (by linarith)).resolve_left hdet_ne
    have him0 : (f z).im - (z.re * u.im + z.im * v.im) = 0 := by
      have hlin : (u.re * v.im - u.im * v.re) * ((f z).im - (z.re * u.im + z.im * v.im)) =
          u.re * (((f z).re - (z.re * u.re + z.im * v.re)) * v.re +
                  ((f z).im - (z.re * u.im + z.im * v.im)) * v.im) -
          v.re * (((f z).re - (z.re * u.re + z.im * v.re)) * u.re +
                  ((f z).im - (z.re * u.im + z.im * v.im)) * u.im) := by ring
      rw [hd_u, hd_v] at hlin
      exact (mul_eq_zero.mp (by linarith)).resolve_left hdet_ne
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      linarith
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      linarith
  have hu_unit : unitVec u.arg = u := by
    have hmul := Complex.norm_mul_exp_arg_mul_I u
    rw [hu] at hmul
    simpa [unitVec] using hmul
  have hv_cases : v = Complex.I * u ∨ v = -Complex.I * u := by
    have hdet : (u.re * v.im - u.im * v.re) ^ 2 = 1 := by
      have hid : (u.re * v.im - u.im * v.re) ^ 2 + (u.re * v.re + u.im * v.im) ^ 2 =
          (u.re ^ 2 + u.im ^ 2) * (v.re ^ 2 + v.im ^ 2) := by ring
      rw [hu2, hv2, huv_dot] at hid; linarith
    have hprod : (v.re + u.im) ^ 2 + (v.im - u.re) ^ 2 = 0 ∨
        (v.re - u.im) ^ 2 + (v.im + u.re) ^ 2 = 0 := by
      rcases sq_eq_one_iff.mp hdet with h1 | h1
      · left
        have : (v.re + u.im) ^ 2 + (v.im - u.re) ^ 2 =
            (u.re ^ 2 + u.im ^ 2) + (v.re ^ 2 + v.im ^ 2) - 2 * (u.re * v.im - u.im * v.re) := by ring
        linarith
      · right
        have : (v.re - u.im) ^ 2 + (v.im + u.re) ^ 2 =
            (u.re ^ 2 + u.im ^ 2) + (v.re ^ 2 + v.im ^ 2) + 2 * (u.re * v.im - u.im * v.re) := by ring
        linarith
    rcases hprod with h1 | h1
    · left
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
        nlinarith [sq_nonneg (v.re + u.im), sq_nonneg (v.im - u.re)]
      · simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul]
        nlinarith [sq_nonneg (v.re + u.im), sq_nonneg (v.im - u.re)]
    · right
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im, zero_mul, neg_mul, one_mul]
        nlinarith [sq_nonneg (v.re - u.im), sq_nonneg (v.im + u.re)]
      · simp only [Complex.mul_im, Complex.neg_im, Complex.I_re, Complex.I_im, zero_mul, neg_mul, one_mul]
        nlinarith [sq_nonneg (v.re - u.im), sq_nonneg (v.im + u.re)]
  rcases hv_cases with hv1 | hv2
  · left
    refine ⟨u.arg, t, fun z => ?_⟩
    have h1 := hfz z
    rw [hv1, ← hu_unit] at h1
    have h2 : g z = f z + t := by simp [f]
    rw [h2, h1]
    have h3 : (z.re : ℂ) * unitVec u.arg + (z.im : ℂ) * (Complex.I * unitVec u.arg) =
        unitVec u.arg * z := by
      calc (z.re : ℂ) * unitVec u.arg + (z.im : ℂ) * (Complex.I * unitVec u.arg)
          = unitVec u.arg * ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by ring
        _ = unitVec u.arg * z := by rw [Complex.re_add_im]
    rw [h3]
  · right
    refine ⟨u.arg, t, fun z => ?_⟩
    have h1 := hfz z
    rw [hv2, ← hu_unit] at h1
    have h2 : g z = f z + t := by simp [f]
    rw [h2, h1]
    have h3 : (z.re : ℂ) * unitVec u.arg + (z.im : ℂ) * (-Complex.I * unitVec u.arg) =
        unitVec u.arg * star z := by
      apply Complex.ext <;> simp <;> ring
    rw [h3]

lemma convex_image_rot_trans {K : Set Plane} (hK : Convex ℝ K) (θ : ℝ) (t : ℂ) :
    Convex ℝ ((fun z : ℂ => unitVec θ * z + t) '' K) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hK hx hy ha hb hab, ?_⟩
  simp only [Complex.real_smul]
  have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  calc unitVec θ * ((a : ℂ) * x + (b : ℂ) * y) + t
      = (a : ℂ) * (unitVec θ * x) + (b : ℂ) * (unitVec θ * y) + ((a : ℂ) + (b : ℂ)) * t := by
        rw [hab', one_mul]; ring
    _ = (a : ℂ) * (unitVec θ * x + t) + (b : ℂ) * (unitVec θ * y + t) := by ring

lemma convex_image_conj {K : Set Plane} (hK : Convex ℝ K) :
    Convex ℝ ((star : ℂ → ℂ) '' K) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hK hx hy ha hb hab, ?_⟩
  simp [Complex.real_smul]

lemma volume_image_add_left' (c : ℂ) (s : Set ℂ) :
    volume ((fun z : ℂ => c + z) '' s) = volume s := by
  have heq : (fun z : ℂ => c + z) '' s = (fun w : ℂ => (-c) + w) ⁻¹' s := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; simpa [Set.mem_preimage] using hz
    · intro hw; exact ⟨(-c) + w, hw, by ring⟩
  rw [heq, measure_preimage_add]

lemma volume_image_rot_trans (θ : ℝ) (t : ℂ) (K : Set Plane) :
    volume ((fun z : ℂ => unitVec θ * z + t) '' K) = volume K := by
  have heq : (fun z : ℂ => unitVec θ * z + t) '' K =
      (fun w : ℂ => t + w) '' (triLinear (unitVec θ) (Complex.I * unitVec θ) '' K) := by
    rw [← Set.image_comp]
    congr 1; ext z
    simp only [Function.comp_apply, triLinear_apply]
    have h : (z.re : ℂ) * unitVec θ + (z.im : ℂ) * (Complex.I * unitVec θ) = unitVec θ * z := by
      calc (z.re : ℂ) * unitVec θ + (z.im : ℂ) * (Complex.I * unitVec θ)
          = unitVec θ * ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by ring
        _ = unitVec θ * z := by rw [Complex.re_add_im]
    rw [h, add_comm]
  rw [heq, volume_image_add_left', Measure.addHaar_image_linearMap, det_triLinear]
  have hdet : cross2 (unitVec θ) (Complex.I * unitVec θ) = 1 := by
    unfold cross2
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, unitVec_re, unitVec_im,
               zero_mul, one_mul, zero_sub]
    have := Real.cos_sq_add_sin_sq θ
    nlinarith
  rw [hdet, abs_one, ENNReal.ofReal_one, one_mul]

lemma volume_image_conj (K : Set Plane) :
    volume ((star : ℂ → ℂ) '' K) = volume K := by
  have heq : (star : ℂ → ℂ) '' K = triLinear 1 (-Complex.I) '' K := by
    congr 1; ext z
    rw [triLinear_apply]
    apply Complex.ext <;> simp
  rw [heq, Measure.addHaar_image_linearMap, det_triLinear]
  have hdet : cross2 (1 : ℂ) (-Complex.I) = -1 := by unfold cross2; simp
  rw [hdet, abs_neg, abs_one, ENNReal.ofReal_one, one_mul]

-- ============================================================================
-- Section 2: Exact Tangent Bounds & Weierstrass Half-Angle Parametrization
-- ============================================================================

lemma tan_pi_div_three_eq : Real.tan (Real.pi / 3) = Real.sqrt 3 := Real.tan_pi_div_three

lemma sqrt_three_lt : Real.sqrt 3 < (1733 : ℝ) / 1000 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

lemma tan_pi_div_five_lt : Real.tan (Real.pi / 5) < (93 : ℝ) / 128 := by
  set θ := Real.pi / 10
  set s := Real.sin θ
  set c := Real.cos θ
  have hsc : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hθ_pos : 0 < θ := by unfold θ; positivity
  have hθ_lt : θ < Real.pi / 2 := by unfold θ; linarith [Real.pi_pos]
  have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  have hs_lt1 : s < 1 := by
    have : Real.sin θ < Real.sin (Real.pi / 2) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (le_refl _) hθ_lt
    rwa [Real.sin_pi_div_two] at this
  have hsin5 : Real.sin (5 * θ) = 1 := by
    have : 5 * θ = Real.pi / 2 := by unfold θ; ring
    rw [this, Real.sin_pi_div_two]
  have hcheb5 : Real.sin (5 * θ) = 16 * s ^ 5 - 20 * s ^ 3 + 5 * s := by
    have h2s : Real.sin (2 * θ) = 2 * s * c := Real.sin_two_mul θ
    have h2c : Real.cos (2 * θ) = 1 - 2 * s ^ 2 := by rw [Real.cos_two_mul]; linarith
    have h3s : Real.sin (3 * θ) = 3 * s - 4 * s ^ 3 := by
      have : 3 * θ = 2 * θ + θ := by ring
      rw [this, Real.sin_add, h2s, h2c]
      have : 2 * s * c * c = 2 * s * c ^ 2 := by ring
      nlinarith
    have h3c : Real.cos (3 * θ) = c * (1 - 4 * s ^ 2) := by
      have : 3 * θ = 2 * θ + θ := by ring
      rw [this, Real.cos_add, h2s, h2c]; ring
    have h5 : 5 * θ = 3 * θ + 2 * θ := by ring
    rw [h5, Real.sin_add, h3s, h3c, h2s, h2c]
    have hcc : c * (1 - 4 * s ^ 2) * (2 * s * c) = 2 * s * (1 - 4 * s ^ 2) * c ^ 2 := by ring
    rw [hcc, show c ^ 2 = 1 - s ^ 2 by linarith]; ring
  have hpoly5 : 4 * s ^ 2 + 2 * s - 1 = 0 := by
    have hfac : (s - 1) * (4 * s ^ 2 + 2 * s - 1) ^ 2 = 0 := by
      have : (s - 1) * (4 * s ^ 2 + 2 * s - 1) ^ 2 = 16 * s ^ 5 - 20 * s ^ 3 + 5 * s - 1 := by ring
      linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hfac).resolve_left (by linarith))
  have hs_lo : (309016 : ℝ) / 1000000 < s := by nlinarith
  have hs_hi : s < (309018 : ℝ) / 1000000 := by nlinarith
  have hc_hi : c < (951057 : ℝ) / 1000000 := by nlinarith
  have harg : Real.pi / 5 = 2 * θ := by unfold θ; ring
  rw [harg, Real.tan_eq_sin_div_cos, Real.sin_two_mul, Real.cos_two_mul]
  change 2 * s * c / (2 * c ^ 2 - 1) < 93 / 128
  have hden_pos : 0 < 2 * c ^ 2 - 1 := by nlinarith only [hs_pos, hs_hi, hsc]
  rw [div_lt_iff₀ hden_pos]
  nlinarith only [hs_lo, hs_hi, hc_hi, hs_pos, hc_pos, hsc]

lemma tan_pi_div_seven_lt : Real.tan (Real.pi / 7) < (482 : ℝ) / 1000 := by
  set θ := Real.pi / 14
  set s := Real.sin θ
  set c := Real.cos θ
  have hsc : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hθ_pos : 0 < θ := by unfold θ; positivity
  have hθ_lt6 : θ < Real.pi / 6 := by unfold θ; linarith [Real.pi_pos]
  have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs_lt_half : s < 1 / 2 := by
    have : Real.sin θ < Real.sin (Real.pi / 6) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hθ_lt6
    rwa [Real.sin_pi_div_six] at this
  have hsin7 : Real.sin (7 * θ) = 1 := by
    have : 7 * θ = Real.pi / 2 := by unfold θ; ring
    rw [this, Real.sin_pi_div_two]
  have h2s : Real.sin (2 * θ) = 2 * s * c := Real.sin_two_mul θ
  have h2c : Real.cos (2 * θ) = 1 - 2 * s ^ 2 := by rw [Real.cos_two_mul]; linarith
  have h3s : Real.sin (3 * θ) = 3 * s - 4 * s ^ 3 := by
    have : 3 * θ = 2 * θ + θ := by ring
    rw [this, Real.sin_add, h2s, h2c]
    have : 2 * s * c * c = 2 * s * c ^ 2 := by ring
    nlinarith
  have h3c : Real.cos (3 * θ) = c * (1 - 4 * s ^ 2) := by
    have : 3 * θ = 2 * θ + θ := by ring
    rw [this, Real.cos_add, h2s, h2c]; ring
  have h4s : Real.sin (4 * θ) = 4 * s * c * (1 - 2 * s ^ 2) := by
    have : 4 * θ = 2 * (2 * θ) := by ring
    rw [this, Real.sin_two_mul, h2s, h2c]; ring
  have h4c : Real.cos (4 * θ) = 1 - 8 * s ^ 2 + 8 * s ^ 4 := by
    have : 4 * θ = 2 * (2 * θ) := by ring
    rw [this, Real.cos_two_mul, h2c]; ring
  have hcheb7 : Real.sin (7 * θ) = -64 * s ^ 7 + 112 * s ^ 5 - 56 * s ^ 3 + 7 * s := by
    have h7 : 7 * θ = 4 * θ + 3 * θ := by ring
    rw [h7, Real.sin_add, h4s, h4c, h3s, h3c]
    have hcc : 4 * s * c * (1 - 2 * s ^ 2) * (c * (1 - 4 * s ^ 2)) =
        4 * s * (1 - 2 * s ^ 2) * (1 - 4 * s ^ 2) * c ^ 2 := by ring
    rw [hcc, show c ^ 2 = 1 - s ^ 2 by linarith]; ring
  have hpoly7 : 8 * s ^ 3 - 4 * s ^ 2 - 4 * s + 1 = 0 := by
    have hfac : (s + 1) * (8 * s ^ 3 - 4 * s ^ 2 - 4 * s + 1) ^ 2 = 0 := by
      have : (s + 1) * (8 * s ^ 3 - 4 * s ^ 2 - 4 * s + 1) ^ 2 =
          64 * s ^ 7 - 112 * s ^ 5 + 56 * s ^ 3 - 7 * s + 1 := by ring
      linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hfac).resolve_left (by linarith))
  have hP_dec : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 / 2 → 0 ≤ b → b ≤ 1 / 2 → a < b →
      (8 * b ^ 3 - 4 * b ^ 2 - 4 * b + 1) < (8 * a ^ 3 - 4 * a ^ 2 - 4 * a + 1) := by
    intro a b ha0 ha1 hb0 hb1 hab
    have hfac : (8 * b ^ 3 - 4 * b ^ 2 - 4 * b + 1) - (8 * a ^ 3 - 4 * a ^ 2 - 4 * a + 1) =
        4 * (b - a) * ((2 * a ^ 2 - a) + (2 * b ^ 2 - b) + (2 * a * b - 1)) := by ring
    have h1 : 2 * a ^ 2 - a ≤ 0 := by nlinarith
    have h2 : 2 * b ^ 2 - b ≤ 0 := by nlinarith
    have h3 : 2 * a * b - 1 ≤ -1 / 2 := by nlinarith
    nlinarith
  have hs_lo : (2225 : ℝ) / 10000 < s := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hpoly7; norm_num at hpoly7
    · have h := hP_dec s (2225 / 10000) (le_of_lt hs_pos) (le_of_lt hs_lt_half) (by norm_num) (by norm_num) hlt
      norm_num at h; linarith
  have hs_hi : s < (2226 : ℝ) / 10000 := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hpoly7; norm_num at hpoly7
    · have h := hP_dec (2226 / 10000) s (by norm_num) (by norm_num) (le_of_lt hs_pos) (le_of_lt hs_lt_half) hlt
      norm_num at h; linarith
  have hc_hi : c < (975 : ℝ) / 1000 := by nlinarith only [hs_lo, hc_pos, hsc]
  have harg : Real.pi / 7 = 2 * θ := by unfold θ; ring
  rw [harg, Real.tan_eq_sin_div_cos, Real.sin_two_mul, Real.cos_two_mul]
  change 2 * s * c / (2 * c ^ 2 - 1) < 482 / 1000
  have hden_pos : 0 < 2 * c ^ 2 - 1 := by nlinarith only [hs_pos, hs_hi, hsc]
  rw [div_lt_iff₀ hden_pos]
  nlinarith only [hs_lo, hs_hi, hc_hi, hs_pos, hc_pos, hsc]

/-- Weierstrass identities: for `u = tan(φ / 2)` with `φ ∈ (-π, π)`,
`cos φ = (1 - u²) / (1 + u²)` and `sin φ = 2 u / (1 + u²)`. -/
lemma weierstrass_cos (u : ℝ) :
    Real.cos (2 * Real.arctan u) = (1 - u ^ 2) / (1 + u ^ 2) := by
  rw [Real.cos_two_mul, Real.cos_arctan]
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hsq : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  rw [div_pow, one_pow, hsq]
  field_simp [ne_of_gt hpos]; ring

lemma weierstrass_sin (u : ℝ) :
    Real.sin (2 * Real.arctan u) = 2 * u / (1 + u ^ 2) := by
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hsq : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (le_of_lt hpos)
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]
  rw [hsq]

/-- Lipschitz bound on `2 arctan` over `[u_lo, ∞)` with `0 ≤ u_lo`. -/
lemma two_arctan_lip {u_lo u1 u2 : ℝ} (h0 : 0 ≤ u_lo) (h1 : u_lo ≤ u1) (h2 : u_lo ≤ u2) :
    |2 * Real.arctan u2 - 2 * Real.arctan u1| ≤ (2 / (1 + u_lo ^ 2)) * |u2 - u1| := by
  have hle_case : ∀ a b : ℝ, u_lo ≤ a → a ≤ b →
      Real.arctan b - Real.arctan a ≤ (1 / (1 + u_lo ^ 2)) * (b - a) := by
    intro a b ha hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨c, ⟨hac, hcb⟩, hslope⟩ := exists_hasDerivAt_eq_slope Real.arctan
        (fun x => 1 / (1 + x ^ 2)) hlt
        (Real.continuous_arctan.continuousOn)
        (fun x _ => Real.hasDerivAt_arctan x)
      have hba : 0 < b - a := sub_pos.mpr hlt
      have hdiff : Real.arctan b - Real.arctan a = (1 / (1 + c ^ 2)) * (b - a) := by
        rw [hslope, div_mul_cancel₀ _ (ne_of_gt hba)]
      rw [hdiff]
      have hinv : 1 / (1 + c ^ 2) ≤ 1 / (1 + u_lo ^ 2) := by
        rw [one_div, one_div]
        apply inv_anti₀ (by positivity)
        have : u_lo ≤ c := le_trans ha (le_of_lt hac)
        nlinarith
      nlinarith
  have h2div : 2 / (1 + u_lo ^ 2) = 2 * (1 / (1 + u_lo ^ 2)) := by ring
  rcases le_total u1 u2 with h12 | h21
  · have hmono : Real.arctan u1 ≤ Real.arctan u2 := Real.arctan_mono h12
    have hstep := hle_case u1 u2 h1 h12
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), h2div]
    linarith
  · have hmono : Real.arctan u2 ≤ Real.arctan u1 := Real.arctan_mono h21
    have hstep := hle_case u2 u1 h2 h21
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), h2div]
    linarith

-- ============================================================================
-- Section 3: Dihedral `D_n` Wedge Reduction & Full 4-Body Normalization
-- ============================================================================

/-- Shift any real angle `φ` by an integer multiple of `2π / n` into `[0, 2π / n)`. -/
lemma shift_angle_mod {n : ℕ} (hn : 0 < n) (φ : ℝ) :
    ∃ k : ℤ, 0 ≤ φ + cornerAngle n k ∧ φ + cornerAngle n k < 2 * Real.pi / (n : ℝ) := by
  have hstep : 0 < 2 * Real.pi / (n : ℝ) := div_pos (by positivity) (by exact_mod_cast hn)
  set m : ℤ := Int.floor (φ / (2 * Real.pi / (n : ℝ)))
  refine ⟨-m, ?_, ?_⟩
  · have hfl : (m : ℝ) ≤ φ / (2 * Real.pi / (n : ℝ)) := Int.floor_le _
    have hmul : (m : ℝ) * (2 * Real.pi / (n : ℝ)) ≤ φ := (le_div_iff₀ hstep).mp hfl
    have heq : cornerAngle n (-m) = -(m : ℝ) * (2 * Real.pi / (n : ℝ)) := by
      unfold cornerAngle; push_cast; ring
    linarith
  · have hfl : φ / (2 * Real.pi / (n : ℝ)) < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul : φ < ((m : ℝ) + 1) * (2 * Real.pi / (n : ℝ)) := (div_lt_iff₀ hstep).mp hfl
    have heq : cornerAngle n (-m) = -(m : ℝ) * (2 * Real.pi / (n : ℝ)) := by
      unfold cornerAngle; push_cast; ring
    linarith

/-- For any `w : ℂ` and `n ≥ 3`, some dihedral symmetry `D_n` (rotation by `2πk / n`, optional `star`)
maps `w` into the fundamental wedge `{z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.im ≤ tan(π / n) * z.re}`. -/
lemma dihedral_wedge_reduction {n : ℕ} (hn : 3 ≤ n) (w : ℂ) :
    ∃ (k : ℤ) (refl : Bool),
      let w' := if refl then star (unitVec (cornerAngle n k) * w) else unitVec (cornerAngle n k) * w
      ‖w'‖ = ‖w‖ ∧ 0 ≤ w'.re ∧ 0 ≤ w'.im ∧ w'.im ≤ Real.tan (Real.pi / (n : ℝ)) * w'.re := by
  by_cases hw : w = 0
  · subst hw; refine ⟨0, false, ?_⟩; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    -- Shift w.arg into [-π/n, π/n] using k := -round(w.arg * n / (2π))
    set step := 2 * Real.pi / (n : ℝ)
    have hstep_pos : 0 < step := by unfold step; positivity
    set m : ℤ := round (w.arg / step)
    have hm : |w.arg / step - (m : ℝ)| ≤ 1 / 2 := abs_sub_round _
    set θ := w.arg + cornerAngle n (-m)
    have hθ_eq : θ = (w.arg / step - (m : ℝ)) * step := by
      unfold θ cornerAngle step; push_cast; field_simp [ne_of_gt hn_pos, ne_of_gt Real.pi_pos]; ring
    have hθ_abs : |θ| ≤ Real.pi / (n : ℝ) := by
      rw [hθ_eq, abs_mul, abs_of_pos hstep_pos]
      calc |w.arg / step - (m : ℝ)| * step
          ≤ (1 / 2) * step := by nlinarith
        _ = Real.pi / (n : ℝ) := by unfold step; ring
    have hrot_eq : unitVec (cornerAngle n (-m)) * w = (‖w‖ : ℂ) * unitVec θ := by
      have hw_polar : w = (‖w‖ : ℂ) * unitVec w.arg := by
        unfold unitVec; exact (Complex.norm_mul_exp_arg_mul_I w).symm
      conv_lhs => rw [hw_polar]
      rw [mul_left_comm, ← unitVec_add, add_comm]
    have hpi_n_lt : Real.pi / (n : ℝ) < Real.pi / 2 := by
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
    have hcos_pos : ∀ α : ℝ, 0 ≤ α → α ≤ Real.pi / (n : ℝ) → 0 < Real.cos α := fun α h0 hle =>
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], lt_of_le_of_lt hle hpi_n_lt⟩
    have hwedge_of_angle : ∀ α : ℝ, 0 ≤ α → α ≤ Real.pi / (n : ℝ) →
        let z := (‖w‖ : ℂ) * unitVec α
        ‖z‖ = ‖w‖ ∧ 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.im ≤ Real.tan (Real.pi / (n : ℝ)) * z.re := by
      intro α hα0 hαle
      dsimp only
      have hre : ((‖w‖ : ℂ) * unitVec α).re = ‖w‖ * Real.cos α := by
        simp [Complex.mul_re, unitVec_re]
      have him : ((‖w‖ : ℂ) * unitVec α).im = ‖w‖ * Real.sin α := by
        simp [Complex.mul_im, unitVec_im]
      refine ⟨by simp [norm_unitVec], ?_, ?_, ?_⟩
      · rw [hre]; exact mul_nonneg (norm_nonneg w) (le_of_lt (hcos_pos α hα0 hαle))
      · rw [him]; exact mul_nonneg (norm_nonneg w)
          (Real.sin_nonneg_of_nonneg_of_le_pi hα0 (le_trans hαle (by linarith [Real.pi_pos])))
      · rw [hre, him]
        have htan_mono : Real.tan α ≤ Real.tan (Real.pi / (n : ℝ)) := by
          apply Real.strictMonoOn_tan.monotoneOn
          · exact ⟨by linarith [Real.pi_pos], lt_of_le_of_lt hαle hpi_n_lt⟩
          · exact ⟨by linarith [Real.pi_pos], hpi_n_lt⟩
          · exact hαle
        have hsin_le : Real.sin α ≤ Real.tan (Real.pi / (n : ℝ)) * Real.cos α := by
          have hc := hcos_pos α hα0 hαle
          have hdiv : Real.sin α / Real.cos α ≤ Real.tan (Real.pi / (n : ℝ)) := by
            rwa [← Real.tan_eq_sin_div_cos]
          exact (div_le_iff₀ hc).mp hdiv
        nlinarith [norm_nonneg w]
    by_cases hθ0 : 0 ≤ θ
    · refine ⟨-m, false, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, hrot_eq]
      exact hwedge_of_angle θ hθ0 (abs_le.mp hθ_abs).2
    · refine ⟨-m, true, ?_⟩
      simp only [↓reduceIte, hrot_eq]
      have hstar_eq : star ((‖w‖ : ℂ) * unitVec θ) = (‖w‖ : ℂ) * unitVec (-θ) := by
        rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.star_def, ← unitVec_neg]
      rw [hstar_eq]
      exact hwedge_of_angle (-θ) (by linarith) (by linarith [(abs_le.mp hθ_abs).1])

/-- 2-Body `D_n` wedge reduction: given convex `K` containing `disk` and `e^{iφ} B_n + t`,
produces convex `K'` with `volume K' = volume K`, `disk ⊆ K'`, and `B_n + t' ⊆ K'`
with `‖t'‖ = ‖t‖` and `t'` inside the `D_n` fundamental wedge. -/
lemma reduce_two_body_wedge {n : ℕ} (hn : 3 ≤ n) {K : Set Plane} (hK : Convex ℝ K)
    (hD : disk ⊆ K) {φ : ℝ} {t : ℂ}
    (hB : (fun z => t + unitVec φ * z) '' reuleaux n ⊆ K) :
    ∃ (K' : Set Plane) (t' : ℂ),
      Convex ℝ K' ∧ volume K' = volume K ∧ disk ⊆ K' ∧
      (fun z => t' + z) '' reuleaux n ⊆ K' ∧
      ‖t'‖ = ‖t‖ ∧ 0 ≤ t'.re ∧ 0 ≤ t'.im ∧ t'.im ≤ Real.tan (Real.pi / (n : ℝ)) * t'.re := by
  -- Step 1: Rotate by -φ to unrotate B_n (disk stays fixed!)
  let K1 : Set Plane := (fun z => unitVec (-φ) * z + 0) '' K
  have hK1_conv : Convex ℝ K1 := convex_image_rot_trans hK (-φ) 0
  have hK1_vol : volume K1 = volume K := volume_image_rot_trans (-φ) 0 K
  have hK1_D : disk ⊆ K1 := by
    intro w hw
    have hw' : w ∈ (fun z => unitVec (-φ) * z) '' disk := by rwa [disk_rot_inv]
    rcases hw' with ⟨z, hz, rfl⟩
    exact ⟨z, hD hz, by simp⟩
  set t1 := unitVec (-φ) * t
  have ht1_norm : ‖t1‖ = ‖t‖ := by simp [t1, norm_unitVec]
  have hK1_B : (fun z => t1 + z) '' reuleaux n ⊆ K1 := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨t + unitVec φ * z, hB ⟨z, hz, rfl⟩, ?_⟩
    simp only [t1, add_zero, mul_add]
    rw [← mul_assoc, ← unitVec_add, neg_add_cancel, unitVec_zero, one_mul]
  -- Step 2: Apply D_n symmetry to move t1 into the fundamental wedge!
  obtain ⟨k, refl, ht'_norm, ht'_re, ht'_im, ht'_wedge⟩ := dihedral_wedge_reduction hn t1
  have hn_ne : n ≠ 0 := by omega
  let K2 : Set Plane := (fun z => unitVec (cornerAngle n k) * z + 0) '' K1
  have hK2_conv : Convex ℝ K2 := convex_image_rot_trans hK1_conv (cornerAngle n k) 0
  have hK2_vol : volume K2 = volume K := by rw [volume_image_rot_trans, hK1_vol]
  have hK2_D : disk ⊆ K2 := by
    intro w hw
    have hw' : w ∈ (fun z => unitVec (cornerAngle n k) * z) '' disk := by rwa [disk_rot_inv]
    rcases hw' with ⟨z, hz, rfl⟩
    exact ⟨z, hK1_D hz, by simp⟩
  have hK2_B : (fun z => unitVec (cornerAngle n k) * t1 + z) '' reuleaux n ⊆ K2 := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ (fun w => unitVec (cornerAngle n k) * w) '' reuleaux n := by
      rwa [reuleaux_rot_inv n hn_ne k]
    rcases hz' with ⟨w, hw, rfl⟩
    refine ⟨t1 + w, hK1_B ⟨w, hw, rfl⟩, ?_⟩
    simp only [add_zero, mul_add]
  cases refl
  · refine ⟨K2, unitVec (cornerAngle n k) * t1, hK2_conv, hK2_vol, hK2_D, hK2_B,
            by simpa [ht1_norm] using ht'_norm, ht'_re, ht'_im, ht'_wedge⟩
  · let K3 : Set Plane := (star : ℂ → ℂ) '' K2
    have hK3_conv : Convex ℝ K3 := convex_image_conj hK2_conv
    have hK3_vol : volume K3 = volume K := by rw [volume_image_conj, hK2_vol]
    have hK3_D : disk ⊆ K3 := by
      intro w hw
      have hw' : w ∈ (star : ℂ → ℂ) '' disk := by rwa [disk_conj_inv]
      rcases hw' with ⟨z, hz, rfl⟩
      exact ⟨z, hK2_D hz, rfl⟩
    have hK3_B : (fun z => star (unitVec (cornerAngle n k) * t1) + z) '' reuleaux n ⊆ K3 := by
      rintro _ ⟨z, hz, rfl⟩
      have hz' : z ∈ (star : ℂ → ℂ) '' reuleaux n := by rwa [reuleaux_conj_inv n hn_ne]
      rcases hz' with ⟨w, hw, rfl⟩
      refine ⟨unitVec (cornerAngle n k) * t1 + w, hK2_B ⟨w, hw, rfl⟩, ?_⟩
      simp
    refine ⟨K3, star (unitVec (cornerAngle n k) * t1), hK3_conv, hK3_vol, hK3_D, hK3_B,
            by simpa [ht1_norm] using ht'_norm, ht'_re, ht'_im, ht'_wedge⟩

/-- Normalize any isometry copy of `reuleaux n` inside `K` to the orientation-preserving form
`z ↦ t + unitVec φ * z` with `0 ≤ φ < 2π / n` (using `reuleaux_conj_inv` and `reuleaux_rot_inv`). -/
private lemma covers_reuleaux_pos_form {n : ℕ} (hn : 3 ≤ n) {K : Set Plane}
    (hcov : Covers K (reuleaux n)) :
    ∃ (t : ℂ) (φ : ℝ), 0 ≤ φ ∧ φ < 2 * Real.pi / (n : ℝ) ∧
      (fun z => t + unitVec φ * z) '' reuleaux n ⊆ K := by
  obtain ⟨g, hg⟩ := hcov
  have hn_ne : n ≠ 0 := by omega
  have h1 : ∃ (t : ℂ) (ψ : ℝ), (fun z => t + unitVec ψ * z) '' reuleaux n ⊆ K := by
    rcases isometry_plane_form g with ⟨ψ, t, hform⟩ | ⟨ψ, t, hform⟩
    · refine ⟨t, ψ, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have : g z ∈ K := hg ⟨z, hz, rfl⟩
      rw [hform z, add_comm] at this; exact this
    · refine ⟨t, ψ, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hz' : star z ∈ reuleaux n := by
        have : star z ∈ (star : ℂ → ℂ) '' reuleaux n := ⟨z, hz, rfl⟩
        rwa [reuleaux_conj_inv n hn_ne] at this
      have : g (star z) ∈ K := hg ⟨star z, hz', rfl⟩
      rw [hform (star z), star_star, add_comm] at this; exact this
  obtain ⟨t, ψ, hsub⟩ := h1
  obtain ⟨k, hφ0, hφ_lt⟩ := shift_angle_mod (by omega : 0 < n) ψ
  refine ⟨t, ψ + cornerAngle n k, hφ0, hφ_lt, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz' : unitVec (cornerAngle n k) * z ∈ reuleaux n := by
    have : unitVec (cornerAngle n k) * z ∈ (fun w => unitVec (cornerAngle n k) * w) '' reuleaux n :=
      ⟨z, hz, rfl⟩
    rwa [reuleaux_rot_inv n hn_ne k] at this
  have hmem : t + unitVec ψ * (unitVec (cornerAngle n k) * z) ∈ K := hsub ⟨_, hz', rfl⟩
  rwa [← mul_assoc, ← unitVec_add] at hmem

/-- Full 4-body normalization of a weak convex universal cover `K`. -/
theorem reduce_weak_universal_cover {K : Set Plane} (hK : IsWeakConvexUniversalCover K) :
    ∃ (K' : Set Plane) (t3 t5 t7 : ℂ) (φ5 φ7 : ℝ),
      Convex ℝ K' ∧ volume K' = volume K ∧
      disk ⊆ K' ∧
      (fun z => t3 + z) '' reuleaux 3 ⊆ K' ∧
      (fun z => t5 + unitVec φ5 * z) '' reuleaux 5 ⊆ K' ∧
      (fun z => t7 + unitVec φ7 * z) '' reuleaux 7 ⊆ K' ∧
      0 ≤ t3.re ∧ 0 ≤ t3.im ∧ t3.im ≤ Real.sqrt 3 * t3.re ∧
      0 ≤ φ5 ∧ φ5 < 2 * Real.pi / 5 ∧
      0 ≤ φ7 ∧ φ7 < 2 * Real.pi / 7 := by
  have hcovD : Covers K disk :=
    hK.2 disk convex_disk isCompact_disk hasExactUnitDiameter_disk
  have hcov3 : Covers K (reuleaux 3) :=
    hK.2 (reuleaux 3) (convex_reuleaux 3) (isCompact_reuleaux (by norm_num))
      (hasExactUnitDiameter_reuleaux (m := 1) (by norm_num))
  have hcov5 : Covers K (reuleaux 5) :=
    hK.2 (reuleaux 5) (convex_reuleaux 5) (isCompact_reuleaux (by norm_num))
      (hasExactUnitDiameter_reuleaux (m := 2) (by norm_num))
  have hcov7 : Covers K (reuleaux 7) :=
    hK.2 (reuleaux 7) (convex_reuleaux 7) (isCompact_reuleaux (by norm_num))
      (hasExactUnitDiameter_reuleaux (m := 3) (by norm_num))
  -- Step 1: Move disk to standard position via gD⁻¹ (which preserves Covers, Convex, volume!)
  obtain ⟨gD, hgD⟩ := hcovD
  let K1 : Set Plane := gD.symm '' K
  have hK1_props : Convex ℝ K1 ∧ volume K1 = volume K ∧
      disk ⊆ K1 ∧ Covers K1 (reuleaux 3) ∧ Covers K1 (reuleaux 5) ∧ Covers K1 (reuleaux 7) := by
    have hcov_symm : ∀ {S : Set Plane}, Covers K S → Covers K1 S := by
      rintro S ⟨g, hg⟩
      refine ⟨g.trans gD.symm, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨g z, hg ⟨z, hz, rfl⟩, rfl⟩
    have hD1 : disk ⊆ K1 := by
      intro z hz
      exact ⟨gD z, hgD ⟨z, hz, rfl⟩, gD.symm_apply_apply z⟩
    have hconv_vol : Convex ℝ K1 ∧ volume K1 = volume K := by
      rcases isometry_plane_form gD.symm with ⟨θ, t, hform⟩ | ⟨θ, t, hform⟩
      · have heq : K1 = (fun z => unitVec θ * z + t) '' K := by
          ext w; simp [K1, hform]
        rw [heq]; exact ⟨convex_image_rot_trans hK.1 θ t, volume_image_rot_trans θ t K⟩
      · have heq : K1 = (fun z => unitVec θ * z + t) '' ((star : ℂ → ℂ) '' K) := by
          ext w; simp [K1, hform]
        rw [heq]
        exact ⟨convex_image_rot_trans (convex_image_conj hK.1) θ t,
               by rw [volume_image_rot_trans, volume_image_conj]⟩
    exact ⟨hconv_vol.1, hconv_vol.2, hD1, hcov_symm hcov3, hcov_symm hcov5, hcov_symm hcov7⟩
  obtain ⟨hK1_conv, hK1_vol, hK1_D, hK1_3, hK1_5, hK1_7⟩ := hK1_props
  -- Step 2: Normalize B_3 into unrotated position + D_3 wedge via an explicit isometry e : Plane ≃ᵢ Plane
  obtain ⟨t3_0, φ3_0, _, _, hB3_0⟩ := covers_reuleaux_pos_form (n := 3) (by norm_num) hK1_3
  -- Unrotate by -φ3_0 and apply D_3 symmetry (tracking the exact isometry so B_5 and B_7 remain covered!)
  let eRot (α : ℝ) : Plane ≃ᵢ Plane :=
    { toFun := fun z => unitVec α * z
      invFun := fun z => unitVec (-α) * z
      left_inv := fun z => by dsimp only; rw [← mul_assoc, ← unitVec_add, neg_add_cancel, unitVec_zero, one_mul]
      right_inv := fun z => by dsimp only; rw [← mul_assoc, ← unitVec_add, add_neg_cancel, unitVec_zero, one_mul]
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_unitVec, one_mul] }
  let eConj : Plane ≃ᵢ Plane :=
    { toFun := star
      invFun := star
      left_inv := star_star
      right_inv := star_star
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        rw [dist_eq_norm, dist_eq_norm, ← star_sub, Complex.star_def, Complex.norm_conj] }
  set t3_1 := unitVec (-φ3_0) * t3_0
  obtain ⟨k, refl, _, ht3_re, ht3_im, ht3_wedge⟩ := dihedral_wedge_reduction (n := 3) (by norm_num) t3_1
  let e1 : Plane ≃ᵢ Plane := (eRot (-φ3_0)).trans (eRot (cornerAngle 3 k))
  let e : Plane ≃ᵢ Plane := if refl then e1.trans eConj else e1
  let K' : Set Plane := e '' K1
  have hcov_e : ∀ {S : Set Plane}, Covers K1 S → Covers K' S := by
    rintro S ⟨g, hg⟩
    refine ⟨g.trans e, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨g z, hg ⟨z, hz, rfl⟩, rfl⟩
  have hK'_conv_vol : Convex ℝ K' ∧ volume K' = volume K := by
    have hK2 : Convex ℝ (e1 '' K1) ∧ volume (e1 '' K1) = volume K := by
      have he1 : ∀ z, e1 z = unitVec (cornerAngle 3 k + (-φ3_0)) * z + 0 := fun z => by
        simp [e1, eRot, ← mul_assoc, unitVec_add]
      have heq : e1 '' K1 = (fun z => unitVec (cornerAngle 3 k + (-φ3_0)) * z + 0) '' K1 := by
        ext w; simp [he1]
      rw [heq]
      exact ⟨convex_image_rot_trans hK1_conv _ 0, by rw [volume_image_rot_trans, hK1_vol]⟩
    cases refl
    · simpa [K', e] using hK2
    · have heq : K' = (star : ℂ → ℂ) '' (e1 '' K1) := by
        ext w; simp [K', e, eConj]
      rw [heq]
      exact ⟨convex_image_conj hK2.1, by rw [volume_image_conj, hK2.2]⟩
  have hK'_D : disk ⊆ K' := by
    have hD2 : disk ⊆ e1 '' K1 := by
      intro w hw
      have hw' : w ∈ (fun z => unitVec (cornerAngle 3 k + (-φ3_0)) * z) '' disk := by rwa [disk_rot_inv]
      rcases hw' with ⟨z, hz, rfl⟩
      refine ⟨z, hK1_D hz, ?_⟩
      simp [e1, eRot, ← mul_assoc, unitVec_add]
    cases refl
    · simpa [K', e] using hD2
    · intro w hw
      have hw' : w ∈ (star : ℂ → ℂ) '' disk := by rwa [disk_conj_inv]
      rcases hw' with ⟨z, hz, rfl⟩
      rcases hD2 hz with ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  set t3 := if refl then star (unitVec (cornerAngle 3 k) * t3_1) else unitVec (cornerAngle 3 k) * t3_1
  have hK'_B3 : (fun z => t3 + z) '' reuleaux 3 ⊆ K' := by
    have hB3_2 : (fun z => unitVec (cornerAngle 3 k) * t3_1 + z) '' reuleaux 3 ⊆ e1 '' K1 := by
      rintro _ ⟨z, hz, rfl⟩
      have hz' : z ∈ (fun w => unitVec (cornerAngle 3 k) * w) '' reuleaux 3 := by
        rwa [reuleaux_rot_inv 3 (by norm_num) k]
      rcases hz' with ⟨w, hw, rfl⟩
      refine ⟨t3_0 + unitVec φ3_0 * w, hB3_0 ⟨w, hw, rfl⟩, ?_⟩
      simp only [e1, eRot, IsometryEquiv.trans_apply, IsometryEquiv.coe_mk, Equiv.coe_fn_mk, t3_1]
      rw [mul_add, ← mul_assoc (unitVec (-φ3_0)), ← unitVec_add, neg_add_cancel, unitVec_zero, one_mul, mul_add]
    cases refl
    · simpa [K', e, t3] using hB3_2
    · rintro _ ⟨z, hz, rfl⟩
      have hz' : z ∈ (star : ℂ → ℂ) '' reuleaux 3 := by rwa [reuleaux_conj_inv 3 (by norm_num)]
      rcases hz' with ⟨w, hw, rfl⟩
      rcases hB3_2 ⟨w, hw, rfl⟩ with ⟨x, hx, hxe⟩
      refine ⟨x, hx, ?_⟩
      simp only [e, ↓reduceIte, IsometryEquiv.trans_apply, eConj, IsometryEquiv.coe_mk, Equiv.coe_fn_mk,
                 hxe, t3, star_add]
  obtain ⟨t5, φ5, hφ5_0, hφ5_lt, hK'_B5⟩ := covers_reuleaux_pos_form (n := 5) (by norm_num) (hcov_e hK1_5)
  obtain ⟨t7, φ7, hφ7_0, hφ7_lt, hK'_B7⟩ := covers_reuleaux_pos_form (n := 7) (by norm_num) (hcov_e hK1_7)
  have ht3_wedge' : t3.im ≤ Real.sqrt 3 * t3.re := by
    have htan : Real.tan (Real.pi / ((3 : ℕ) : ℝ)) = Real.sqrt 3 := by
      push_cast; exact Real.tan_pi_div_three
    rw [htan] at ht3_wedge
    exact ht3_wedge
  exact ⟨K', t3, t5, t7, φ5, φ7, hK'_conv_vol.1, hK'_conv_vol.2, hK'_D, hK'_B3, hK'_B5, hK'_B7,
         ht3_re, ht3_im, ht3_wedge', hφ5_0, by simpa using hφ5_lt, hφ7_0, by simpa using hφ7_lt⟩

end C13b
