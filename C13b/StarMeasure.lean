/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license as described in the file LICENSE.
-/
module

public import C13b.Bodies
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Star-Polygon Lebesgue Measure and Winding Number Engine

Proves the exact planar Lebesgue measure lower bound for any convex set `K ⊆ ℂ` containing `0`
and a positively oriented star polygon `v_0, v_1, ..., v_{N-1}` of winding number `1`:
  `volume K ≥ ENNReal.ofReal ((1 / 2) * ∑ i, cross2 (v i) (v (i + 1)))`.

Also proves:
- Exact O(1) half-plane crossing count identity (`∑ stepAngle = 2π * crossings`),
- Continuous winding persistence across connected parameter paths (`[0, 1]`),
- Run telescoping angle identity for sub-arcs of total winding `< 2π`.
-/

@[expose] public section

open Set MeasureTheory Complex Real
open scoped ENNReal Classical

namespace C13b

/-- 2D signed cross product `a × b = a.re * b.im - a.im * b.re` in `ℂ ≅ ℝ²`. -/
def cross2 (a b : ℂ) : ℝ :=
  a.re * b.im - a.im * b.re

/-- Strict upper half-plane plus positive real axis, matching `hpInt` in `CertChecker.lean`. -/
def hpProp (z : ℂ) : Prop :=
  0 < z.im ∨ (z.im = 0 ∧ 0 < z.re)

/-- Polar angle shifted to `[0, 2π)` (so `hpProp z ↔ angle02pi z < π` for `z ≠ 0`). -/
noncomputable def angle02pi (z : ℂ) : ℝ :=
  if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi

/-- Counterclockwise step angle from `a` to `b`, equal to `(b / a).arg ∈ (0, π)` when `cross2 a b > 0`. -/
noncomputable def stepAngle (a b : ℂ) : ℝ :=
  (b / a).arg

-- ============================================================================
-- Section 1: Algebra of `cross2`
-- ============================================================================

lemma cross2_self (a : ℂ) : cross2 a a = 0 := by
  unfold cross2; ring

lemma cross2_antisymm (a b : ℂ) : cross2 b a = -cross2 a b := by
  unfold cross2; ring

lemma cross2_add_left (a b c : ℂ) : cross2 (a + b) c = cross2 a c + cross2 b c := by
  unfold cross2; simp; ring

lemma cross2_add_right (a b c : ℂ) : cross2 a (b + c) = cross2 a b + cross2 a c := by
  unfold cross2; simp; ring

lemma cross2_sub_left (a b c : ℂ) : cross2 (a - b) c = cross2 a c - cross2 b c := by
  unfold cross2; simp; ring

lemma cross2_sub_right (a b c : ℂ) : cross2 a (b - c) = cross2 a b - cross2 a c := by
  unfold cross2; simp; ring

lemma cross2_ofReal_mul_left (r : ℝ) (a b : ℂ) : cross2 ((r : ℂ) * a) b = r * cross2 a b := by
  unfold cross2; simp; ring

lemma cross2_ofReal_mul_right (r : ℝ) (a b : ℂ) : cross2 a ((r : ℂ) * b) = r * cross2 a b := by
  unfold cross2; simp; ring

lemma cross2_mul_unitVec (θ : ℝ) (a b : ℂ) :
    cross2 (unitVec θ * a) (unitVec θ * b) = cross2 a b := by
  unfold cross2
  simp only [Complex.mul_re, Complex.mul_im, unitVec_re, unitVec_im]
  have h := Real.cos_sq_add_sin_sq θ
  have hfac : (Real.cos θ * a.re - Real.sin θ * a.im) * (Real.cos θ * b.im + Real.sin θ * b.re) -
      (Real.cos θ * a.im + Real.sin θ * a.re) * (Real.cos θ * b.re - Real.sin θ * b.im) =
      (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (a.re * b.im - a.im * b.re) := by ring
  rw [hfac, h, one_mul]

lemma cross2_eq_im_mul_conj (a b : ℂ) : cross2 a b = (b * star a).im := by
  unfold cross2; simp; ring

lemma cross2_div_im (a b : ℂ) : (b / a).im = cross2 a b / ‖a‖ ^ 2 := by
  rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Complex.normSq_eq_norm_sq]
  rw [← Complex.star_def, ← cross2_eq_im_mul_conj]
  ring

lemma ne_zero_left_of_cross2_pos {a b : ℂ} (h : 0 < cross2 a b) : a ≠ 0 := by
  intro ha; subst ha; simp [cross2] at h

lemma ne_zero_right_of_cross2_pos {a b : ℂ} (h : 0 < cross2 a b) : b ≠ 0 := by
  intro hb; subst hb; simp [cross2] at h

lemma div_im_pos_of_cross2_pos {a b : ℂ} (h : 0 < cross2 a b) : 0 < (b / a).im := by
  rw [cross2_div_im]
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr (ne_zero_left_of_cross2_pos h)
  positivity

lemma div_mem_slitPlane_of_cross2_pos {a b : ℂ} (h : 0 < cross2 a b) : b / a ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  exact Or.inr (ne_of_gt (div_im_pos_of_cross2_pos h))

-- ============================================================================
-- Section 2: `angle02pi`, `stepAngle`, `hpProp`, and Half-Plane Crossing Identity
-- ============================================================================

lemma arg_pos_of_im_pos {z : ℂ} (him : 0 < z.im) : 0 < z.arg := by
  have hz : z ≠ 0 := by intro h0; rw [h0] at him; simp at him
  have hsin : 0 < Real.sin z.arg := by
    rw [Complex.sin_arg]
    exact div_pos him (norm_pos_iff.mpr hz)
  by_contra hle
  push Not at hle
  have hge : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  have hneg : 0 ≤ Real.sin (-z.arg) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [Real.sin_neg] at hneg
  linarith

lemma angle02pi_mem_Ico (z : ℂ) : 0 ≤ angle02pi z ∧ angle02pi z < 2 * Real.pi := by
  unfold angle02pi
  split_ifs with h
  · exact ⟨h, lt_of_le_of_lt (Complex.arg_le_pi z) (by linarith [Real.pi_pos])⟩
  · have h1 := Complex.neg_pi_lt_arg z
    push Not at h
    exact ⟨by linarith, by linarith⟩

lemma unitVec_angle02pi {z : ℂ} (hz : z ≠ 0) : unitVec (angle02pi z) = z / (‖z‖ : ℂ) := by
  have h1 : unitVec z.arg = z / (‖z‖ : ℂ) := by
    have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr hz))
    have hmul := Complex.norm_mul_exp_arg_mul_I z
    unfold unitVec
    rw [eq_div_iff hnorm, mul_comm]
    exact hmul
  unfold angle02pi
  split_ifs
  · exact h1
  · rw [unitVec_add]
    have h2pi : unitVec (2 * Real.pi) = 1 := by
      simpa using unitVec_two_pi_mul_int 1
    rw [h2pi, mul_one]; exact h1

lemma hpProp_iff_angle02pi_lt_pi {z : ℂ} (hz : z ≠ 0) : hpProp z ↔ angle02pi z < Real.pi := by
  unfold hpProp angle02pi
  constructor
  · rintro (him | ⟨him, hre⟩)
    · have h0 : 0 < z.arg := arg_pos_of_im_pos him
      have hlt : z.arg < Real.pi := by
        have hle := Complex.arg_le_pi z
        rcases lt_or_eq_of_le hle with h | h
        · exact h
        · exfalso
          have hsin := Complex.sin_arg z
          rw [h, Real.sin_pi] at hsin
          have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
          have : z.im = 0 := (div_eq_zero_iff.mp hsin.symm).resolve_right (ne_of_gt hpos)
          linarith
      rw [ite_eq_left_iff.mpr (fun hn => absurd (le_of_lt h0) hn)]; exact hlt
    · have harg : z.arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨le_of_lt hre, him⟩
      rw [harg, ite_eq_left_iff.mpr (fun hn => absurd (le_refl 0) hn)]; exact Real.pi_pos
  · intro hlt
    split_ifs at hlt with h0
    · have harg_lt : z.arg < Real.pi := hlt
      rcases eq_or_lt_of_le h0 with hzero | hpos
      · right
        have ⟨hre, him⟩ := Complex.arg_eq_zero_iff.mp hzero.symm
        have hre_pos : 0 < z.re := by
          rcases eq_or_lt_of_le hre with hr | hr
          · exfalso; apply hz; apply Complex.ext <;> simp [← hr, him]
          · exact hr
        exact ⟨him, hre_pos⟩
      · left
        have hsin : 0 < Real.sin z.arg := Real.sin_pos_of_pos_of_lt_pi hpos harg_lt
        have heq := Complex.sin_arg z
        have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
        rw [heq, div_pos_iff_of_pos_right hnorm] at hsin
        exact hsin
    · exfalso
      have h1 := Complex.neg_pi_lt_arg z
      linarith

lemma stepAngle_mem_Ioo {a b : ℂ} (h : 0 < cross2 a b) :
    0 < stepAngle a b ∧ stepAngle a b < Real.pi := by
  unfold stepAngle
  have him : 0 < (b / a).im := div_im_pos_of_cross2_pos h
  have hne : b / a ≠ 0 := by
    intro h0; rw [h0] at him; simp at him
  have hpos : 0 < (b / a).arg := arg_pos_of_im_pos him
  have hlt : (b / a).arg < Real.pi := by
    rcases lt_or_eq_of_le (Complex.arg_le_pi (b / a)) with h1 | h1
    · exact h1
    · exfalso
      have hsin := Complex.sin_arg (b / a)
      rw [h1, Real.sin_pi] at hsin
      have hnorm : 0 < ‖b / a‖ := norm_pos_iff.mpr hne
      have : (b / a).im = 0 := (div_eq_zero_iff.mp hsin.symm).resolve_right (ne_of_gt hnorm)
      linarith
  exact ⟨hpos, hlt⟩

lemma unitVec_stepAngle {a b : ℂ} (h : 0 < cross2 a b) :
    unitVec (stepAngle a b) = (b / (‖b‖ : ℂ)) / (a / (‖a‖ : ℂ)) := by
  have ha : a ≠ 0 := ne_zero_left_of_cross2_pos h
  have hb : b ≠ 0 := ne_zero_right_of_cross2_pos h
  have hba : b / a ≠ 0 := div_ne_zero hb ha
  have h1 : unitVec (b / a).arg = (b / a) / (‖b / a‖ : ℂ) := by
    have hnorm : (‖b / a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr hba))
    unfold unitVec
    rw [eq_div_iff hnorm, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I (b / a)
  rw [stepAngle, h1, norm_div, Complex.ofReal_div]
  have hna : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr ha))
  have hnb : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr hb))
  field_simp [ha, hb, hna, hnb]

lemma unitVec_eq_one_iff (θ : ℝ) : unitVec θ = 1 ↔ ∃ k : ℤ, θ = 2 * Real.pi * (k : ℝ) := by
  unfold unitVec
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : (θ : ℂ) * Complex.I = ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
      rw [hk]; push_cast; ring
    have h2 : (θ : ℂ) = ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) := mul_right_cancel₀ Complex.I_ne_zero h1
    exact Complex.ofReal_injective h2
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

/-- Exact additive step-angle identity with half-plane crossing indicator. -/
lemma stepAngle_eq_angle02pi_sub {a b : ℂ} (h : 0 < cross2 a b) :
    stepAngle a b = angle02pi b - angle02pi a +
      if ¬hpProp a ∧ hpProp b then 2 * Real.pi else 0 := by
  have ha : a ≠ 0 := ne_zero_left_of_cross2_pos h
  have hb : b ≠ 0 := ne_zero_right_of_cross2_pos h
  have hΔ := stepAngle_mem_Ioo h
  have hα := angle02pi_mem_Ico a
  have hβ := angle02pi_mem_Ico b
  have hunit : unitVec (stepAngle a b + angle02pi a - angle02pi b) = 1 := by
    rw [sub_eq_add_neg, unitVec_add, unitVec_add, unitVec_neg,
        unitVec_stepAngle h, unitVec_angle02pi ha, unitVec_angle02pi hb]
    have hna : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr ha))
    have hnb : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr hb))
    have hstar : star (b / (‖b‖ : ℂ)) = (‖b‖ : ℂ) / b := by
      rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_eq_div_iff hnb hb]
      rw [mul_comm (starRingEnd ℂ b), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [hstar]
    field_simp [ha, hb, hna, hnb]
  obtain ⟨k, hk⟩ := (unitVec_eq_one_iff _).mp hunit
  have hk_cases : k = 0 ∨ k = 1 := by
    have hk_gt : -1 < k := by
      have : (-2 * Real.pi : ℝ) < 2 * Real.pi * (k : ℝ) := by linarith
      have : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
      exact_mod_cast this
    have hk_lt : k < 2 := by
      have : (2 * Real.pi * (k : ℝ) : ℝ) < 4 * Real.pi := by linarith
      have : (k : ℝ) < 2 := by nlinarith [Real.pi_pos]
      exact_mod_cast this
    omega
  have hpa := hpProp_iff_angle02pi_lt_pi ha
  have hpb := hpProp_iff_angle02pi_lt_pi hb
  split_ifs with hcross
  · rcases hk_cases with rfl | rfl
    · exfalso
      have h1 : Real.pi ≤ angle02pi a := not_lt.mp (mt hpa.mpr hcross.1)
      have h2 : angle02pi b < Real.pi := hpb.mp hcross.2
      simp at hk; linarith
    · simp at hk; linarith
  · rcases hk_cases with rfl | rfl
    · simp at hk; linarith
    · exfalso
      simp only [Int.cast_one, mul_one] at hk
      have h1 : ¬hpProp a := fun hp => by
        have := hpa.mp hp; linarith
      have h2 : hpProp b := hpb.mpr (by linarith)
      exact hcross ⟨h1, h2⟩

/-- Run telescoping angle identity: if a path has positive step cross products, total angle `< 2π`,
and endpoint cross product `> 0`, then its total step angle equals `stepAngle` of its endpoints. -/
lemma sum_stepAngle_eq_stepAngle_endpoints {m : ℕ} (hm : 0 < m) (v : Fin (m + 1) → ℂ)
    (hstep : ∀ j : Fin m, 0 < cross2 (v j.castSucc) (v j.succ))
    (hlt : ∑ j : Fin m, stepAngle (v j.castSucc) (v j.succ) < 2 * Real.pi)
    (hend : 0 < cross2 (v 0) (v (Fin.last m))) :
    ∑ j : Fin m, stepAngle (v j.castSucc) (v j.succ) = stepAngle (v 0) (v (Fin.last m)) := by
  have hpos : 0 < ∑ j : Fin m, stepAngle (v j.castSucc) (v j.succ) :=
    Finset.sum_pos (fun j _ => (stepAngle_mem_Ioo (hstep j)).1) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hprod : unitVec (∑ j : Fin m, stepAngle (v j.castSucc) (v j.succ)) =
      (v (Fin.last m) / (‖v (Fin.last m)‖ : ℂ)) / (v 0 / (‖v 0‖ : ℂ)) := by
    have hrec : ∀ k : ℕ, (hk : k ≤ m) →
        unitVec (∑ j : Fin k, stepAngle (v ⟨j.1, by omega⟩) (v ⟨j.1 + 1, by omega⟩)) =
        (v ⟨k, by omega⟩ / (‖v ⟨k, by omega⟩‖ : ℂ)) / (v 0 / (‖v 0‖ : ℂ)) := by
      intro k hk
      induction k with
      | zero =>
        simp only [Finset.univ_eq_empty, Finset.sum_empty, unitVec_zero]
        have h0 : v 0 ≠ 0 := ne_zero_left_of_cross2_pos hend
        have hna : (‖v 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr h0))
        exact (div_self (div_ne_zero h0 hna)).symm
      | succ k ih =>
        rw [Fin.sum_univ_castSucc, unitVec_add]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        have hst := hstep ⟨k, by omega⟩
        have hlast := unitVec_stepAngle hst
        simp only [Fin.castSucc_mk, Fin.succ_mk] at hlast
        rw [hlast]
        have hvk : v ⟨k, by omega⟩ ≠ 0 := ne_zero_left_of_cross2_pos hst
        have hnk : (‖v ⟨k, by omega⟩‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr hvk))
        have hv0 : v 0 ≠ 0 := ne_zero_left_of_cross2_pos hend
        have hn0 : (‖v 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr hv0))
        field_simp [hvk, hnk, hv0, hn0]
    have hsum_eq : (∑ j : Fin m, stepAngle (v j.castSucc) (v j.succ)) =
        (∑ j : Fin m, stepAngle (v ⟨j.1, by omega⟩) (v ⟨j.1 + 1, by omega⟩)) :=
      Finset.sum_congr rfl fun j _ => rfl
    rw [hsum_eq]
    exact hrec m (le_refl m)
  have hunit : unitVec ((∑ j : Fin m, stepAngle (v j.castSucc) (v j.succ)) -
      stepAngle (v 0) (v (Fin.last m))) = 1 := by
    rw [sub_eq_add_neg, unitVec_add, unitVec_neg, hprod, unitVec_stepAngle hend]
    set z := (v (Fin.last m) / (‖v (Fin.last m)‖ : ℂ)) / (v 0 / (‖v 0‖ : ℂ))
    have hnorm : ‖z‖ = 1 := by
      have hv0 : v 0 ≠ 0 := ne_zero_left_of_cross2_pos hend
      have hvm : v (Fin.last m) ≠ 0 := ne_zero_right_of_cross2_pos hend
      have h1 : ‖v (Fin.last m) / (‖v (Fin.last m)‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (ne_of_gt (norm_pos_iff.mpr hvm))]
      have h2 : ‖v 0 / (‖v 0‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (ne_of_gt (norm_pos_iff.mpr hv0))]
      simp only [z, norm_div, h1, h2, div_one]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  obtain ⟨k, hk⟩ := (unitVec_eq_one_iff _).mp hunit
  have hend_rng := stepAngle_mem_Ioo hend
  have hk0 : k = 0 := by
    have hk_gt : -1 < k := by
      have : (-2 * Real.pi : ℝ) < 2 * Real.pi * (k : ℝ) := by linarith
      have : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
      exact_mod_cast this
    have hk_lt : k < 1 := by
      have : (2 * Real.pi * (k : ℝ) : ℝ) < 2 * Real.pi := by linarith
      have : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
      exact_mod_cast this
    omega
  subst hk0; simp at hk; linarith

/-- Next cyclic index on `Fin N` (when `N > 0`). -/
def finNext {N : ℕ} (hN : 0 < N) (i : Fin N) : Fin N :=
  ⟨(i.1 + 1) % N, Nat.mod_lt _ hN⟩

/-- Total step angle of a positively oriented cyclic polygon equals `2π * (# half-plane crossings)`. -/
lemma sum_stepAngle_cyclic_eq_two_pi_mul_crossings {N : ℕ} (hN : 0 < N) (v : Fin N → ℂ)
    (hpos : ∀ i : Fin N, 0 < cross2 (v i) (v (finNext hN i))) :
    ∑ i : Fin N, stepAngle (v i) (v (finNext hN i)) =
      2 * Real.pi * ∑ i : Fin N, (if ¬hpProp (v i) ∧ hpProp (v (finNext hN i)) then (1 : ℝ) else 0) := by
  have hterm : ∀ i : Fin N, stepAngle (v i) (v (finNext hN i)) =
      (angle02pi (v (finNext hN i)) - angle02pi (v i)) +
      2 * Real.pi * (if ¬hpProp (v i) ∧ hpProp (v (finNext hN i)) then (1 : ℝ) else 0) := by
    intro i
    rw [stepAngle_eq_angle02pi_sub (hpos i)]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have htel : ∑ i : Fin N, (angle02pi (v (finNext hN i)) - angle02pi (v i)) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    refine Finset.sum_bijective (finNext hN) ?_ (by intro i; simp) (fun i _ => rfl)
    constructor
    · intro a b hab
      simp only [finNext, Fin.mk.injEq] at hab
      rcases lt_or_eq_of_le (show a.1 + 1 ≤ N by omega) with ha | ha <;>
      rcases lt_or_eq_of_le (show b.1 + 1 ≤ N by omega) with hb | hb
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab
        exact Fin.ext (by omega)
      · rw [Nat.mod_eq_of_lt ha, hb, Nat.mod_self] at hab; omega
      · rw [ha, Nat.mod_self, Nat.mod_eq_of_lt hb] at hab; omega
      · exact Fin.ext (by omega)
    · intro y
      by_cases hy : y.1 = 0
      · refine ⟨⟨N - 1, by omega⟩, Fin.ext ?_⟩
        simp only [finNext]
        have : N - 1 + 1 = N := by omega
        rw [this, Nat.mod_self, hy]
      · refine ⟨⟨y.1 - 1, by omega⟩, Fin.ext ?_⟩
        simp only [finNext]
        have h1 : y.1 - 1 + 1 = y.1 := by omega
        rw [h1, Nat.mod_eq_of_lt y.2]
  rw [htel, zero_add]

/-- Continuous winding invariance along `[0, 1]`: if `γ : Fin N → ℝ → ℂ` is continuous on `[0, 1]`
and every edge has `cross2 > 0` throughout `[0, 1]`, the total step angle at `s = 1` equals that at `s = 0`. -/
lemma sum_stepAngle_continuous_inv {N : ℕ} (hN : 0 < N) (γ : Fin N → ℝ → ℂ)
    (hcont : ∀ i : Fin N, ContinuousOn (γ i) (Icc 0 1))
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i : Fin N, 0 < cross2 (γ i s) (γ (finNext hN i) s)) :
    ∑ i : Fin N, stepAngle (γ i 1) (γ (finNext hN i) 1) =
    ∑ i : Fin N, stepAngle (γ i 0) (γ (finNext hN i) 0) := by
  let W : ℝ → ℝ := fun s => ∑ i : Fin N, stepAngle (γ i s) (γ (finNext hN i) s)
  have hW_cont : ContinuousOn W (Icc 0 1) := by
    have hterm_cont : ∀ i : Fin N, ContinuousOn (fun s => stepAngle (γ i s) (γ (finNext hN i) s)) (Icc 0 1) := by
      intro i s hs
      have hcr := hpos s hs i
      have hdiv_cont : ContinuousWithinAt (fun t => γ (finNext hN i) t / γ i t) (Icc 0 1) s :=
        (hcont (finNext hN i) s hs).div (hcont i s hs) (ne_zero_left_of_cross2_pos hcr)
      exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
        (Complex.continuousAt_arg (div_mem_slitPlane_of_cross2_pos hcr)) hdiv_cont
    change ContinuousOn (fun s => ∑ i ∈ (Finset.univ : Finset (Fin N)), stepAngle (γ i s) (γ (finNext hN i) s)) (Icc 0 1)
    refine Finset.induction_on (Finset.univ : Finset (Fin N)) ?_ ?_
    · simpa using continuousOn_const
    · intro a S ha ih s hs
      simp_rw [Finset.sum_insert ha]
      exact (hterm_cont a s hs).add (ih s hs)
  have hW_int : ∀ s ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, W s = 2 * Real.pi * (k : ℝ) := by
    intro s hs
    have hcr := hpos s hs
    have hsum := sum_stepAngle_cyclic_eq_two_pi_mul_crossings hN (fun i => γ i s) hcr
    let c : ℕ := (Finset.univ.filter fun i : Fin N => ¬hpProp (γ i s) ∧ hpProp (γ (finNext hN i) s)).card
    refine ⟨(c : ℤ), ?_⟩
    show ∑ i : Fin N, stepAngle (γ i s) (γ (finNext hN i) s) = 2 * Real.pi * ((c : ℤ) : ℝ)
    rw [hsum]
    congr 1
    simp only [c, Int.cast_natCast, Finset.sum_boole]
  by_contra hne
  obtain ⟨k0, hk0⟩ := hW_int 0 ⟨le_refl 0, zero_le_one⟩
  obtain ⟨k1, hk1⟩ := hW_int 1 ⟨zero_le_one, le_refl 1⟩
  have hkne : k0 ≠ k1 := by
    intro heq; apply hne; show W 1 = W 0; rw [hk0, hk1, heq]
  have hmid_val : ∃ m : ℝ, (m ∈ Icc (W 0) (W 1) ∨ m ∈ Icc (W 1) (W 0)) ∧
      ∀ k : ℤ, m ≠ 2 * Real.pi * (k : ℝ) := by
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · refine ⟨2 * Real.pi * ((k0 : ℝ) + 1 / 2), Or.inl ?_, ?_⟩
      · have hle : (k0 : ℝ) + 1 ≤ (k1 : ℝ) := by exact_mod_cast hlt
        constructor <;> nlinarith [Real.pi_pos]
      · intro k hkeq
        have heq : (k0 : ℝ) + 1 / 2 = (k : ℝ) := by nlinarith [Real.pi_pos]
        have : (2 * k0 + 1 : ℤ) = 2 * k := by
          have : ((2 * k0 + 1 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
    · refine ⟨2 * Real.pi * ((k1 : ℝ) + 1 / 2), Or.inr ?_, ?_⟩
      · have hle : (k1 : ℝ) + 1 ≤ (k0 : ℝ) := by exact_mod_cast hgt
        constructor <;> nlinarith [Real.pi_pos]
      · intro k hkeq
        have heq : (k1 : ℝ) + 1 / 2 = (k : ℝ) := by nlinarith [Real.pi_pos]
        have : (2 * k1 + 1 : ℤ) = 2 * k := by
          have : ((2 * k1 + 1 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
  obtain ⟨m, hm_mem, hm_not⟩ := hmid_val
  have hreach : m ∈ W '' Icc 0 1 := by
    rcases hm_mem with h1 | h2
    · exact intermediate_value_Icc zero_le_one hW_cont h1
    · exact intermediate_value_Icc' zero_le_one hW_cont h2
  obtain ⟨s, hs, hWs⟩ := hreach
  obtain ⟨k, hk⟩ := hW_int s hs
  exact hm_not k (hWs.symm.trans hk)

-- ============================================================================
-- Section 3: Open Triangles, Exact Lebesgue Measure, and Star-Polygon Bound
-- ============================================================================

/-- Standard open right triangle `{a + b i | a > 0, b > 0, a + b < 1}` in `ℂ`. -/
def stdOpenTri : Set ℂ :=
  {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1}

/-- Linear map sending `a + b i ↦ a * u + b * v`. -/
noncomputable def triLinear (u v : ℂ) : ℂ →ₗ[ℝ] ℂ :=
  (LinearMap.toSpanSingleton ℝ ℂ u).comp Complex.reLm +
  (LinearMap.toSpanSingleton ℝ ℂ v).comp Complex.imLm

/-- Open triangle with vertices `0, u, v`: `{a * u + b * v | a > 0, b > 0, a + b < 1}`. -/
noncomputable def openTri (u v : ℂ) : Set ℂ :=
  triLinear u v '' stdOpenTri

lemma triLinear_apply (u v z : ℂ) :
    triLinear u v z = (z.re : ℂ) * u + (z.im : ℂ) * v := by
  simp [triLinear, Complex.real_smul]

lemma det_triLinear (u v : ℂ) : LinearMap.det (triLinear u v) = cross2 u v := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI]
  rw [Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.basisOneI, triLinear_apply, cross2]
  ring

lemma isOpen_stdOpenTri : IsOpen stdOpenTri := by
  have h1 : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h3 : IsOpen {z : ℂ | z.re + z.im < 1} :=
    isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const
  exact h1.inter (h2.inter h3)

private lemma volume_image_add_left (c : ℂ) (s : Set ℂ) :
    volume ((fun z : ℂ => c + z) '' s) = volume s := by
  have heq : (fun z : ℂ => c + z) '' s = (fun w : ℂ => (-c) + w) ⁻¹' s := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; simpa [Set.mem_preimage] using hz
    · intro hw; exact ⟨(-c) + w, hw, by ring⟩
  rw [heq, measure_preimage_add]

lemma volume_stdOpenTri : volume stdOpenTri = ENNReal.ofReal (1 / 2) := by
  let Q : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im < 1}
  let T₂ : Set ℂ := {z : ℂ | z.re < 1 ∧ z.im < 1 ∧ 1 < z.re + z.im}
  let D : Set ℂ := {z : ℂ | z ∈ Q ∧ z.re + z.im = 1}
  have hvolQ : volume Q = 1 := by
    have hpre : Q = Complex.measurableEquivRealProd ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
      ext z; simp [Q, Set.mem_prod, Set.mem_Ioo]; tauto
    rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    simp
  have hT2_eq : T₂ = (fun w : ℂ => (1 + Complex.I) + w) '' ((fun z : ℂ => -z) '' stdOpenTri) := by
    ext w
    constructor
    · rintro ⟨hw1, hw2, hw3⟩
      refine ⟨w - (1 + Complex.I), ⟨(1 + Complex.I) - w, ?_, by ring⟩, by ring⟩
      simp only [stdOpenTri, Set.mem_ofPred_eq, Complex.sub_re, Complex.sub_im,
                 Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
                 Complex.I_re, Complex.I_im]
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨_, ⟨z, ⟨hz1, hz2, hz3⟩, rfl⟩, rfl⟩
      simp only [T₂, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
                 Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      exact ⟨by linarith, by linarith, by linarith⟩
  have hvolT2 : volume T₂ = volume stdOpenTri := by
    rw [hT2_eq, volume_image_add_left]
    have hneg_eq : (fun z : ℂ => -z) '' stdOpenTri = triLinear (-1) (-Complex.I) '' stdOpenTri := by
      congr 1; ext z
      rw [triLinear_apply]
      apply Complex.ext <;> simp
    rw [hneg_eq, Measure.addHaar_image_linearMap, det_triLinear]
    have hc : cross2 (-1) (-Complex.I) = 1 := by unfold cross2; simp
    rw [hc, abs_one, ENNReal.ofReal_one, one_mul]
  have hvolD : volume D = 0 := by
    let L : ℂ →ₗ[ℝ] ℝ := Complex.reLm + Complex.imLm
    have hsub : D ⊆ (fun z : ℂ => (1 : ℂ) + z) '' (LinearMap.ker L : Set ℂ) := by
      intro z ⟨_, hsum⟩
      refine ⟨z - 1, ?_, by ring⟩
      change (z - 1).re + (z - 1).im = 0
      simp; linarith
    have hproper : LinearMap.ker L ≠ ⊤ := by
      intro htop
      have h1 : (1 : ℂ) ∈ LinearMap.ker L := by rw [htop]; trivial
      have h2 : (1 : ℂ).re + (1 : ℂ).im = 0 := h1
      simp at h2
    have hzero : volume ((LinearMap.ker L : Set ℂ)) = 0 :=
      Measure.addHaar_submodule volume (LinearMap.ker L) hproper
    have himg : volume ((fun z : ℂ => (1 : ℂ) + z) '' (LinearMap.ker L : Set ℂ)) = 0 := by
      rw [volume_image_add_left, hzero]
    exact measure_mono_null hsub himg
  have hQ_eq : Q = (stdOpenTri ∪ T₂) ∪ D := by
    ext z
    simp only [Q, stdOpenTri, T₂, D, mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases lt_trichotomy (z.re + z.im) 1 with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨h1, h3, hlt⟩)
      · exact Or.inr ⟨⟨h1, h2, h3, h4⟩, heq⟩
      · exact Or.inl (Or.inr ⟨h2, h4, hgt⟩)
    · rintro ((⟨h1, h3, hlt⟩ | ⟨h2, h4, hgt⟩) | ⟨hQ, _⟩)
      · exact ⟨h1, by linarith, h3, by linarith⟩
      · exact ⟨by linarith, h2, by linarith, h4⟩
      · exact hQ
  have hdisj1 : Disjoint stdOpenTri T₂ := by
    rw [Set.disjoint_left]; intro z ⟨_, _, h1⟩ ⟨_, _, h2⟩; linarith
  have hdisj2 : Disjoint (stdOpenTri ∪ T₂) D := by
    rw [Set.disjoint_left]; rintro z (⟨_, _, h1⟩ | ⟨_, _, h2⟩) ⟨_, h3⟩ <;> linarith
  have hT2_open : IsOpen T₂ := by
    have h1 : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
    have h2 : IsOpen {z : ℂ | z.im < 1} := isOpen_lt Complex.continuous_im continuous_const
    have h3 : IsOpen {z : ℂ | 1 < z.re + z.im} :=
      isOpen_lt continuous_const (Complex.continuous_re.add Complex.continuous_im)
    exact h1.inter (h2.inter h3)
  have hD_meas : MeasurableSet D := by
    have hQ_open : IsOpen Q := by
      exact (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          ((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt Complex.continuous_im continuous_const)))
    have hcl : IsClosed {z : ℂ | z.re + z.im = 1} :=
      isClosed_eq (Complex.continuous_re.add Complex.continuous_im) continuous_const
    exact hQ_open.measurableSet.inter hcl.measurableSet
  have hsum : volume Q = volume stdOpenTri + volume stdOpenTri := by
    rw [hQ_eq, measure_union hdisj2 hD_meas, hvolD, add_zero,
        measure_union hdisj1 hT2_open.measurableSet, hvolT2]
  rw [hvolQ] at hsum
  have h2 : (2 : ℝ≥0∞) * volume stdOpenTri = 1 := by
    rw [two_mul]; exact hsum.symm
  have hhalf : volume stdOpenTri = (1 : ℝ≥0∞) / 2 := by
    rw [ENNReal.eq_div_iff (by norm_num) (by norm_num)]
    simpa [mul_comm] using h2
  rw [hhalf, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

lemma volume_openTri {u v : ℂ} (h : 0 < cross2 u v) :
    volume (openTri u v) = ENNReal.ofReal ((1 / 2) * cross2 u v) := by
  unfold openTri
  rw [Measure.addHaar_image_linearMap, det_triLinear, abs_of_pos h, volume_stdOpenTri]
  rw [← ENNReal.ofReal_mul (le_of_lt h), mul_comm]

lemma isOpen_openTri {u v : ℂ} (h : 0 < cross2 u v) : IsOpen (openTri u v) := by
  have hdet : (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (triLinear u v)).det ≠ 0 := by
    rw [LinearMap.det_toMatrix Complex.basisOneI, det_triLinear]
    exact ne_of_gt h
  let e : ℂ ≃ₗ[ℝ] ℂ := LinearEquiv.ofIsUnitDet (isUnit_iff_ne_zero.mpr hdet)
  have he : (e : ℂ → ℂ) = triLinear u v := rfl
  rw [openTri, ← he]
  exact e.toContinuousLinearEquiv.toHomeomorph.isOpenMap _ isOpen_stdOpenTri

lemma openTri_subset_convex {K : Set ℂ} (hK : Convex ℝ K) (h0 : (0 : ℂ) ∈ K)
    {u v : ℂ} (hu : u ∈ K) (hv : v ∈ K) : openTri u v ⊆ K := by
  rintro z ⟨w, ⟨ha, hb, hab⟩, rfl⟩
  rw [triLinear_apply]
  have hs : 0 < w.re + w.im := by linarith
  have hc : (w.re / (w.re + w.im)) • u + (w.im / (w.re + w.im)) • v ∈ K := by
    apply hK hu hv
    · exact div_nonneg (le_of_lt ha) (le_of_lt hs)
    · exact div_nonneg (le_of_lt hb) (le_of_lt hs)
    · field_simp [ne_of_gt hs]
  have hmem : (w.re + w.im) • ((w.re / (w.re + w.im)) • u + (w.im / (w.re + w.im)) • v) +
      (1 - (w.re + w.im)) • (0 : ℂ) ∈ K :=
    hK hc h0 (le_of_lt hs) (by linarith) (by ring)
  have heq : (w.re + w.im) • ((w.re / (w.re + w.im)) • u + (w.im / (w.re + w.im)) • v) +
      (1 - (w.re + w.im)) • (0 : ℂ) = (w.re : ℂ) * u + (w.im : ℂ) * v := by
    simp only [smul_zero, add_zero, smul_add, Complex.real_smul]
    have hne : w.re + w.im ≠ 0 := ne_of_gt hs
    have h1' : (w.re + w.im) * (w.re / (w.re + w.im)) = w.re := mul_div_cancel₀ _ hne
    have h2' : (w.re + w.im) * (w.im / (w.re + w.im)) = w.im := mul_div_cancel₀ _ hne
    rw [← mul_assoc, ← Complex.ofReal_mul, h1', ← mul_assoc, ← Complex.ofReal_mul, h2']
  rwa [heq] at hmem

/-- Every point `z ∈ openTri u v` (with `cross2 u v > 0`) has polar angle strictly between
`θ` and `θ + stepAngle u v`, whenever `u = ‖u‖ * unitVec θ`. -/
lemma openTri_polar_angle {u v z : ℂ} (h : 0 < cross2 u v) (hz : z ∈ openTri u v)
    {θ : ℝ} (hθ : unitVec θ = u / (‖u‖ : ℂ)) :
    z ≠ 0 ∧ ∃ φ ∈ Ioo θ (θ + stepAngle u v), unitVec φ = z / (‖z‖ : ℂ) := by
  rcases hz with ⟨w, ⟨ha, hb, _⟩, rfl⟩
  rw [triLinear_apply]
  set a := w.re
  set b := w.im
  set z' : ℂ := (a : ℂ) * u + (b : ℂ) * v
  have hu : u ≠ 0 := ne_zero_left_of_cross2_pos h
  have hv : v ≠ 0 := ne_zero_right_of_cross2_pos h
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hΔ := stepAngle_mem_Ioo h
  let q : ℂ := z' * unitVec (-θ)
  have hq_eq : q = (a * ‖u‖ : ℝ) + (b * ‖v‖ : ℝ) * unitVec (stepAngle u v) := by
    have hu_eq : u * unitVec (-θ) = (‖u‖ : ℂ) := by
      have h1 : u = (‖u‖ : ℂ) * unitVec θ := by
        rw [hθ, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hnu))]
      conv_lhs => rw [h1]
      rw [mul_assoc, ← unitVec_add, add_neg_cancel, unitVec_zero, mul_one]
    have hv_eq : v * unitVec (-θ) = (‖v‖ : ℂ) * unitVec (stepAngle u v) := by
      rw [unitVec_stepAngle h, ← hθ]
      have hunit_ne : unitVec θ ≠ 0 := by unfold unitVec; exact Complex.exp_ne_zero _
      have hinv : unitVec (-θ) = (unitVec θ)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by rw [← unitVec_add, neg_add_cancel, unitVec_zero])
      have hnv' : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnv)
      rw [hinv]; field_simp [hunit_ne, hnv']
    simp only [q, z', add_mul, mul_assoc, hu_eq, hv_eq]
    push_cast; ring
  have hsin_pos : 0 < Real.sin (stepAngle u v) := Real.sin_pos_of_pos_of_lt_pi hΔ.1 hΔ.2
  have hq_im : 0 < q.im := by
    rw [hq_eq]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
               unitVec_re, unitVec_im, zero_mul, add_zero, zero_add]
    positivity
  have hq_ne : q ≠ 0 := by intro h0; rw [h0] at hq_im; simp at hq_im
  have hz_ne : z' ≠ 0 := by
    intro h0; apply hq_ne; simp [q, h0]
  have hcross_q : 0 < cross2 q (unitVec (stepAngle u v)) := by
    rw [hq_eq, cross2_add_left, cross2_ofReal_mul_left, cross2_self, mul_zero, add_zero]
    unfold cross2
    simp only [Complex.ofReal_re, Complex.ofReal_im, unitVec_re, unitVec_im, zero_mul, sub_zero]
    positivity
  have hq_arg_pos : 0 < q.arg := arg_pos_of_im_pos hq_im
  have hq_arg_lt : q.arg < stepAngle u v := by
    have hq_arg_lt_pi : q.arg < Real.pi := by
      rcases lt_or_eq_of_le (Complex.arg_le_pi q) with h1 | h1
      · exact h1
      · exfalso
        have hsin := Complex.sin_arg q
        rw [h1, Real.sin_pi] at hsin
        have : q.im = 0 := (div_eq_zero_iff.mp hsin.symm).resolve_right (ne_of_gt (norm_pos_iff.mpr hq_ne))
        linarith
    have hsin_diff : 0 < Real.sin (stepAngle u v - q.arg) := by
      rw [Real.sin_sub]
      have hre := Complex.cos_arg hq_ne
      have him := Complex.sin_arg q
      rw [hre, him]
      have hnq : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
      have hcr : Real.sin (stepAngle u v) * (q.re / ‖q‖) - Real.cos (stepAngle u v) * (q.im / ‖q‖) =
          cross2 q (unitVec (stepAngle u v)) / ‖q‖ := by
        unfold cross2; rw [unitVec_re, unitVec_im]; ring
      rw [hcr]; positivity
    by_contra hle
    push Not at hle
    have hnonpos : Real.sin (stepAngle u v - q.arg) ≤ 0 := by
      have hneg : Real.sin (q.arg - stepAngle u v) ≥ 0 :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have : Real.sin (stepAngle u v - q.arg) = -Real.sin (q.arg - stepAngle u v) := by
        rw [← Real.sin_neg]; congr 1; ring
      linarith
    linarith
  refine ⟨hz_ne, θ + q.arg, ⟨by linarith, by linarith⟩, ?_⟩
  rw [unitVec_add]
  have hq_unit : unitVec q.arg = q / (‖q‖ : ℂ) := by
    have hnorm : (‖q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr hq_ne))
    unfold unitVec
    rw [eq_div_iff hnorm, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I q
  rw [hq_unit]
  have hnq_eq : ‖q‖ = ‖z'‖ := by
    simp only [q, norm_mul, norm_unitVec, mul_one]
  rw [hnq_eq]
  simp only [q]
  have hmul : unitVec θ * (z' * unitVec (-θ)) = z' := by
    rw [mul_left_comm, ← unitVec_add, add_neg_cancel, unitVec_zero, mul_one]
  rw [← mul_div_assoc, hmul]

/-- Main Star-Polygon Lebesgue Measure Lower Bound Theorem:
If `K ⊆ ℂ` is convex, `0 ∈ K`, and `v : Fin N → ℂ` (`N > 0`) is a cyclic polygon in `K`
with strictly positive edge cross products and total step angle `2π`, then
`volume K ≥ ENNReal.ofReal ((1 / 2) * ∑ i, cross2 (v i) (v (finNext hN i)))`. -/
theorem starPolygon_volume_ge {K : Set Plane} (hK : Convex ℝ K) (h0 : (0 : ℂ) ∈ K)
    {N : ℕ} (hN : 0 < N) (v : Fin N → ℂ)
    (hv : ∀ i : Fin N, v i ∈ K)
    (hpos : ∀ i : Fin N, 0 < cross2 (v i) (v (finNext hN i)))
    (hwind : ∑ i : Fin N, stepAngle (v i) (v (finNext hN i)) = 2 * Real.pi) :
    ENNReal.ofReal ((1 / 2) * ∑ i : Fin N, cross2 (v i) (v (finNext hN i))) ≤ volume K := by
  let θ : ℕ → ℝ := fun k => angle02pi (v ⟨0, hN⟩) +
    ∑ j : Fin k, if hj : j.1 < N then stepAngle (v ⟨j.1, hj⟩) (v (finNext hN ⟨j.1, hj⟩)) else 0
  have hθ_step : ∀ i : Fin N, θ (i.1 + 1) = θ i.1 + stepAngle (v i) (v (finNext hN i)) := by
    intro i
    simp only [θ, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, i.2, ↓reduceDIte]
    ring
  have hθ_mono : ∀ a b : ℕ, a ≤ b → θ a ≤ θ b := by
    intro a b hab
    induction hab with
    | refl => exact le_refl _
    | @step m _ ih =>
      refine le_trans ih ?_
      simp only [θ, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      have hnn : 0 ≤ (if hm : m < N then stepAngle (v ⟨m, hm⟩) (v (finNext hN ⟨m, hm⟩)) else 0) := by
        split_ifs with hm
        · exact le_of_lt (stepAngle_mem_Ioo (hpos ⟨m, hm⟩)).1
        · exact le_refl 0
      linarith
  have hθ_N : θ N = θ 0 + 2 * Real.pi := by
    simp only [θ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have hsum : (∑ j : Fin N, if hj : j.1 < N then stepAngle (v ⟨j.1, hj⟩) (v (finNext hN ⟨j.1, hj⟩)) else 0) =
        ∑ i : Fin N, stepAngle (v i) (v (finNext hN i)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [j.2]
    rw [hsum, hwind]
  have hθ_unit : ∀ k : ℕ, (hk : k < N) → unitVec (θ k) = v ⟨k, hk⟩ / (‖v ⟨k, hk⟩‖ : ℂ) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [θ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact unitVec_angle02pi (ne_zero_left_of_cross2_pos (hpos ⟨0, hk⟩))
    | succ k ih =>
      intro hk
      have hk' : k < N := by omega
      have hst := hpos ⟨k, hk'⟩
      have hnext : finNext hN ⟨k, hk'⟩ = ⟨k + 1, hk⟩ := by
        apply Fin.ext; simp [finNext, Nat.mod_eq_of_lt hk]
      rw [hθ_step ⟨k, hk'⟩, unitVec_add, ih hk', hnext]
      rw [hnext] at hst
      rw [unitVec_stepAngle hst]
      have hvk : v ⟨k, hk'⟩ ≠ 0 := ne_zero_left_of_cross2_pos hst
      have hnk : (‖v ⟨k, hk'⟩‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr hvk))
      have hv1 : v ⟨k + 1, hk⟩ ≠ 0 := ne_zero_right_of_cross2_pos hst
      have hn1 : (‖v ⟨k + 1, hk⟩‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr hv1))
      field_simp [hvk, hnk, hv1, hn1]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N)) : Set (Fin N))
      (fun i => openTri (v i) (v (finNext hN i))) := by
    intro i _ j _ hij
    simp only [Function.onFun, Set.disjoint_left]
    intro z hzi hzj
    obtain ⟨hz_ne, φi, ⟨hφi1, hφi2⟩, hunit_i⟩ :=
      openTri_polar_angle (hpos i) hzi (hθ_unit i.1 i.2)
    obtain ⟨_, φj, ⟨hφj1, hφj2⟩, hunit_j⟩ :=
      openTri_polar_angle (hpos j) hzj (hθ_unit j.1 j.2)
    rw [← hθ_step i] at hφi2
    rw [← hθ_step j] at hφj2
    have hunit_diff : unitVec (φj - φi) = 1 := by
      rw [sub_eq_add_neg, unitVec_add, unitVec_neg, hunit_j, hunit_i]
      set u := z / (‖z‖ : ℂ)
      have hnu : ‖u‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (ne_of_gt (norm_pos_iff.mpr hz_ne))]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnu]; norm_num
    obtain ⟨k, hk⟩ := (unitVec_eq_one_iff _).mp hunit_diff
    have h0i : θ 0 ≤ θ i.1 := hθ_mono 0 i.1 (Nat.zero_le _)
    have h0j : θ 0 ≤ θ j.1 := hθ_mono 0 j.1 (Nat.zero_le _)
    have hiN : θ (i.1 + 1) ≤ θ N := hθ_mono (i.1 + 1) N i.2
    have hjN : θ (j.1 + 1) ≤ θ N := hθ_mono (j.1 + 1) N j.2
    have hdiff_lt : φj - φi < 2 * Real.pi := by linarith
    have hdiff_gt : -(2 * Real.pi) < φj - φi := by linarith
    have hk0 : k = 0 := by
      have h1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
      have h2 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < 1 := by exact_mod_cast h2
      omega
    subst hk0; simp at hk
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have : θ (i.1 + 1) ≤ θ j.1 := hθ_mono (i.1 + 1) j.1 hlt
      linarith
    · have : θ (j.1 + 1) ≤ θ i.1 := hθ_mono (j.1 + 1) i.1 hgt
      linarith
  have hsub : (⋃ i ∈ (Finset.univ : Finset (Fin N)), openTri (v i) (v (finNext hN i))) ⊆ K := by
    simp only [Set.iUnion_subset_iff]
    intro i _
    exact openTri_subset_convex hK h0 (hv i) (hv (finNext hN i))
  calc ENNReal.ofReal ((1 / 2) * ∑ i : Fin N, cross2 (v i) (v (finNext hN i)))
      = ENNReal.ofReal (∑ i : Fin N, (1 / 2) * cross2 (v i) (v (finNext hN i))) := by
        rw [Finset.mul_sum]
    _ = ∑ i : Fin N, ENNReal.ofReal ((1 / 2) * cross2 (v i) (v (finNext hN i))) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro i _; exact mul_nonneg (by norm_num) (le_of_lt (hpos i))
    _ = ∑ i : Fin N, volume (openTri (v i) (v (finNext hN i))) := by
        refine Finset.sum_congr rfl fun i _ => (volume_openTri (hpos i)).symm
    _ = volume (⋃ i ∈ (Finset.univ : Finset (Fin N)), openTri (v i) (v (finNext hN i))) := by
        rw [measure_biUnion_finset hdisj (fun i _ => (isOpen_openTri (hpos i)).measurableSet)]
    _ ≤ volume K := measure_mono hsub

end C13b
