/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license as described in the file LICENSE.
-/
module

public import C13b.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Test Bodies: Unit-Diameter Disk `D` and Regular Reuleaux `n`-gons `B_n` (`n = 3, 5, 7`)

Defines `disk := Metric.closedBall 0 (1 / 2)` and `reuleaux n := ⋂ k : Fin n, Metric.closedBall (corner n k) 1`
for odd `n ≥ 3`, and proves:
- Convexity, compactness, and `HasExactUnitDiameter` for `disk` and `reuleaux n` (`n = 3, 5, 7`),
- Rotational and conjugation (`star`) symmetries of `disk` and `reuleaux n`.
-/

@[expose] public section

open Set Metric Complex Real

namespace C13b

/-- Closed disk of diameter `1` (radius `1/2`) centered at the origin. -/
noncomputable def disk : Set Plane := Metric.closedBall (0 : ℂ) (1 / 2)

/-- Circumradius `ρ_n = 1 / (2 cos(π / (2n)))` of the regular Reuleaux `n`-gon of width `1`. -/
noncomputable def rho (n : ℕ) : ℝ :=
  1 / (2 * Real.cos (Real.pi / (2 * (n : ℝ))))

/-- Angle `2πk / n` of the `k`-th corner of the regular Reuleaux `n`-gon. -/
noncomputable def cornerAngle (n : ℕ) (k : ℤ) : ℝ :=
  2 * Real.pi * (k : ℝ) / (n : ℝ)

/-- Unit direction vector `e^{i θ}` in `ℂ`. -/
noncomputable def unitVec (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I)

/-- `k`-th corner `V_k = ρ_n e^{2πi k / n}` of the regular Reuleaux `n`-gon. -/
noncomputable def corner (n : ℕ) (k : ℤ) : ℂ :=
  (rho n : ℂ) * unitVec (cornerAngle n k)

/-- Regular Reuleaux `n`-gon of constant width `1`: intersection of closed unit disks centered
at the `n` corners `V_0, ..., V_{n-1}`. -/
noncomputable def reuleaux (n : ℕ) : Set Plane :=
  ⋂ k : Fin n, Metric.closedBall (corner n (k : ℤ)) 1

lemma unitVec_re (θ : ℝ) : (unitVec θ).re = Real.cos θ := by
  simp [unitVec, Complex.exp_ofReal_mul_I_re]

lemma unitVec_im (θ : ℝ) : (unitVec θ).im = Real.sin θ := by
  simp [unitVec, Complex.exp_ofReal_mul_I_im]

lemma norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  simp [unitVec, Complex.norm_exp_ofReal_mul_I]

lemma unitVec_add (α β : ℝ) : unitVec (α + β) = unitVec α * unitVec β := by
  simp [unitVec, add_mul, Complex.exp_add]

lemma unitVec_neg (θ : ℝ) : unitVec (-θ) = star (unitVec θ) := by
  apply Complex.ext <;> simp [unitVec_re, unitVec_im, Real.cos_neg, Real.sin_neg]

lemma unitVec_two_pi_mul_int (m : ℤ) : unitVec (2 * Real.pi * (m : ℝ)) = 1 := by
  apply Complex.ext
  · rw [unitVec_re]; simpa [mul_comm, mul_assoc] using Real.cos_int_mul_two_pi m
  · rw [unitVec_im]; simpa [mul_comm, mul_assoc] using Real.sin_add_int_mul_two_pi 0 m

lemma unitVec_zero : unitVec 0 = 1 := by
  simp [unitVec]

lemma rho_pos {n : ℕ} (hn : 3 ≤ n) : 0 < rho n := by
  unfold rho
  apply div_pos one_pos
  apply mul_pos two_pos
  apply Real.cos_pos_of_mem_Ioo
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  constructor
  · have : 0 < Real.pi / (2 * (n : ℝ)) := by positivity
    linarith [Real.pi_pos]
  · have h1 : (2 : ℝ) < 2 * (n : ℝ) := by linarith
    exact div_lt_div_of_pos_left Real.pi_pos two_pos h1

lemma corner_periodic (n : ℕ) (hn : n ≠ 0) (k m : ℤ) :
    corner n (k + m * (n : ℤ)) = corner n k := by
  unfold corner cornerAngle
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h : 2 * Real.pi * ((k + m * (n : ℤ) : ℤ) : ℝ) / (n : ℝ) =
      2 * Real.pi * (k : ℝ) / (n : ℝ) + 2 * Real.pi * (m : ℝ) := by
    push_cast
    field_simp [hn']
  rw [h, unitVec_add, unitVec_two_pi_mul_int, mul_one]

lemma corner_neg (n : ℕ) (k : ℤ) : corner n (-k) = star (corner n k) := by
  unfold corner cornerAngle
  have h : 2 * Real.pi * ((-k : ℤ) : ℝ) / (n : ℝ) = -(2 * Real.pi * (k : ℝ) / (n : ℝ)) := by
    push_cast; ring
  rw [h, unitVec_neg, Complex.star_def, map_mul, Complex.conj_ofReal]

lemma norm_sub_unitVec (α β : ℝ) :
    ‖unitVec α - unitVec β‖ = 2 * |Real.sin ((α - β) / 2)| := by
  have hsq : ‖unitVec α - unitVec β‖ ^ 2 = (2 * |Real.sin ((α - β) / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, unitVec_re, unitVec_im]
    have h1 : (Real.cos α - Real.cos β) * (Real.cos α - Real.cos β) +
        (Real.sin α - Real.sin β) * (Real.sin α - Real.sin β) =
        2 - 2 * Real.cos (α - β) := by
      rw [Real.cos_sub]
      have ha := Real.cos_sq_add_sin_sq α
      have hb := Real.cos_sq_add_sin_sq β
      nlinarith
    rw [h1, mul_pow, sq_abs]
    have h2 : Real.cos (α - β) = 1 - 2 * Real.sin ((α - β) / 2) ^ 2 := by
      have := Real.cos_two_mul ((α - β) / 2)
      have hs := Real.cos_sq_add_sin_sq ((α - β) / 2)
      have harg : 2 * ((α - β) / 2) = α - β := by ring
      rw [harg] at this
      nlinarith
    linarith
  have hL : 0 ≤ ‖unitVec α - unitVec β‖ := norm_nonneg _
  have hR : 0 ≤ 2 * |Real.sin ((α - β) / 2)| := by positivity
  nlinarith

/-- Distance between corners `V_k` and `V_l` of the regular Reuleaux `n`-gon. -/
lemma dist_corner_eq {n : ℕ} (hn : 3 ≤ n) (k l : ℤ) :
    dist (corner n k) (corner n l) =
      2 * rho n * |Real.sin (Real.pi * ((k - l : ℤ) : ℝ) / (n : ℝ))| := by
  rw [dist_eq_norm, corner, corner, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt (rho_pos hn)), norm_sub_unitVec]
  have harg : (cornerAngle n k - cornerAngle n l) / 2 =
      Real.pi * ((k - l : ℤ) : ℝ) / (n : ℝ) := by
    unfold cornerAngle; push_cast; ring
  rw [harg]; ring

/-- For odd `n = 2m + 1 ≥ 3`, `|V_k - V_l| ≤ 1` for all `k, l`, with equality at `k - l = m`. -/
lemma dist_corner_le_one {m : ℕ} (hm : 1 ≤ m) (k l : ℤ) :
    dist (corner (2 * m + 1) k) (corner (2 * m + 1) l) ≤ 1 := by
  set n := 2 * m + 1
  have hn : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [dist_corner_eq hn]
  -- Reduce (k - l) mod n to r ∈ {0, ..., n-1}
  set d : ℤ := (k - l) % (n : ℤ)
  have hd0 : 0 ≤ d := Int.emod_nonneg (k - l) (by omega)
  have hdn : d < (n : ℤ) := Int.emod_lt_of_pos (k - l) (by omega)
  have hsin_eq : |Real.sin (Real.pi * ((k - l : ℤ) : ℝ) / (n : ℝ))| =
      Real.sin (Real.pi * (d : ℝ) / (n : ℝ)) := by
    have hq : (k - l : ℤ) = (n : ℤ) * ((k - l) / (n : ℤ)) + d := (Int.mul_ediv_add_emod (k - l) (n : ℤ)).symm
    have harg : Real.pi * ((k - l : ℤ) : ℝ) / (n : ℝ) =
        Real.pi * (d : ℝ) / (n : ℝ) + ((k - l) / (n : ℤ) : ℤ) * Real.pi := by
      have hq' : ((k - l : ℤ) : ℝ) = (n : ℝ) * (((k - l) / (n : ℤ) : ℤ) : ℝ) + (d : ℝ) := by
        exact_mod_cast hq
      rw [hq']; field_simp [ne_of_gt hn_pos]; ring
    rw [harg, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    apply abs_of_nonneg
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · have : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd0
      positivity
    · have : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hdn
      have : Real.pi * (d : ℝ) ≤ Real.pi * (n : ℝ) := by nlinarith [Real.pi_pos]
      exact (div_le_iff₀ hn_pos).mpr (by linarith)
  rw [hsin_eq]
  -- Bound sin(π d / n) ≤ cos(π / (2n)) = sin(π m / n)
  have hsin_le : Real.sin (Real.pi * (d : ℝ) / (n : ℝ)) ≤ Real.cos (Real.pi / (2 * (n : ℝ))) := by
    rw [← Real.sin_pi_div_two_sub]
    have harg_eq : Real.pi / 2 - Real.pi / (2 * (n : ℝ)) = Real.pi * (m : ℝ) / (n : ℝ) := by
      have hn' : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast rfl
      field_simp [ne_of_gt hn_pos]; linarith
    rw [harg_eq]
    by_cases hdm : d ≤ (m : ℤ)
    · apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · have : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd0
        have : 0 ≤ Real.pi * (d : ℝ) / (n : ℝ) := by positivity
        linarith [Real.pi_pos]
      · have hn' : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast rfl
        rw [div_le_div_iff₀ hn_pos two_pos]; nlinarith [Real.pi_pos]
      · have hdm' : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hdm
        exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (le_of_lt hn_pos)
    · push Not at hdm
      -- Use sin(π d / n) = sin(π (n - d) / n) with n - d ≤ m!
      have hnd_le : (n : ℤ) - d ≤ (m : ℤ) := by omega
      have hnd_ge : 0 ≤ (n : ℤ) - d := by omega
      have hsym : Real.sin (Real.pi * (d : ℝ) / (n : ℝ)) =
          Real.sin (Real.pi * (((n : ℤ) - d : ℤ) : ℝ) / (n : ℝ)) := by
        rw [← Real.sin_pi_sub]
        congr 1; push_cast; field_simp [ne_of_gt hn_pos]
      rw [hsym]
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · have : (0 : ℝ) ≤ (((n : ℤ) - d : ℤ) : ℝ) := by exact_mod_cast hnd_ge
        have : 0 ≤ Real.pi * (((n : ℤ) - d : ℤ) : ℝ) / (n : ℝ) := by positivity
        linarith [Real.pi_pos]
      · have hn' : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast rfl
        rw [div_le_div_iff₀ hn_pos two_pos]; nlinarith [Real.pi_pos]
      · have hnd' : (((n : ℤ) - d : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnd_le
        exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (le_of_lt hn_pos)
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * (n : ℝ))) := by
    have h := rho_pos hn
    unfold rho at h
    have h2 : 0 < 2 * Real.cos (Real.pi / (2 * (n : ℝ))) := by
      by_contra hc; push Not at hc
      have := div_nonpos_of_nonneg_of_nonpos zero_le_one hc
      linarith
    linarith
  calc 2 * rho n * Real.sin (Real.pi * (d : ℝ) / (n : ℝ))
      ≤ 2 * rho n * Real.cos (Real.pi / (2 * (n : ℝ))) := by
        nlinarith [rho_pos hn]
    _ = 1 := by unfold rho; field_simp [ne_of_gt hcos_pos]

lemma dist_corner_opposite {m : ℕ} (hm : 1 ≤ m) (k : ℤ) :
    dist (corner (2 * m + 1) k) (corner (2 * m + 1) (k + (m : ℤ))) = 1 := by
  set n := 2 * m + 1
  have hn : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [dist_corner_eq hn]
  have hdiff : ((k - (k + (m : ℤ)) : ℤ) : ℝ) = -(m : ℝ) := by push_cast; ring
  rw [hdiff, mul_neg, neg_div, Real.sin_neg, abs_neg]
  have harg : Real.pi * (m : ℝ) / (n : ℝ) = Real.pi / 2 - Real.pi / (2 * (n : ℝ)) := by
    have hn' : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast rfl
    field_simp [ne_of_gt hn_pos]; linarith
  rw [harg, Real.sin_pi_div_two_sub]
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * (n : ℝ))) := by
    apply Real.cos_pos_of_mem_Ioo
    have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    constructor
    · have : 0 < Real.pi / (2 * (n : ℝ)) := by positivity
      linarith [Real.pi_pos]
    · exact div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
  rw [abs_of_pos hcos_pos]
  unfold rho; field_simp [ne_of_gt hcos_pos]

lemma corner_mem_reuleaux {m : ℕ} (hm : 1 ≤ m) (k : ℤ) :
    corner (2 * m + 1) k ∈ reuleaux (2 * m + 1) := by
  simp only [reuleaux, mem_iInter, Metric.mem_closedBall]
  intro j
  exact dist_corner_le_one hm k (j : ℤ)

/-- Support function upper bound on `reuleaux (2m+1)`: for every unit direction `u` within angle
`π / (2n)` of `corner n k`, `⟪x - corner n k, u⟫_ℝ ≤ 0` for all `x ∈ reuleaux n`. -/
lemma inner_sub_corner_le_zero {m : ℕ} (hm : 1 ≤ m) (k : ℤ) {x : ℂ}
    (hx : x ∈ reuleaux (2 * m + 1)) {θ : ℝ}
    (hθ : |θ - cornerAngle (2 * m + 1) k| ≤ Real.pi / (2 * ((2 * m + 1 : ℕ) : ℝ))) :
    (x - corner (2 * m + 1) k).re * Real.cos θ +
      (x - corner (2 * m + 1) k).im * Real.sin θ ≤ 0 := by
  set n := 2 * m + 1
  have hn : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Let A = V_{k + m}, C = V_{k - m}. Both lie in corners of B_n at distance 1 from V_k!
  set V := corner n k
  set A := corner n (k + (m : ℤ))
  set C := corner n (k - (m : ℤ))
  -- x ∈ closedBall A 1 and closedBall C 1
  have hmem : ∀ j : ℤ, dist x (corner n j) ≤ 1 := by
    intro j
    have hmod : corner n j = corner n (j % (n : ℤ)) := by
      have hq := (Int.mul_ediv_add_emod j (n : ℤ)).symm
      conv_lhs => rw [hq, add_comm, mul_comm]
      exact corner_periodic n (by omega) (j % (n : ℤ)) (j / (n : ℤ))
    rw [hmod]
    set r : ℕ := (j % (n : ℤ)).toNat
    have hr_lt : r < n := by
      have h1 := Int.emod_lt_of_pos j (by omega : (0 : ℤ) < n)
      have h2 := Int.emod_nonneg j (by omega : (n : ℤ) ≠ 0)
      omega
    have hr_eq : (r : ℤ) = j % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg j (by omega))
    rw [← hr_eq]
    have hmem' := Set.mem_iInter.mp hx ⟨r, hr_lt⟩
    simpa [Metric.mem_closedBall] using hmem'
  have hdA : dist x A ≤ 1 := hmem (k + m)
  have hdC : dist x C ≤ 1 := hmem (k - m)
  have hVA : dist V A = 1 := dist_corner_opposite hm k
  have hVC : dist V C = 1 := by
    rw [dist_comm]
    have h := dist_corner_opposite hm (k - m)
    have heq : k - (m : ℤ) + (m : ℤ) = k := by ring
    rwa [heq] at h
  -- From |x - A|^2 ≤ 1 and |V - A| = 1, deduce (x - V) · (V - A) ≤ 0
  have hdot : ∀ (Q : ℂ), dist x Q ≤ 1 → dist V Q = 1 →
      (x - V).re * (V - Q).re + (x - V).im * (V - Q).im ≤ 0 := by
    intro Q hxQ hVQ
    have h1 : ‖x - Q‖ ^ 2 ≤ 1 := by
      rw [← dist_eq_norm]; nlinarith [dist_nonneg (x := x) (y := Q)]
    have h2 : ‖V - Q‖ ^ 2 = 1 := by
      rw [← dist_eq_norm, hVQ]; norm_num
    rw [Complex.sq_norm, Complex.normSq_apply] at h1 h2
    have hre : (x - Q).re = (x - V).re + (V - Q).re := by simp
    have him : (x - Q).im = (x - V).im + (V - Q).im := by simp
    rw [hre, him] at h1
    nlinarith [sq_nonneg (x - V).re, sq_nonneg (x - V).im]
  have hdotA := hdot A hdA hVA
  have hdotC := hdot C hdC hVC
  -- Identify V - A and V - C as exact unit vectors at angles α ± π/(2n)!
  set α := cornerAngle n k
  set δ := Real.pi / (2 * (n : ℝ))
  have hVA_vec : V - A = unitVec (α - δ) := by
    have h1 : V - A = (rho n : ℂ) * (unitVec α - unitVec (α + 2 * Real.pi * (m : ℝ) / (n : ℝ))) := by
      simp only [V, A, corner, ← mul_sub]; congr 3; simp only [α, cornerAngle]; push_cast; ring
    rw [h1]
    have h2 : 2 * Real.pi * (m : ℝ) / (n : ℝ) = Real.pi - 2 * δ := by
      have hn' : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast rfl
      unfold δ; field_simp [ne_of_gt hn_pos]; linarith
    rw [h2]
    have hcos_pos : 0 < Real.cos δ := by
      apply Real.cos_pos_of_mem_Ioo
      have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      constructor
      · have : 0 < δ := by unfold δ; positivity
        linarith [Real.pi_pos]
      · unfold δ; exact div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
                 unitVec_re, unitVec_im, zero_mul, sub_zero]
      have htrig : Real.cos α - Real.cos (α + (Real.pi - 2 * δ)) = 2 * Real.cos δ * Real.cos (α - δ) := by
        have ha : α + (Real.pi - 2 * δ) = (α - δ) + (Real.pi - δ) := by ring
        have hb : α = (α - δ) + δ := by ring
        rw [ha]; conv_lhs => arg 1; rw [hb]
        rw [Real.cos_add (α - δ) δ, Real.cos_add (α - δ) (Real.pi - δ), Real.cos_pi_sub, Real.sin_pi_sub]; ring
      have hne : Real.cos (Real.pi / (2 * (n : ℝ))) ≠ 0 := ne_of_gt hcos_pos
      rw [htrig]; unfold rho δ; field_simp [hne]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
                 unitVec_re, unitVec_im, zero_mul, add_zero]
      have htrig : Real.sin α - Real.sin (α + (Real.pi - 2 * δ)) = 2 * Real.cos δ * Real.sin (α - δ) := by
        have ha : α + (Real.pi - 2 * δ) = (α - δ) + (Real.pi - δ) := by ring
        have hb : α = (α - δ) + δ := by ring
        rw [ha]; conv_lhs => arg 1; rw [hb]
        rw [Real.sin_add (α - δ) δ, Real.sin_add (α - δ) (Real.pi - δ), Real.cos_pi_sub, Real.sin_pi_sub]; ring
      have hne : Real.cos (Real.pi / (2 * (n : ℝ))) ≠ 0 := ne_of_gt hcos_pos
      rw [htrig]; unfold rho δ; field_simp [hne]
  have hVC_vec : V - C = unitVec (α + δ) := by
    have h1 : V - C = (rho n : ℂ) * (unitVec α - unitVec (α - 2 * Real.pi * (m : ℝ) / (n : ℝ))) := by
      simp only [V, C, corner, ← mul_sub]; congr 3; simp only [α, cornerAngle]; push_cast; ring
    rw [h1]
    have h2 : 2 * Real.pi * (m : ℝ) / (n : ℝ) = Real.pi - 2 * δ := by
      have hn' : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast rfl
      unfold δ; field_simp [ne_of_gt hn_pos]; linarith
    rw [h2]
    have hcos_pos : 0 < Real.cos δ := by
      apply Real.cos_pos_of_mem_Ioo
      have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      constructor
      · have : 0 < δ := by unfold δ; positivity
        linarith [Real.pi_pos]
      · unfold δ; exact div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
                 unitVec_re, unitVec_im, zero_mul, sub_zero]
      have htrig : Real.cos α - Real.cos (α - (Real.pi - 2 * δ)) = 2 * Real.cos δ * Real.cos (α + δ) := by
        have ha : α - (Real.pi - 2 * δ) = (α + δ) - (Real.pi - δ) := by ring
        have hb : α = (α + δ) - δ := by ring
        rw [ha]; conv_lhs => arg 1; rw [hb]
        rw [Real.cos_sub (α + δ) δ, Real.cos_sub (α + δ) (Real.pi - δ), Real.cos_pi_sub, Real.sin_pi_sub]; ring
      have hne : Real.cos (Real.pi / (2 * (n : ℝ))) ≠ 0 := ne_of_gt hcos_pos
      rw [htrig]; unfold rho δ; field_simp [hne]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
                 unitVec_re, unitVec_im, zero_mul, add_zero]
      have htrig : Real.sin α - Real.sin (α - (Real.pi - 2 * δ)) = 2 * Real.cos δ * Real.sin (α + δ) := by
        have ha : α - (Real.pi - 2 * δ) = (α + δ) - (Real.pi - δ) := by ring
        have hb : α = (α + δ) - δ := by ring
        rw [ha]; conv_lhs => arg 1; rw [hb]
        rw [Real.sin_sub (α + δ) δ, Real.sin_sub (α + δ) (Real.pi - δ), Real.cos_pi_sub, Real.sin_pi_sub]; ring
      have hne : Real.cos (Real.pi / (2 * (n : ℝ))) ≠ 0 := ne_of_gt hcos_pos
      rw [htrig]; unfold rho δ; field_simp [hne]
  -- Write unitVec θ as a nonnegative linear combination of unitVec (α - δ) and unitVec (α + δ)!
  set t := θ - α
  have ht_le : |t| ≤ δ := hθ
  have hδ_pos : 0 < δ := by unfold δ; positivity
  have h2δ_lt_pi : 2 * δ < Real.pi := by
    have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    unfold δ; rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
    nlinarith [Real.pi_pos]
  have hsin2δ_pos : 0 < Real.sin (2 * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) h2δ_lt_pi
  set cA := Real.sin (δ - t) / Real.sin (2 * δ)
  set cC := Real.sin (δ + t) / Real.sin (2 * δ)
  have hcA : 0 ≤ cA := by
    apply div_nonneg _ (le_of_lt hsin2δ_pos)
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · linarith [abs_le.mp ht_le]
    · linarith [abs_le.mp ht_le]
  have hcC : 0 ≤ cC := by
    apply div_nonneg _ (le_of_lt hsin2δ_pos)
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · linarith [abs_le.mp ht_le]
    · linarith [abs_le.mp ht_le]
  have hlin_re : Real.cos θ = cA * Real.cos (α - δ) + cC * Real.cos (α + δ) := by
    have hθeq : θ = α + t := by unfold t; ring
    rw [hθeq]; unfold cA cC
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff (ne_of_gt hsin2δ_pos)]
    rw [Real.sin_two_mul δ, Real.cos_add α t, Real.sin_sub δ t, Real.sin_add δ t, Real.cos_sub α δ, Real.cos_add α δ]; ring
  have hlin_im : Real.sin θ = cA * Real.sin (α - δ) + cC * Real.sin (α + δ) := by
    have hθeq : θ = α + t := by unfold t; ring
    rw [hθeq]; unfold cA cC
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff (ne_of_gt hsin2δ_pos)]
    rw [Real.sin_two_mul δ, Real.sin_add α t, Real.sin_sub δ t, Real.sin_add δ t, Real.sin_sub α δ, Real.sin_add α δ]; ring
  rw [hVA_vec, unitVec_re, unitVec_im] at hdotA
  rw [hVC_vec, unitVec_re, unitVec_im] at hdotC
  rw [hlin_re, hlin_im]
  nlinarith

/-- Every regular Reuleaux `(2m+1)`-gon has diameter at most `1` (in fact constant width `1`). -/
lemma hasUnitDiameter_reuleaux {m : ℕ} (hm : 1 ≤ m) :
    HasUnitDiameter (reuleaux (2 * m + 1)) := by
  set n := 2 * m + 1
  have hn : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  intro x hx y hy
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [dist_eq_norm]
    set θ := (x - y).arg
    -- Find integer q such that |θ - q * π / n| ≤ π / (2n)
    set s := θ * (n : ℝ) / Real.pi
    set q : ℤ := round s
    have hq_dist : |s - (q : ℝ)| ≤ 1 / 2 := abs_sub_round s
    have hθq : |θ - (q : ℝ) * Real.pi / (n : ℝ)| ≤ Real.pi / (2 * (n : ℝ)) := by
      have h1 : θ - (q : ℝ) * Real.pi / (n : ℝ) = (s - (q : ℝ)) * (Real.pi / (n : ℝ)) := by
        unfold s; field_simp [ne_of_gt hn_pos, ne_of_gt Real.pi_pos]
      rw [h1, abs_mul, abs_of_pos (div_pos Real.pi_pos hn_pos)]
      calc |s - (q : ℝ)| * (Real.pi / (n : ℝ))
          ≤ (1 / 2) * (Real.pi / (n : ℝ)) := by nlinarith [div_pos Real.pi_pos hn_pos]
        _ = Real.pi / (2 * (n : ℝ)) := by ring
    -- Note ‖x - y‖ = (x - y).re * cos θ + (x - y).im * sin θ
    have hnorm_eq : ‖x - y‖ = (x - y).re * Real.cos θ + (x - y).im * Real.sin θ := by
      have hre := Complex.cos_arg (sub_ne_zero.mpr hxy)
      have him := Complex.sin_arg (x - y)
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      rw [hre, him]; field_simp [ne_of_gt hpos]
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    -- Case split on parity of q: either q = 2k (direction near V_k) or q = 2k + 1 = 2(k - m) + n (direction near -V_{k-m})!
    rcases Int.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
    · -- q = 2k: θ is within π/(2n) of cornerAngle n k
      have hθk : |θ - cornerAngle n k| ≤ Real.pi / (2 * (n : ℝ)) := by
        have heq : (q : ℝ) * Real.pi / (n : ℝ) = cornerAngle n k := by
          unfold cornerAngle; rw [hk]; push_cast; ring
        rwa [← heq]
      have hx_le := inner_sub_corner_le_zero hm k hx hθk
      -- Also y ∈ closedBall (corner n k) 1, so (corner n k - y) · unitVec θ ≤ 1 by Cauchy-Schwarz!
      have hy_dist : dist y (corner n k) ≤ 1 := by
        have hmod : corner n k = corner n (k % (n : ℤ)) := by
          have hq := (Int.mul_ediv_add_emod k (n : ℤ)).symm
          conv_lhs => rw [hq, add_comm, mul_comm]
          exact corner_periodic n (by omega) (k % (n : ℤ)) (k / (n : ℤ))
        rw [hmod]
        set r : ℕ := (k % (n : ℤ)).toNat
        have hr_lt : r < n := by
          have h1 := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < n)
          have h2 := Int.emod_nonneg k (by omega : (n : ℤ) ≠ 0)
          omega
        have hr_eq : (r : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
        rw [← hr_eq]
        simpa [Metric.mem_closedBall] using Set.mem_iInter.mp hy ⟨r, hr_lt⟩
      have hy_le : (corner n k - y).re * Real.cos θ + (corner n k - y).im * Real.sin θ ≤ 1 := by
        have hcs : ((corner n k - y).re * Real.cos θ + (corner n k - y).im * Real.sin θ) ^ 2 ≤
            ((corner n k - y).re ^ 2 + (corner n k - y).im ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
          nlinarith [sq_nonneg ((corner n k - y).re * Real.sin θ - (corner n k - y).im * Real.cos θ)]
        rw [Real.cos_sq_add_sin_sq, mul_one] at hcs
        have hn2 : (corner n k - y).re ^ 2 + (corner n k - y).im ^ 2 ≤ 1 := by
          have h1 : ‖corner n k - y‖ ^ 2 ≤ 1 := by
            rw [← dist_eq_norm, dist_comm]; nlinarith [dist_nonneg (x := y) (y := corner n k)]
          rw [Complex.sq_norm, Complex.normSq_apply] at h1
          linarith
        nlinarith
      rw [hnorm_eq]
      have hre : (x - y).re = (x - corner n k).re + (corner n k - y).re := by simp
      have him : (x - y).im = (x - corner n k).im + (corner n k - y).im := by simp
      rw [hre, him]; linarith
    · -- q = 2k + 1: θ + π is within π/(2n) of cornerAngle n (k + m + 1)!
      set j : ℤ := k + (m : ℤ) + 1
      have hθj : |(θ + Real.pi) - cornerAngle n j| ≤ Real.pi / (2 * (n : ℝ)) := by
        have heq : (θ + Real.pi) - cornerAngle n j = θ - (q : ℝ) * Real.pi / (n : ℝ) := by
          unfold cornerAngle j
          have hn' : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast rfl
          rw [hk]; push_cast; field_simp [ne_of_gt hn_pos]; rw [hn']; ring
        rwa [heq]
      have hy_le := inner_sub_corner_le_zero hm j hy hθj
      rw [Real.cos_add_pi, Real.sin_add_pi] at hy_le
      have hx_dist : dist x (corner n j) ≤ 1 := by
        have hmod : corner n j = corner n (j % (n : ℤ)) := by
          have hq := (Int.mul_ediv_add_emod j (n : ℤ)).symm
          conv_lhs => rw [hq, add_comm, mul_comm]
          exact corner_periodic n (by omega) (j % (n : ℤ)) (j / (n : ℤ))
        rw [hmod]
        set r : ℕ := (j % (n : ℤ)).toNat
        have hr_lt : r < n := by
          have h1 := Int.emod_lt_of_pos j (by omega : (0 : ℤ) < n)
          have h2 := Int.emod_nonneg j (by omega : (n : ℤ) ≠ 0)
          omega
        have hr_eq : (r : ℤ) = j % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg j (by omega))
        rw [← hr_eq]
        simpa [Metric.mem_closedBall] using Set.mem_iInter.mp hx ⟨r, hr_lt⟩
      have hx_le : (x - corner n j).re * Real.cos θ + (x - corner n j).im * Real.sin θ ≤ 1 := by
        have hcs : ((x - corner n j).re * Real.cos θ + (x - corner n j).im * Real.sin θ) ^ 2 ≤
            ((x - corner n j).re ^ 2 + (x - corner n j).im ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
          nlinarith [sq_nonneg ((x - corner n j).re * Real.sin θ - (x - corner n j).im * Real.cos θ)]
        rw [Real.cos_sq_add_sin_sq, mul_one] at hcs
        have hn2 : (x - corner n j).re ^ 2 + (x - corner n j).im ^ 2 ≤ 1 := by
          have h1 : ‖x - corner n j‖ ^ 2 ≤ 1 := by
            rw [← dist_eq_norm]; nlinarith [dist_nonneg (x := x) (y := corner n j)]
          rw [Complex.sq_norm, Complex.normSq_apply] at h1
          linarith
        nlinarith
      rw [hnorm_eq]
      have hre : (x - y).re = (x - corner n j).re - (y - corner n j).re := by simp
      have him : (x - y).im = (x - corner n j).im - (y - corner n j).im := by simp
      rw [hre, him]; linarith

lemma hasExactUnitDiameter_reuleaux {m : ℕ} (hm : 1 ≤ m) :
    HasExactUnitDiameter (reuleaux (2 * m + 1)) :=
  ⟨hasUnitDiameter_reuleaux hm,
   corner (2 * m + 1) 0, corner_mem_reuleaux hm 0,
   corner (2 * m + 1) (m : ℤ), corner_mem_reuleaux hm (m : ℤ),
   by simpa using dist_corner_opposite hm 0⟩

lemma convex_disk : Convex ℝ disk := convex_closedBall 0 (1 / 2)

lemma isCompact_disk : IsCompact disk := isCompact_closedBall 0 (1 / 2)

lemma hasExactUnitDiameter_disk : HasExactUnitDiameter disk := by
  refine ⟨?_, (1 / 2 : ℂ), ?_, (-1 / 2 : ℂ), ?_, ?_⟩
  · intro x hx y hy
    simp only [disk, Metric.mem_closedBall, dist_zero_right] at hx hy
    calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
      _ = ‖x‖ + ‖y‖ := by simp [dist_zero_right, dist_zero_left]
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hx hy
      _ = 1 := by norm_num
  · simp [disk, Metric.mem_closedBall]
  · simp [disk, Metric.mem_closedBall]
  · rw [dist_eq_norm]
    have : (1 / 2 : ℂ) - (-1 / 2 : ℂ) = 1 := by ring
    rw [this, norm_one]

lemma convex_reuleaux (n : ℕ) : Convex ℝ (reuleaux n) :=
  convex_iInter fun k => convex_closedBall (corner n (k : ℤ)) 1

lemma isCompact_reuleaux {n : ℕ} (hn : 0 < n) : IsCompact (reuleaux n) := by
  have hcl : IsClosed (reuleaux n) := isClosed_iInter fun k => isClosed_closedBall
  have hsub : reuleaux n ⊆ Metric.closedBall (corner n 0) 1 := by
    intro x hx
    exact Set.mem_iInter.mp hx ⟨0, hn⟩
  exact (isCompact_closedBall (corner n 0) 1).of_isClosed_subset hcl hsub

lemma zero_mem_disk : (0 : ℂ) ∈ disk := by
  simp [disk, Metric.mem_closedBall]

-- Symmetries of `disk` and `reuleaux n`
lemma disk_rot_inv (θ : ℝ) : (fun z => unitVec θ * z) '' disk = disk := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    simp only [disk, Metric.mem_closedBall, dist_zero_right] at hz ⊢
    rw [norm_mul, norm_unitVec, one_mul]; exact hz
  · intro hw
    refine ⟨unitVec (-θ) * w, ?_, ?_⟩
    · simp only [disk, Metric.mem_closedBall, dist_zero_right] at hw ⊢
      rw [norm_mul, norm_unitVec, one_mul]; exact hw
    · dsimp only; rw [← mul_assoc, ← unitVec_add, add_neg_cancel, unitVec_zero, one_mul]

lemma disk_conj_inv : (star : ℂ → ℂ) '' disk = disk := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [disk, Metric.mem_closedBall, dist_zero_right] using hz
  · intro hw
    exact ⟨star w, by simpa [disk, Metric.mem_closedBall, dist_zero_right] using hw, star_star w⟩

lemma reuleaux_rot_inv (n : ℕ) (hn : n ≠ 0) (j : ℤ) :
    (fun z => unitVec (cornerAngle n j) * z) '' reuleaux n = reuleaux n := by
  have hmap : ∀ (m : ℤ) {z : ℂ}, z ∈ reuleaux n → unitVec (cornerAngle n m) * z ∈ reuleaux n := by
    intro m z hz
    simp only [reuleaux, mem_iInter, Metric.mem_closedBall] at hz ⊢
    intro k
    have hshift : corner n (k : ℤ) = unitVec (cornerAngle n m) * corner n ((k : ℤ) - m) := by
      unfold corner cornerAngle
      rw [mul_left_comm, ← unitVec_add]
      congr 2; push_cast; ring
    rw [hshift, dist_eq_norm, ← mul_sub, norm_mul, norm_unitVec, one_mul, ← dist_eq_norm]
    have hmod : corner n ((k : ℤ) - m) = corner n (((k : ℤ) - m) % (n : ℤ)) := by
      have hq := (Int.mul_ediv_add_emod ((k : ℤ) - m) (n : ℤ)).symm
      conv_lhs => rw [hq, add_comm, mul_comm]
      exact corner_periodic n hn (((k : ℤ) - m) % (n : ℤ)) (((k : ℤ) - m) / (n : ℤ))
    rw [hmod]
    set r : ℕ := (((k : ℤ) - m) % (n : ℤ)).toNat
    have hr_lt : r < n := by
      have h1 := Int.emod_lt_of_pos ((k : ℤ) - m) (by omega : (0 : ℤ) < n)
      have h2 := Int.emod_nonneg ((k : ℤ) - m) (by omega : (n : ℤ) ≠ 0)
      omega
    have hr_eq : (r : ℤ) = ((k : ℤ) - m) % (n : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg ((k : ℤ) - m) (by omega))
    rw [← hr_eq]
    exact hz ⟨r, hr_lt⟩
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩; exact hmap j hz
  · intro hw
    refine ⟨unitVec (cornerAngle n (-j)) * w, hmap (-j) hw, ?_⟩
    dsimp only; rw [← mul_assoc, ← unitVec_add]
    have h0 : cornerAngle n j + cornerAngle n (-j) = 0 := by
      unfold cornerAngle; push_cast; ring
    rw [h0, unitVec_zero, one_mul]

lemma reuleaux_conj_inv (n : ℕ) (hn : n ≠ 0) :
    (star : ℂ → ℂ) '' reuleaux n = reuleaux n := by
  have hmap : ∀ {z : ℂ}, z ∈ reuleaux n → star z ∈ reuleaux n := by
    intro z hz
    simp only [reuleaux, mem_iInter, Metric.mem_closedBall] at hz ⊢
    intro k
    have h1 : dist (star z) (corner n (k : ℤ)) = dist z (corner n (-(k : ℤ))) := by
      rw [corner_neg, dist_eq_norm, dist_eq_norm, ← Complex.norm_conj (z - star (corner n (k : ℤ))), map_sub, ← Complex.star_def, star_star]
    rw [h1]
    have hmod : corner n (-(k : ℤ)) = corner n ((-(k : ℤ)) % (n : ℤ)) := by
      have hq := (Int.mul_ediv_add_emod (-(k : ℤ)) (n : ℤ)).symm
      conv_lhs => rw [hq, add_comm, mul_comm]
      exact corner_periodic n hn ((-(k : ℤ)) % (n : ℤ)) ((-(k : ℤ)) / (n : ℤ))
    rw [hmod]
    set r : ℕ := ((-(k : ℤ)) % (n : ℤ)).toNat
    have hr_lt : r < n := by
      have h1 := Int.emod_lt_of_pos (-(k : ℤ)) (by omega : (0 : ℤ) < n)
      have h2 := Int.emod_nonneg (-(k : ℤ)) (by omega : (n : ℤ) ≠ 0)
      omega
    have hr_eq : (r : ℤ) = (-(k : ℤ)) % (n : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg (-(k : ℤ)) (by omega))
    rw [← hr_eq]
    exact hz ⟨r, hr_lt⟩
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩; exact hmap hz
  · intro hw; exact ⟨star w, hmap hw, star_star w⟩

end C13b
