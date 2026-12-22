/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license as described in the file LICENSE.
-/
module

public import C13b.StarMeasure
public import C13b.CertChecker

/-!
# Soundness of `SInt` Arithmetic and Precomputed Vertex Tables (`treeD`, `treeB3`, `treeB5`, `treeB7`)

Proves:
1. Exact bridge from `SInt` operations (`sAdd`, `sSub`, `sMul`, `sMulNat`, `sDivPos`, `sCross`,
   `sPosGt`, `hpInt`, `fromBiased`, `normUb`, `ceilDivPos`) to `ℤ` and `ℝ`.
2. Algebraic Chebyshev enclosures (precision `< 2 × 10⁻⁷`, zero `π` approximation) for all
   15 corners of `reuleaux 3`, `reuleaux 5`, `reuleaux 7`.
3. Kernel-verified (`rfl`, depth-9 binary `checkBin`) geometric invariants for all four vertex tables:
   - Containment in `disk`, `reuleaux 3`, `reuleaux 5`, `reuleaux 7`,
   - Norm upper bounds `‖bodyPt b i‖ ≤ qr / S_INT`,
   - Prefix-sum `prefDiff` exact cross-product telescoping,
   - Global step positivity `cross2 > 0` and total winding `2π` for all `‖t‖ ≤ 1/4` and all `θ : ℝ`,
   - Run step-angle telescoping for `disk` and `reuleaux 3/5/7`.
-/

@[expose] public section

open Set Metric Complex Real
open scoped Classical

namespace C13b

-- ============================================================================
-- Section 0: Primitive `Nat` Helpers (bridging `Nat.add` etc. used in `CertChecker`)
-- ============================================================================

lemma natAdd_eq (a b : Nat) : Nat.add a b = a + b := rfl
lemma natSub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
lemma natMul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
lemma natDiv_eq (a b : Nat) : Nat.div a b = a / b := rfl
lemma natMod_eq (a b : Nat) : Nat.mod a b = a % b := rfl

lemma natBle_true {a b : Nat} : Nat.ble a b = true ↔ a ≤ b := Iff.of_eq Nat.ble_eq
lemma natBle_false {a b : Nat} : Nat.ble a b = false ↔ b < a := by
  cases h : Nat.ble a b
  · simp only [true_iff]
    by_contra hle; push Not at hle
    have := natBle_true.mpr hle; rw [this] at h; cases h
  · simp only [Bool.true_eq_false, false_iff, not_lt]
    exact natBle_true.mp h

lemma natBeq_true {a b : Nat} : Nat.beq a b = true ↔ a = b := Iff.of_eq Nat.beq_eq
lemma natBeq_false {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  cases h : Nat.beq a b
  · simp only [true_iff]
    intro heq; subst heq
    have : Nat.beq a a = true := natBeq_true.mpr rfl
    rw [this] at h; cases h
  · simp only [Bool.true_eq_false, false_iff, not_not]
    exact natBeq_true.mp h

-- ============================================================================
-- Section 1: `SInt` Bridge to `ℤ` and `ℝ`
-- ============================================================================

def SInt.toInt (s : SInt) : ℤ :=
  if s.neg then -(s.mag : ℤ) else (s.mag : ℤ)

noncomputable def SInt.toReal (s : SInt) : ℝ :=
  (s.toInt : ℝ)

@[simp] lemma SInt.toInt_sZero : sZero.toInt = 0 := rfl
@[simp] lemma SInt.toInt_sPos (n : Nat) : (sPos n).toInt = (n : ℤ) := rfl
@[simp] lemma SInt.toInt_mk_false (n : Nat) : (SInt.mk false n).toInt = (n : ℤ) := rfl
@[simp] lemma SInt.toInt_mk_true (n : Nat) : (SInt.mk true n).toInt = -(n : ℤ) := rfl

lemma SInt.natAbs_toInt (s : SInt) : s.toInt.natAbs = s.mag := by
  cases s with | mk neg mag => cases neg <;> simp [SInt.toInt]

lemma SInt.abs_toReal (s : SInt) : |s.toReal| = (s.mag : ℝ) := by
  cases s with | mk neg mag =>
    cases neg <;> simp [SInt.toReal, SInt.toInt]

lemma SInt.toInt_sNeg (a : SInt) : (sNeg a).toInt = -a.toInt := by
  cases a with | mk neg mag => cases neg <;> simp [sNeg, SInt.toInt]

lemma SInt.toInt_sAdd (a b : SInt) : (sAdd a b).toInt = a.toInt + b.toInt := by
  cases a with | mk na ma =>
  cases b with | mk nb mb =>
  cases na <;> cases nb <;>
    simp only [sAdd, SInt.toInt, Bool.false_eq_true, ↓reduceIte, natAdd_eq, natSub_eq]
  · omega
  · by_cases h : mb ≤ ma
    · rw [natBle_true.mpr h]; simp only [↓reduceIte, Bool.false_eq_true]; omega
    · rw [natBle_false.mpr (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · by_cases h : ma ≤ mb
    · rw [natBle_true.mpr h]; simp only [↓reduceIte, Bool.false_eq_true]; omega
    · rw [natBle_false.mpr (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · omega

lemma SInt.toInt_sSub (a b : SInt) : (sSub a b).toInt = a.toInt - b.toInt := by
  cases a with | mk na ma =>
  cases b with | mk nb mb =>
  cases na <;> cases nb <;>
    simp only [sSub, SInt.toInt, Bool.false_eq_true, ↓reduceIte, natAdd_eq, natSub_eq]
  · by_cases h : mb ≤ ma
    · rw [natBle_true.mpr h]; simp only [↓reduceIte, Bool.false_eq_true]; omega
    · rw [natBle_false.mpr (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · omega
  · omega
  · by_cases h : ma ≤ mb
    · rw [natBle_true.mpr h]; simp only [↓reduceIte, Bool.false_eq_true]; omega
    · rw [natBle_false.mpr (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

lemma SInt.toInt_sMul (a b : SInt) : (sMul a b).toInt = a.toInt * b.toInt := by
  cases a with | mk na ma =>
  cases b with | mk nb mb =>
  cases na <;> cases nb <;> simp [sMul, SInt.toInt]

lemma SInt.toInt_sMulNat (a : SInt) (k : Nat) : (sMulNat a k).toInt = a.toInt * (k : ℤ) := by
  cases a with | mk na ma =>
  cases na <;> simp [sMulNat, SInt.toInt]

lemma SInt.toInt_sCross (ax ay bx by_ : SInt) :
    (sCross ax ay bx by_).toInt = ax.toInt * by_.toInt - ay.toInt * bx.toInt := by
  simp [sCross, SInt.toInt_sSub, SInt.toInt_sMul]

lemma SInt.toReal_sAdd (a b : SInt) : (sAdd a b).toReal = a.toReal + b.toReal := by
  unfold SInt.toReal; rw [SInt.toInt_sAdd]; push_cast; rfl

lemma SInt.toReal_sSub (a b : SInt) : (sSub a b).toReal = a.toReal - b.toReal := by
  unfold SInt.toReal; rw [SInt.toInt_sSub]; push_cast; rfl

lemma SInt.toReal_sMul (a b : SInt) : (sMul a b).toReal = a.toReal * b.toReal := by
  unfold SInt.toReal; rw [SInt.toInt_sMul]; push_cast; rfl

lemma SInt.toReal_sMulNat (a : SInt) (k : Nat) : (sMulNat a k).toReal = a.toReal * (k : ℝ) := by
  unfold SInt.toReal; rw [SInt.toInt_sMulNat]; push_cast; rfl

lemma SInt.toReal_sCross (ax ay bx by_ : SInt) :
    (sCross ax ay bx by_).toReal = ax.toReal * by_.toReal - ay.toReal * bx.toReal := by
  unfold SInt.toReal; rw [SInt.toInt_sCross]; push_cast; rfl

lemma SInt.sPosGt_iff (a : SInt) (r : Nat) :
    sPosGt a r = true ↔ (r : ℤ) < a.toInt := by
  cases a with | mk neg mag =>
  cases neg
  · simp only [sPosGt, SInt.toInt, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', natBle_false]
    omega
  · simp only [sPosGt, SInt.toInt, ↓reduceIte, Bool.false_eq_true, false_iff]
    omega

lemma SInt.sPosGt_real {a : SInt} {r : Nat} (h : sPosGt a r = true) :
    (r : ℝ) < a.toReal := by
  have hi : (r : ℤ) < a.toInt := (SInt.sPosGt_iff a r).mp h
  unfold SInt.toReal
  exact_mod_cast hi

lemma SInt.sPosGt_mag {a : SInt} {r : Nat} (h : sPosGt a r = true) :
    a.toInt = (a.mag : ℤ) ∧ r < a.mag := by
  cases a with | mk neg mag =>
  cases neg
  · simp only [sPosGt, Bool.not_eq_true', natBle_false] at h
    exact ⟨rfl, h⟩
  · simp [sPosGt] at h

lemma SInt.toInt_fromBiased (x : Nat) : (fromBiased x).toInt = (x : ℤ) - (BOX_BIAS : ℤ) := by
  unfold fromBiased
  by_cases h : BOX_BIAS ≤ x
  · rw [natBle_true.mpr h]; simp only [↓reduceIte, SInt.toInt, Bool.false_eq_true, natSub_eq]; omega
  · rw [natBle_false.mpr (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte, SInt.toInt, natSub_eq]; omega

lemma SInt.sDivPos_err (a : SInt) {d : Nat} (hd : 0 < d) :
    |(sDivPos a d).toReal - a.toReal / (d : ℝ)| < 1 := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  cases a with | mk neg mag =>
  have hdiv : d * (mag / d) ≤ mag ∧ mag < d * (mag / d) + d := by
    constructor
    · exact Nat.mul_div_le mag d
    · have := Nat.div_add_mod mag d
      have := Nat.mod_lt mag hd
      omega
  have h1 : (d : ℝ) * ((mag / d : Nat) : ℝ) ≤ (mag : ℝ) := by exact_mod_cast hdiv.1
  have h2 : (mag : ℝ) < (d : ℝ) * ((mag / d : Nat) : ℝ) + (d : ℝ) := by exact_mod_cast hdiv.2
  have hmul : (d : ℝ) * ((mag : ℝ) / (d : ℝ)) = (mag : ℝ) := mul_div_cancel₀ (mag : ℝ) (ne_of_gt hd')
  have hlo : (mag : ℝ) / (d : ℝ) - 1 < ((mag / d : Nat) : ℝ) := by nlinarith
  have hhi : ((mag / d : Nat) : ℝ) ≤ (mag : ℝ) / (d : ℝ) := by nlinarith
  cases neg <;> simp only [sDivPos, SInt.toReal, SInt.toInt, Bool.false_eq_true, ↓reduceIte,
    Int.cast_neg, Int.cast_natCast, neg_div, natDiv_eq]
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith

lemma ceilDivPos_ge (a : Nat) {d : Nat} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ (ceilDivPos a d : ℝ) := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hd']
  unfold ceilDivPos
  by_cases ha : a = 0
  · subst ha; simp
  · rw [natBeq_false.mpr ha]
    simp only [Bool.false_eq_true, ↓reduceIte, natAdd_eq, natSub_eq, natDiv_eq]
    have hnat : a ≤ (a + d - 1) / d * d := by
      have h1 := Nat.div_add_mod (a + d - 1) d
      have h2 := Nat.mod_lt (a + d - 1) hd
      have h3 : d * ((a + d - 1) / d) = (a + d - 1) / d * d := Nat.mul_comm _ _
      omega
    exact_mod_cast hnat

lemma normUb_sq_ge (x y : Nat) :
    (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≤ (normUb x y : ℝ) ^ 2 := by
  unfold normUb
  by_cases h : y ≤ x
  · rw [natBle_true.mpr h]
    simp only [↓reduceIte, natAdd_eq, natMul_eq, natDiv_eq, Nat.cast_add]
    have hdiv : 7 * y ≤ 16 * ((7 * y + 15) / 16) := by omega
    have hdiv' : (7 : ℝ) * (y : ℝ) ≤ 16 * (((7 * y + 15) / 16 : Nat) : ℝ) := by exact_mod_cast hdiv
    have hle : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
    have hy : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
    nlinarith
  · rw [natBle_false.mpr (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, natAdd_eq, natMul_eq, natDiv_eq, Nat.cast_add]
    have hdiv : 7 * x ≤ 16 * ((7 * x + 15) / 16) := by omega
    have hdiv' : (7 : ℝ) * (x : ℝ) ≤ 16 * (((7 * x + 15) / 16 : Nat) : ℝ) := by exact_mod_cast hdiv
    have hle : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast (show x ≤ y by omega)
    have hx : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
    nlinarith

lemma norm_le_normUb {z : ℂ} {x y : Nat} (hx : |z.re| ≤ (x : ℝ)) (hy : |z.im| ≤ (y : ℝ)) :
    ‖z‖ ≤ (normUb x y : ℝ) := by
  have h1 : ‖z‖ ^ 2 ≤ (normUb x y : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : z.re * z.re ≤ (x : ℝ) ^ 2 := by nlinarith [abs_le.mp hx]
    have him : z.im * z.im ≤ (y : ℝ) ^ 2 := by nlinarith [abs_le.mp hy]
    linarith [normUb_sq_ge x y]
  have hnn : (0 : ℝ) ≤ (normUb x y : ℝ) := Nat.cast_nonneg _
  nlinarith [norm_nonneg z]

lemma hpInt_iff (x y : SInt) :
    hpInt x y = true ↔ (0 < y.toInt ∨ (y.toInt = 0 ∧ 0 < x.toInt)) := by
  cases y with | mk ny my =>
  cases x with | mk nx mx =>
  cases ny <;> cases my <;> cases nx <;>
    simp [hpInt, SInt.toInt, natBeq_false]; omega

lemma hpInt_iff_hpProp {x y : SInt} {s : ℝ} (hs : 0 < s) :
    hpInt x y = true ↔ hpProp ⟨x.toReal / s, y.toReal / s⟩ := by
  rw [hpInt_iff]
  unfold hpProp SInt.toReal
  simp only [div_pos_iff_of_pos_right hs, div_eq_zero_iff, ne_of_gt hs, or_false]
  constructor
  · rintro (hy | ⟨hy, hx⟩)
    · left; exact_mod_cast hy
    · right; exact ⟨by exact_mod_cast hy, by exact_mod_cast hx⟩
  · rintro (hy | ⟨hy, hx⟩)
    · left; exact_mod_cast hy
    · right; exact ⟨by exact_mod_cast hy, by exact_mod_cast hx⟩

-- ============================================================================
-- Section 2: Algebraic Corner Enclosures for `reuleaux 3`, `reuleaux 5`, `reuleaux 7`
-- ============================================================================

private lemma corner_approx_of_bounds {z : ℂ} {cx cy : ℤ}
    (hre : |z.re - (cx : ℝ) / (10000000 : ℝ)| ≤ 1 / (10000000 : ℝ))
    (him : |z.im - (cy : ℝ) / (10000000 : ℝ)| ≤ 1 / (10000000 : ℝ)) :
    ‖z - ⟨(cx : ℝ) / 10000000, (cy : ℝ) / 10000000⟩‖ ≤ 2 / (10000000 : ℝ) := by
  have hsq : ‖z - ⟨(cx : ℝ) / 10000000, (cy : ℝ) / 10000000⟩‖ ^ 2 ≤ (2 / (10000000 : ℝ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    have h1 := abs_le.mp hre
    have h2 := abs_le.mp him
    nlinarith
  nlinarith [norm_nonneg (z - ⟨(cx : ℝ) / 10000000, (cy : ℝ) / 10000000⟩)]

private lemma corner_conj_approx {n : ℕ} (hn : n ≠ 0) {k : ℕ} (hk : k < n) {cx cy : ℤ}
    (h : ‖corner n (k : ℤ) - ⟨(cx : ℝ) / 10000000, (cy : ℝ) / 10000000⟩‖ ≤ 2 / (10000000 : ℝ)) :
    ‖corner n (((n - k) % n : ℕ) : ℤ) - ⟨(cx : ℝ) / 10000000, ((-cy : ℤ) : ℝ) / 10000000⟩‖ ≤ 2 / (10000000 : ℝ) := by
  have heq : corner n (((n - k) % n : ℕ) : ℤ) = star (corner n (k : ℤ)) := by
    rw [← corner_neg]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hlt : n - k < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have h1 : (((n - k : ℕ) : ℤ)) = -(k : ℤ) + 1 * (n : ℤ) := by omega
      rw [h1, corner_periodic n hn]
  rw [heq]
  have hstar : (⟨(cx : ℝ) / 10000000, ((-cy : ℤ) : ℝ) / 10000000⟩ : ℂ) =
      star ⟨(cx : ℝ) / 10000000, (cy : ℝ) / 10000000⟩ := by
    apply Complex.ext <;> simp [neg_div]
  rw [hstar, ← star_sub, Complex.star_def, Complex.norm_conj]
  exact h

/-- `Q = 10^7` approximate integer coordinates for the corners of `B_3`, `B_5`, `B_7`. -/
def approxCorner3 : Fin 3 → ℤ × ℤ
  | ⟨0, _⟩ => (5773503, 0)
  | ⟨1, _⟩ => (-2886751, 5000000)
  | ⟨2, _⟩ => (-2886751, -5000000)

def approxCorner5 : Fin 5 → ℤ × ℤ
  | ⟨0, _⟩ => (5257311, 0)
  | ⟨1, _⟩ => (1624598, 5000000)
  | ⟨2, _⟩ => (-4253254, 3090170)
  | ⟨3, _⟩ => (-4253254, -3090170)
  | ⟨4, _⟩ => (1624598, -5000000)

def approxCorner7 : Fin 7 → ℤ × ℤ
  | ⟨0, _⟩ => (5128584, 0)
  | ⟨1, _⟩ => (3197620, 4009689)
  | ⟨2, _⟩ => (-1141217, 5000000)
  | ⟨3, _⟩ => (-4620695, 2225209)
  | ⟨4, _⟩ => (-4620695, -2225209)
  | ⟨5, _⟩ => (-1141217, -5000000)
  | ⟨6, _⟩ => (3197620, -4009689)

lemma corner3_approx (k : Fin 3) :
    ‖corner 3 (k : ℤ) - ⟨((approxCorner3 k).1 : ℝ) / 10000000, ((approxCorner3 k).2 : ℝ) / 10000000⟩‖ ≤
      2 / (10000000 : ℝ) := by
  have hrho : rho 3 = 1 / Real.sqrt 3 := by
    unfold rho
    have harg : Real.pi / (2 * ((3 : ℕ) : ℝ)) = Real.pi / 6 := by push_cast; ring
    rw [harg, Real.cos_pi_div_six]; field_simp
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr_bounds : (577350269 : ℝ) / 1000000000 < rho 3 ∧ rho 3 < (577350270 : ℝ) / 1000000000 := by
    rw [hrho]
    constructor
    · rw [lt_div_iff₀ hsq3_pos]; nlinarith
    · rw [div_lt_iff₀ hsq3_pos]; nlinarith
  have hk0 : ‖corner 3 0 - ⟨((5773503 : ℤ) : ℝ) / 10000000, ((0 : ℤ) : ℝ) / 10000000⟩‖ ≤ 2 / (10000000 : ℝ) := by
    apply corner_approx_of_bounds
    · simp only [corner, cornerAngle, Int.cast_zero, mul_zero, zero_div, unitVec_zero, mul_one,
                 Complex.ofReal_re]
      push_cast; rw [abs_le]; constructor <;> linarith
    · simp [corner, cornerAngle, unitVec_zero]
  have hk1 : ‖corner 3 1 - ⟨((-2886751 : ℤ) : ℝ) / 10000000, ((5000000 : ℤ) : ℝ) / 10000000⟩‖ ≤ 2 / (10000000 : ℝ) := by
    have hre : (corner 3 1).re = -(rho 3) / 2 := by
      simp only [corner, cornerAngle, Int.cast_one, mul_one, Complex.mul_re, Complex.ofReal_re,
                 Complex.ofReal_im, unitVec_re, unitVec_im, zero_mul, sub_zero]
      have harg : 2 * Real.pi / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by push_cast; ring
      rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    have him : (corner 3 1).im = 1 / 2 := by
      simp only [corner, cornerAngle, Int.cast_one, mul_one, Complex.mul_im, Complex.ofReal_re,
                 Complex.ofReal_im, unitVec_re, unitVec_im, zero_mul, add_zero]
      have harg : 2 * Real.pi / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by push_cast; ring
      rw [harg, Real.sin_pi_sub, Real.sin_pi_div_three, hrho]
      field_simp [ne_of_gt hsq3_pos]
    apply corner_approx_of_bounds
    · rw [hre, abs_le]; push_cast; constructor <;> linarith
    · rw [him, abs_le]; push_cast; constructor <;> norm_num
  fin_cases k
  · simpa [approxCorner3] using hk0
  · simpa [approxCorner3] using hk1
  · have h := corner_conj_approx (n := 3) (by norm_num) (k := 1) (by norm_num) hk1
    simpa [approxCorner3] using h

lemma corner5_approx (k : Fin 5) :
    ‖corner 5 (k : ℤ) - ⟨((approxCorner5 k).1 : ℝ) / 10000000, ((approxCorner5 k).2 : ℝ) / 10000000⟩‖ ≤
      2 / (10000000 : ℝ) := by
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
    have hsq0 : (4 * s ^ 2 + 2 * s - 1) ^ 2 = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (by linarith)
    exact sq_eq_zero_iff.mp hsq0
  have hs_lo : (309016994 : ℝ) / 1000000000 < s := by nlinarith
  have hs_hi : s < (309016995 : ℝ) / 1000000000 := by nlinarith
  have hc_lo : (951056516 : ℝ) / 1000000000 < c := by nlinarith
  have hc_hi : c < (951056517 : ℝ) / 1000000000 := by nlinarith
  have hrho : rho 5 = 1 / (2 * c) := by
    unfold rho c θ; congr 3; push_cast; ring
  have hr_lo : (525731110 : ℝ) / 1000000000 < rho 5 := by
    rw [hrho, lt_div_iff₀ (by linarith)]; linarith
  have hr_hi : rho 5 < (525731115 : ℝ) / 1000000000 := by
    rw [hrho, div_lt_iff₀ (by linarith)]; linarith
  have hcos4 : Real.cos (4 * θ) = s := by
    have : 4 * θ = Real.pi / 2 - θ := by unfold θ; ring
    rw [this, Real.cos_pi_div_two_sub]
  have hsin4 : Real.sin (4 * θ) = c := by
    have : 4 * θ = Real.pi / 2 - θ := by unfold θ; ring
    rw [this, Real.sin_pi_div_two_sub]
  have hcos8 : Real.cos (8 * θ) = -(1 - 2 * s ^ 2) := by
    have : 8 * θ = Real.pi - 2 * θ := by unfold θ; ring
    rw [this, Real.cos_pi_sub, Real.cos_two_mul]; linarith
  have hsin8 : Real.sin (8 * θ) = 2 * s * c := by
    have : 8 * θ = Real.pi - 2 * θ := by unfold θ; ring
    rw [this, Real.sin_pi_sub, Real.sin_two_mul]
  have hk0 : ‖corner 5 0 - ⟨((5257311 : ℤ) : ℝ) / 10000000, ((0 : ℤ) : ℝ) / 10000000⟩‖ ≤ 2 / (10000000 : ℝ) := by
    apply corner_approx_of_bounds
    · simp only [corner, cornerAngle, Int.cast_zero, mul_zero, zero_div, unitVec_zero, mul_one,
                 Complex.ofReal_re]
      push_cast; rw [abs_le]; constructor <;> linarith
    · simp [corner, cornerAngle, unitVec_zero]
  have hk1 : ‖corner 5 1 - ⟨((1624598 : ℤ) : ℝ) / 10000000, ((5000000 : ℤ) : ℝ) / 10000000⟩‖ ≤ 2 / (10000000 : ℝ) := by
    have hre : (corner 5 1).re = rho 5 * s := by
      simp only [corner, cornerAngle, Int.cast_one, mul_one, Complex.mul_re, Complex.ofReal_re,
                 Complex.ofReal_im, unitVec_re, unitVec_im, zero_mul, sub_zero]
      have : 2 * Real.pi / ((5 : ℕ) : ℝ) = 4 * θ := by unfold θ; push_cast; ring
      rw [this, hcos4]
    have him : (corner 5 1).im = 1 / 2 := by
      simp only [corner, cornerAngle, Int.cast_one, mul_one, Complex.mul_im, Complex.ofReal_re,
                 Complex.ofReal_im, unitVec_re, unitVec_im, zero_mul, add_zero]
      have : 2 * Real.pi / ((5 : ℕ) : ℝ) = 4 * θ := by unfold θ; push_cast; ring
      rw [this, hsin4, hrho]; field_simp [ne_of_gt hc_pos]
    apply corner_approx_of_bounds
    · rw [hre, abs_le]; push_cast; constructor <;> nlinarith
    · rw [him, abs_le]; push_cast; constructor <;> norm_num
  have hk2 : ‖corner 5 2 - ⟨((-4253254 : ℤ) : ℝ) / 10000000, ((3090170 : ℤ) : ℝ) / 10000000⟩‖ ≤ 2 / (10000000 : ℝ) := by
    have hre : (corner 5 2).re = -rho 5 * (1 - 2 * s ^ 2) := by
      simp only [corner, cornerAngle, Complex.mul_re, Complex.ofReal_re,
                 Complex.ofReal_im, unitVec_re, unitVec_im, zero_mul, sub_zero]
      have : 2 * Real.pi * ((2 : ℤ) : ℝ) / ((5 : ℕ) : ℝ) = 8 * θ := by unfold θ; push_cast; ring
      rw [this, hcos8]; ring
    have him : (corner 5 2).im = s := by
      simp only [corner, cornerAngle, Complex.mul_im, Complex.ofReal_re,
                 Complex.ofReal_im, unitVec_re, unitVec_im, zero_mul, add_zero]
      have : 2 * Real.pi * ((2 : ℤ) : ℝ) / ((5 : ℕ) : ℝ) = 8 * θ := by unfold θ; push_cast; ring
      rw [this, hsin8, hrho]; field_simp [ne_of_gt hc_pos]
    apply corner_approx_of_bounds
    · rw [hre, abs_le]; push_cast
      have h1 : 1 - 2 * s ^ 2 < 1 - 2 * ((309016994 : ℝ) / 1000000000) ^ 2 := by nlinarith
      have h2 : 1 - 2 * ((309016995 : ℝ) / 1000000000) ^ 2 < 1 - 2 * s ^ 2 := by nlinarith
      constructor <;> nlinarith
    · rw [him, abs_le]; push_cast; constructor <;> linarith
  fin_cases k
  · simpa [approxCorner5] using hk0
  · simpa [approxCorner5] using hk1
  · simpa [approxCorner5] using hk2
  · have h := corner_conj_approx (n := 5) (by norm_num) (k := 2) (by norm_num) hk2
    simpa [approxCorner5] using h
  · have h := corner_conj_approx (n := 5) (by norm_num) (k := 1) (by norm_num) hk1
    simpa [approxCorner5] using h

lemma corner7_approx (k : Fin 7) :
    ‖corner 7 (k : ℤ) - ⟨((approxCorner7 k).1 : ℝ) / 10000000, ((approxCorner7 k).2 : ℝ) / 10000000⟩‖ ≤
      2 / (10000000 : ℝ) := by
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
    have hsq0 : (8 * s ^ 3 - 4 * s ^ 2 - 4 * s + 1) ^ 2 = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (by linarith)
    exact sq_eq_zero_iff.mp hsq0
  have hP_dec : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 / 2 → 0 ≤ b → b ≤ 1 / 2 → a < b →
      (8 * b ^ 3 - 4 * b ^ 2 - 4 * b + 1) < (8 * a ^ 3 - 4 * a ^ 2 - 4 * a + 1) := by
    intro a b ha0 ha1 hb0 hb1 hab
    have hfac : (8 * b ^ 3 - 4 * b ^ 2 - 4 * b + 1) - (8 * a ^ 3 - 4 * a ^ 2 - 4 * a + 1) =
        4 * (b - a) * ((2 * a ^ 2 - a) + (2 * b ^ 2 - b) + (2 * a * b - 1)) := by ring
    have h1 : 2 * a ^ 2 - a ≤ 0 := by nlinarith
    have h2 : 2 * b ^ 2 - b ≤ 0 := by nlinarith
    have h3 : 2 * a * b - 1 ≤ -1 / 2 := by nlinarith
    nlinarith
  have hs_lo : (222520933 : ℝ) / 1000000000 < s := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hpoly7; norm_num at hpoly7
    · have h := hP_dec s (222520933 / 1000000000) (le_of_lt hs_pos) (le_of_lt hs_lt_half) (by norm_num) (by norm_num) hlt
      norm_num at h; linarith
  have hs_hi : s < (222520934 : ℝ) / 1000000000 := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hpoly7; norm_num at hpoly7
    · have h := hP_dec (222520934 / 1000000000) s (by norm_num) (by norm_num) (le_of_lt hs_pos) (le_of_lt hs_lt_half) hlt
      norm_num at h; linarith
  have hc_lo : (974927912 : ℝ) / 1000000000 < c := by nlinarith
  have hc_hi : c < (974927913 : ℝ) / 1000000000 := by nlinarith
  have hrho : rho 7 = 1 / (2 * c) := by
    unfold rho c θ; congr 3; push_cast; ring
  have hr_lo : (512858430 : ℝ) / 1000000000 < rho 7 := by
    rw [hrho, lt_div_iff₀ (by linarith)]; linarith
  have hr_hi : rho 7 < (512858435 : ℝ) / 1000000000 := by
    rw [hrho, div_lt_iff₀ (by linarith)]; linarith
  have hs2_lo : (49515565 : ℝ) / 1000000000 < s ^ 2 := by nlinarith only [hs_lo, hs_pos]
  have hs2_hi : s ^ 2 < (49515567 : ℝ) / 1000000000 := by nlinarith only [hs_hi, hs_pos]
  have hs4_lo : (2451791 : ℝ) / 1000000000 < s ^ 4 := by
    have : s ^ 4 = (s ^ 2) ^ 2 := by ring
    rw [this]; nlinarith only [hs2_lo]
  have hs4_hi : s ^ 4 < (2451792 : ℝ) / 1000000000 := by
    have : s ^ 4 = (s ^ 2) ^ 2 := by ring
    rw [this]; nlinarith only [hs2_lo, hs2_hi]
  have hk0 : ‖corner 7 0 - ⟨((5128584 : ℤ) : ℝ) / 10000000, ((0 : ℤ) : ℝ) / 10000000⟩‖ ≤ 2 / (10000000 : ℝ) := by
    apply corner_approx_of_bounds
    · simp only [corner, cornerAngle, Int.cast_zero, mul_zero, zero_div, unitVec_zero, mul_one,
                 Complex.ofReal_re]
      push_cast; rw [abs_le]; constructor <;> linarith only [hr_lo, hr_hi]
    · simp [corner, cornerAngle, unitVec_zero]
  have hk1 : ‖corner 7 1 - ⟨((3197620 : ℤ) : ℝ) / 10000000, ((4009689 : ℤ) : ℝ) / 10000000⟩‖ ≤ 2 / (10000000 : ℝ) := by
    have hre : (corner 7 1).re = rho 7 * (1 - 8 * s ^ 2 + 8 * s ^ 4) := by
      simp only [corner, cornerAngle, Int.cast_one, mul_one, Complex.mul_re, Complex.ofReal_re,
                 Complex.ofReal_im, unitVec_re, unitVec_im, zero_mul, sub_zero]
      have : 2 * Real.pi / ((7 : ℕ) : ℝ) = 4 * θ := by unfold θ; push_cast; ring
      rw [this, h4c]
    have him : (corner 7 1).im = 2 * s * (1 - 2 * s ^ 2) := by
      simp only [corner, cornerAngle, Int.cast_one, mul_one, Complex.mul_im, Complex.ofReal_re,
                 Complex.ofReal_im, unitVec_re, unitVec_im, zero_mul, add_zero]
      have : 2 * Real.pi / ((7 : ℕ) : ℝ) = 4 * θ := by unfold θ; push_cast; ring
      rw [this, h4s, hrho]; field_simp [ne_of_gt hc_pos]; ring
    apply corner_approx_of_bounds
    · rw [hre, abs_le]; push_cast
      have hA_lo : (623489792 : ℝ) / 1000000000 < 1 - 8 * s ^ 2 + 8 * s ^ 4 := by linarith only [hs2_hi, hs4_lo]
      have hA_hi : 1 - 8 * s ^ 2 + 8 * s ^ 4 < (623489816 : ℝ) / 1000000000 := by linarith only [hs2_lo, hs4_hi]
      constructor <;> nlinarith only [hr_lo, hr_hi, hA_lo, hA_hi]
    · rw [him, abs_le]; push_cast
      have hB_lo : (900968866 : ℝ) / 1000000000 < 1 - 2 * s ^ 2 := by linarith only [hs2_hi]
      have hB_hi : 1 - 2 * s ^ 2 < (900968870 : ℝ) / 1000000000 := by linarith only [hs2_lo]
      constructor <;> nlinarith only [hs_lo, hs_hi, hB_lo, hB_hi]
  have hk2 : ‖corner 7 2 - ⟨((-1141217 : ℤ) : ℝ) / 10000000, ((5000000 : ℤ) : ℝ) / 10000000⟩‖ ≤ 2 / (10000000 : ℝ) := by
    have hre : (corner 7 2).re = -rho 7 * s := by
      simp only [corner, cornerAngle, Complex.mul_re, Complex.ofReal_re,
                 Complex.ofReal_im, unitVec_re, unitVec_im, zero_mul, sub_zero]
      have harg : 2 * Real.pi * ((2 : ℤ) : ℝ) / ((7 : ℕ) : ℝ) = θ + Real.pi / 2 := by unfold θ; push_cast; ring
      rw [harg, Real.cos_add_pi_div_two]; ring
    have him : (corner 7 2).im = 1 / 2 := by
      simp only [corner, cornerAngle, Complex.mul_im, Complex.ofReal_re,
                 Complex.ofReal_im, unitVec_re, unitVec_im, zero_mul, add_zero]
      have harg : 2 * Real.pi * ((2 : ℤ) : ℝ) / ((7 : ℕ) : ℝ) = θ + Real.pi / 2 := by unfold θ; push_cast; ring
      rw [harg, Real.sin_add_pi_div_two, hrho]; change 1 / (2 * c) * c = 1 / 2; field_simp [ne_of_gt hc_pos]
    apply corner_approx_of_bounds
    · rw [hre, abs_le]; push_cast; constructor <;> nlinarith only [hr_lo, hr_hi, hs_lo, hs_hi]
    · rw [him, abs_le]; push_cast; constructor <;> norm_num
  have hk3 : ‖corner 7 3 - ⟨((-4620695 : ℤ) : ℝ) / 10000000, ((2225209 : ℤ) : ℝ) / 10000000⟩‖ ≤ 2 / (10000000 : ℝ) := by
    have hre : (corner 7 3).re = -rho 7 * (1 - 2 * s ^ 2) := by
      simp only [corner, cornerAngle, Complex.mul_re, Complex.ofReal_re,
                 Complex.ofReal_im, unitVec_re, unitVec_im, zero_mul, sub_zero]
      have harg : 2 * Real.pi * ((3 : ℤ) : ℝ) / ((7 : ℕ) : ℝ) = Real.pi - 2 * θ := by unfold θ; push_cast; ring
      rw [harg, Real.cos_pi_sub, h2c]; ring
    have him : (corner 7 3).im = s := by
      simp only [corner, cornerAngle, Complex.mul_im, Complex.ofReal_re,
                 Complex.ofReal_im, unitVec_re, unitVec_im, zero_mul, add_zero]
      have harg : 2 * Real.pi * ((3 : ℤ) : ℝ) / ((7 : ℕ) : ℝ) = Real.pi - 2 * θ := by unfold θ; push_cast; ring
      rw [harg, Real.sin_pi_sub, h2s, hrho]; field_simp [ne_of_gt hc_pos]
    apply corner_approx_of_bounds
    · rw [hre, abs_le]; push_cast
      have hB_lo : (900968866 : ℝ) / 1000000000 < 1 - 2 * s ^ 2 := by linarith only [hs2_hi]
      have hB_hi : 1 - 2 * s ^ 2 < (900968870 : ℝ) / 1000000000 := by linarith only [hs2_lo]
      constructor <;> nlinarith only [hr_lo, hr_hi, hB_lo, hB_hi]
    · rw [him, abs_le]; push_cast; constructor <;> linarith only [hs_lo, hs_hi]
  fin_cases k
  · simpa [approxCorner7] using hk0
  · simpa [approxCorner7] using hk1
  · simpa [approxCorner7] using hk2
  · simpa [approxCorner7] using hk3
  · have h := corner_conj_approx (n := 7) (by norm_num) (k := 3) (by norm_num) hk3
    simpa [approxCorner7] using h
  · have h := corner_conj_approx (n := 7) (by norm_num) (k := 2) (by norm_num) hk2
    simpa [approxCorner7] using h
  · have h := corner_conj_approx (n := 7) (by norm_num) (k := 1) (by norm_num) hk1
    simpa [approxCorner7] using h

-- ============================================================================
-- Section 3: Kernel-Verified Table Invariants (Depth-9 Binary `rfl`)
-- ============================================================================

/-- Complex point represented by a `PtRec` at integer scale `S_INT = 2^20`. -/
noncomputable def ptComplex (p : PtRec) : ℂ :=
  ⟨p.qx.toReal / (S_INT : ℝ), p.qy.toReal / (S_INT : ℝ)⟩

/-- `idx`-th table vertex of body `b` in `ℂ`. -/
noncomputable def bodyPt (b : BodyId) (idx : Nat) : ℂ :=
  ptComplex (bodyGet b idx)

/-- Depth-`k` binary universal check on `lo ≤ i < min (lo + 2^k) hi` (recursion depth ≤ 9!). -/
def checkBin (p : Nat → Bool) (hi lo : Nat) : Nat → Bool
  | 0 => if Nat.ble hi lo then true else p lo
  | k + 1 =>
    checkBin p hi lo k && checkBin p hi (Nat.add lo (2 ^ k)) k

lemma checkBin_sound {p : Nat → Bool} {hi lo k : Nat} (h : checkBin p hi lo k = true) :
    ∀ i, lo ≤ i → i < lo + 2 ^ k → i < hi → p i = true := by
  induction k generalizing lo with
  | zero =>
    intro i hlo hlt hhi
    have heq : i = lo := by omega
    subst heq
    simp only [checkBin, natBle_false.mpr hhi, Bool.false_eq_true, ↓reduceIte] at h
    exact h
  | succ k ih =>
    simp only [checkBin, Bool.and_eq_true, natAdd_eq] at h
    intro i hlo hlt hhi
    by_cases hmid : i < lo + 2 ^ k
    · exact ih h.1 i hlo hmid hhi
    · have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      exact ih h.2 i (by omega) (by omega) hhi

/-- Depth-`k` binary sum of `f i` for `lo ≤ i < min (lo + 2^k) hi`. -/
def sumBin (f : Nat → Nat) (hi lo : Nat) : Nat → Nat
  | 0 => if Nat.ble hi lo then 0 else f lo
  | k + 1 =>
    Nat.add (sumBin f hi lo k) (sumBin f hi (Nat.add lo (2 ^ k)) k)

lemma sumBin_eq (f : Nat → Nat) (hi lo k : Nat) :
    sumBin f hi lo k = ∑ j : Fin (2 ^ k), if lo + j.1 < hi then f (lo + j.1) else 0 := by
  induction k generalizing lo with
  | zero =>
    simp only [sumBin, Nat.pow_zero, Fin.sum_univ_one, Fin.val_zero, add_zero]
    by_cases h : lo < hi
    · rw [natBle_false.mpr h]; simp [h]
    · rw [natBle_true.mpr (by omega)]; simp [h]
  | succ k ih =>
    simp only [sumBin, natAdd_eq]
    rw [ih lo, ih (lo + 2 ^ k)]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have hcast : (∑ j : Fin (2 ^ (k + 1)), if lo + j.1 < hi then f (lo + j.1) else 0) =
        ∑ j : Fin (2 ^ k + 2 ^ k), if lo + j.1 < hi then f (lo + j.1) else 0 := by
      refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun x _ => ⟨⟨x.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
    rw [hcast, Fin.sum_univ_add]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.val_natAdd, Nat.add_assoc]

private def checkDiskPt (i : Nat) : Bool :=
  let p := t8Get treeD i
  Nat.ble (Nat.add (Nat.mul p.qx.mag p.qx.mag) (Nat.mul p.qy.mag p.qy.mag)) 274877906944

/-- Pure `SInt`/`Nat` corner distance check: `(10^7 * qx - S * cx)^2 + (10^7 * qy - S * cy)^2 ≤ (S * 9999995)^2`. -/
private def checkCornerDist (cx cy : SInt) (p : PtRec) : Bool :=
  let dx := sSub (sMulNat p.qx 10000000) (sMulNat cx S_INT)
  let dy := sSub (sMulNat p.qy 10000000) (sMulNat cy S_INT)
  Nat.ble (Nat.add (Nat.mul dx.mag dx.mag) (Nat.mul dy.mag dy.mag))
    (Nat.mul 10485754757120 10485754757120)

private def checkReul3Pt (i : Nat) : Bool :=
  let p := t8Get treeB3 i
  checkCornerDist ⟨false, 5773503⟩ ⟨false, 0⟩ p &&
  checkCornerDist ⟨true, 2886751⟩ ⟨false, 5000000⟩ p &&
  checkCornerDist ⟨true, 2886751⟩ ⟨true, 5000000⟩ p

private def checkReul5Pt (i : Nat) : Bool :=
  let p := t8Get treeB5 i
  checkCornerDist ⟨false, 5257311⟩ ⟨false, 0⟩ p &&
  checkCornerDist ⟨false, 1624598⟩ ⟨false, 5000000⟩ p &&
  checkCornerDist ⟨true, 4253254⟩ ⟨false, 3090170⟩ p &&
  checkCornerDist ⟨true, 4253254⟩ ⟨true, 3090170⟩ p &&
  checkCornerDist ⟨false, 1624598⟩ ⟨true, 5000000⟩ p

private def checkReul7Pt (i : Nat) : Bool :=
  let p := t8Get treeB7 i
  checkCornerDist ⟨false, 5128584⟩ ⟨false, 0⟩ p &&
  checkCornerDist ⟨false, 3197620⟩ ⟨false, 4009689⟩ p &&
  checkCornerDist ⟨true, 1141217⟩ ⟨false, 5000000⟩ p &&
  checkCornerDist ⟨true, 4620695⟩ ⟨false, 2225209⟩ p &&
  checkCornerDist ⟨true, 4620695⟩ ⟨true, 2225209⟩ p &&
  checkCornerDist ⟨true, 1141217⟩ ⟨true, 5000000⟩ p &&
  checkCornerDist ⟨false, 3197620⟩ ⟨true, 4009689⟩ p

private def checkQrPt (b : BodyId) (i : Nat) : Bool :=
  let p := bodyGet b i
  Nat.ble (Nat.add (Nat.mul p.qx.mag p.qx.mag) (Nat.mul p.qy.mag p.qy.mag)) (Nat.mul p.qr p.qr)

private def checkDiskHp (i : Nat) : Bool :=
  let p := t8Get treeD i
  let h := hpInt p.qx p.qy
  if Nat.ble 256 i then !h else h

private def checkStep (b : BodyId) (reul : Bool) (i : Nat) : Bool :=
  let n := bodyLen b
  let p1 := bodyGet b i
  let p2 := bodyGet b (Nat.mod (Nat.add i 1) n)
  let c := sCross p1.qx p1.qy p2.qx p2.qy
  if !(sPosGt c 0) then false
  else
    let prefOk :=
      if Nat.beq (Nat.add i 1) n then Nat.beq (Nat.add p1.pref c.mag) (bodyTotalPref b)
      else Nat.beq (Nat.add p1.pref c.mag) p2.pref
    let suppOk :=
      if !reul then true
      else
        let dx := sSub p2.qx p1.qx
        let dy := sSub p2.qy p1.qy
        let d2 := Nat.add (Nat.mul dx.mag dx.mag) (Nat.mul dy.mag dy.mag)
        !(Nat.ble (Nat.mul 64 (Nat.mul c.mag c.mag)) (Nat.mul 9 (Nat.mul S2_INT d2)))
    prefOk && suppOk

private def crossAt (b : BodyId) (i : Nat) : Nat :=
  let p1 := bodyGet b i
  let p2 := bodyGet b (Nat.mod (Nat.add i 1) (bodyLen b))
  if !(hpInt p1.qx p1.qy) && hpInt p2.qx p2.qy then 1 else 0

private lemma ok_disk_pts : checkBin checkDiskPt lenD 0 9 = true := rfl
private lemma ok_reul3_pts : checkBin checkReul3Pt lenB3 0 9 = true := rfl
private lemma ok_reul5_pts : checkBin checkReul5Pt lenB5 0 9 = true := rfl
private lemma ok_reul7_pts : checkBin checkReul7Pt lenB7 0 9 = true := rfl

private lemma ok_qr_d : checkBin (checkQrPt .d) lenD 0 9 = true := rfl
private lemma ok_qr_b3 : checkBin (checkQrPt .b3) lenB3 0 9 = true := rfl
private lemma ok_qr_b5 : checkBin (checkQrPt .b5) lenB5 0 9 = true := rfl
private lemma ok_qr_b7 : checkBin (checkQrPt .b7) lenB7 0 9 = true := rfl

private lemma ok_disk_hp : checkBin checkDiskHp lenD 0 9 = true := rfl

private lemma ok_step_d : checkBin (checkStep .d false) lenD 0 9 = true := rfl
private lemma ok_step_b3 : checkBin (checkStep .b3 true) lenB3 0 9 = true := rfl
private lemma ok_step_b5 : checkBin (checkStep .b5 true) lenB5 0 9 = true := rfl
private lemma ok_step_b7 : checkBin (checkStep .b7 true) lenB7 0 9 = true := rfl

private lemma ok_pref0_d : (bodyGet .d 0).pref = 0 := rfl
private lemma ok_pref0_b3 : (bodyGet .b3 0).pref = 0 := rfl
private lemma ok_pref0_b5 : (bodyGet .b5 0).pref = 0 := rfl
private lemma ok_pref0_b7 : (bodyGet .b7 0).pref = 0 := rfl

private lemma ok_cr_d : sumBin (crossAt .d) lenD 0 9 = 1 := rfl
private lemma ok_cr_b3 : sumBin (crossAt .b3) lenB3 0 9 = 1 := rfl
private lemma ok_cr_b5 : sumBin (crossAt .b5) lenB5 0 9 = 1 := rfl
private lemma ok_cr_b7 : sumBin (crossAt .b7) lenB7 0 9 = 1 := rfl

-- ============================================================================
-- Section 4: Geometric Soundness Theorems for Vertex Tables
-- ============================================================================

lemma bodyLen_pos (b : BodyId) : 0 < bodyLen b := by
  cases b <;> decide

lemma bodyLen_le_512 (b : BodyId) : bodyLen b ≤ 512 := by
  cases b <;> decide

lemma bodyPt_mem_disk {i : Nat} (hi : i < lenD) : bodyPt .d i ∈ disk := by
  have h := checkBin_sound ok_disk_pts i (Nat.zero_le _) (by have : lenD = 512 := rfl; omega) hi
  simp only [checkDiskPt, natAdd_eq, natMul_eq, natBle_true] at h
  simp only [disk, Metric.mem_closedBall, dist_zero_right, bodyPt, bodyGet, ptComplex]
  have hsq : ‖(⟨(t8Get treeD i).qx.toReal / (S_INT : ℝ), (t8Get treeD i).qy.toReal / (S_INT : ℝ)⟩ : ℂ)‖ ^ 2 ≤
      (1 / 2 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only
    have hre : (t8Get treeD i).qx.toReal ^ 2 = ((t8Get treeD i).qx.mag : ℝ) ^ 2 := by
      rw [← sq_abs, SInt.abs_toReal]
    have him : (t8Get treeD i).qy.toReal ^ 2 = ((t8Get treeD i).qy.mag : ℝ) ^ 2 := by
      rw [← sq_abs, SInt.abs_toReal]
    have hnat : ((t8Get treeD i).qx.mag : ℝ) ^ 2 + ((t8Get treeD i).qy.mag : ℝ) ^ 2 ≤ (274877906944 : ℝ) := by
      have h'' : (((t8Get treeD i).qx.mag * (t8Get treeD i).qx.mag +
          (t8Get treeD i).qy.mag * (t8Get treeD i).qy.mag : Nat) : ℝ) ≤ (274877906944 : ℝ) := by
        exact_mod_cast h
      push_cast at h''; linarith
    have hS : (S_INT : ℝ) = 1048576 := by unfold S_INT; norm_num
    rw [hS]
    nlinarith
  nlinarith [norm_nonneg (⟨(t8Get treeD i).qx.toReal / (S_INT : ℝ), (t8Get treeD i).qy.toReal / (S_INT : ℝ)⟩ : ℂ)]

private lemma dist_corner_le_one_of_check {p : PtRec} {c : ℂ} {cx cy : SInt}
    (hc : ‖c - ⟨(cx.toInt : ℝ) / 10000000, (cy.toInt : ℝ) / 10000000⟩‖ ≤ 2 / (10000000 : ℝ))
    (hchk : checkCornerDist cx cy p = true) :
    dist (ptComplex p) c ≤ 1 := by
  simp only [checkCornerDist, natAdd_eq, natMul_eq, natBle_true] at hchk
  set c0 : ℂ := ⟨(cx.toInt : ℝ) / 10000000, (cy.toInt : ℝ) / 10000000⟩
  have hd0 : ‖ptComplex p - c0‖ ≤ (9999995 : ℝ) / 10000000 := by
    have hsq : ‖ptComplex p - c0‖ ^ 2 ≤ ((9999995 : ℝ) / 10000000) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [ptComplex, c0, Complex.sub_re, Complex.sub_im, SInt.toReal]
      set dx := sSub (sMulNat p.qx 10000000) (sMulNat cx S_INT)
      set dy := sSub (sMulNat p.qy 10000000) (sMulNat cy S_INT)
      have hdx_r : dx.toReal = 10000000 * (p.qx.toInt : ℝ) - (S_INT : ℝ) * (cx.toInt : ℝ) := by
        show (sSub (sMulNat p.qx 10000000) (sMulNat cx S_INT)).toReal = _
        rw [SInt.toReal_sSub, SInt.toReal_sMulNat, SInt.toReal_sMulNat]; unfold SInt.toReal; push_cast; ring
      have hdy_r : dy.toReal = 10000000 * (p.qy.toInt : ℝ) - (S_INT : ℝ) * (cy.toInt : ℝ) := by
        show (sSub (sMulNat p.qy 10000000) (sMulNat cy S_INT)).toReal = _
        rw [SInt.toReal_sSub, SInt.toReal_sMulNat, SInt.toReal_sMulNat]; unfold SInt.toReal; push_cast; ring
      have hdx2 : dx.toReal ^ 2 = (dx.mag : ℝ) ^ 2 := by rw [← sq_abs, SInt.abs_toReal]
      have hdy2 : dy.toReal ^ 2 = (dy.mag : ℝ) ^ 2 := by rw [← sq_abs, SInt.abs_toReal]
      have hchk' : (dx.mag : ℝ) ^ 2 + (dy.mag : ℝ) ^ 2 ≤ (10485754757120 : ℝ) ^ 2 := by
        have h1 : ((dx.mag * dx.mag + dy.mag * dy.mag : Nat) : ℝ) ≤
            ((10485754757120 * 10485754757120 : Nat) : ℝ) := by exact_mod_cast hchk
        push_cast at h1; linarith
      have hS : (S_INT : ℝ) = 1048576 := by unfold S_INT; norm_num
      rw [hS] at hdx_r hdy_r ⊢
      have hid : ((p.qx.toInt : ℝ) / 1048576 - (cx.toInt : ℝ) / 10000000) *
          ((p.qx.toInt : ℝ) / 1048576 - (cx.toInt : ℝ) / 10000000) +
          ((p.qy.toInt : ℝ) / 1048576 - (cy.toInt : ℝ) / 10000000) *
          ((p.qy.toInt : ℝ) / 1048576 - (cy.toInt : ℝ) / 10000000) =
          (dx.toReal ^ 2 + dy.toReal ^ 2) / (1048576 * 10000000 : ℝ) ^ 2 := by
        rw [hdx_r, hdy_r]; ring
      rw [hid, hdx2, hdy2]
      nlinarith only [hchk']
    nlinarith [norm_nonneg (ptComplex p - c0)]
  calc dist (ptComplex p) c
      = ‖ptComplex p - c‖ := dist_eq_norm _ _
    _ = ‖(ptComplex p - c0) - (c - c0)‖ := by congr 1; ring
    _ ≤ ‖ptComplex p - c0‖ + ‖c - c0‖ := norm_sub_le _ _
    _ ≤ (9999995 : ℝ) / 10000000 + 2 / 10000000 := add_le_add hd0 hc
    _ ≤ 1 := by norm_num

lemma bodyPt_mem_reuleaux3 {i : Nat} (hi : i < lenB3) : bodyPt .b3 i ∈ reuleaux 3 := by
  have h := checkBin_sound ok_reul3_pts i (Nat.zero_le _) (by have : lenB3 = 192 := rfl; omega) hi
  simp only [checkReul3Pt, Bool.and_eq_true] at h
  simp only [reuleaux, mem_iInter, Metric.mem_closedBall, bodyPt, bodyGet]
  intro k
  fin_cases k
  · exact dist_corner_le_one_of_check (by simpa [approxCorner3] using corner3_approx ⟨0, by norm_num⟩) h.1.1
  · exact dist_corner_le_one_of_check (by simpa [approxCorner3] using corner3_approx ⟨1, by norm_num⟩) h.1.2
  · exact dist_corner_le_one_of_check (by simpa [approxCorner3] using corner3_approx ⟨2, by norm_num⟩) h.2

lemma bodyPt_mem_reuleaux5 {i : Nat} (hi : i < lenB5) : bodyPt .b5 i ∈ reuleaux 5 := by
  have h := checkBin_sound ok_reul5_pts i (Nat.zero_le _) (by have : lenB5 = 320 := rfl; omega) hi
  simp only [checkReul5Pt, Bool.and_eq_true] at h
  simp only [reuleaux, mem_iInter, Metric.mem_closedBall, bodyPt, bodyGet]
  intro k
  fin_cases k
  · exact dist_corner_le_one_of_check (by simpa [approxCorner5] using corner5_approx ⟨0, by norm_num⟩) h.1.1.1.1
  · exact dist_corner_le_one_of_check (by simpa [approxCorner5] using corner5_approx ⟨1, by norm_num⟩) h.1.1.1.2
  · exact dist_corner_le_one_of_check (by simpa [approxCorner5] using corner5_approx ⟨2, by norm_num⟩) h.1.1.2
  · exact dist_corner_le_one_of_check (by simpa [approxCorner5] using corner5_approx ⟨3, by norm_num⟩) h.1.2
  · exact dist_corner_le_one_of_check (by simpa [approxCorner5] using corner5_approx ⟨4, by norm_num⟩) h.2

lemma bodyPt_mem_reuleaux7 {i : Nat} (hi : i < lenB7) : bodyPt .b7 i ∈ reuleaux 7 := by
  have h := checkBin_sound ok_reul7_pts i (Nat.zero_le _) (by have : lenB7 = 448 := rfl; omega) hi
  simp only [checkReul7Pt, Bool.and_eq_true] at h
  simp only [reuleaux, mem_iInter, Metric.mem_closedBall, bodyPt, bodyGet]
  intro k
  fin_cases k
  · exact dist_corner_le_one_of_check (by simpa [approxCorner7] using corner7_approx ⟨0, by norm_num⟩) h.1.1.1.1.1.1
  · exact dist_corner_le_one_of_check (by simpa [approxCorner7] using corner7_approx ⟨1, by norm_num⟩) h.1.1.1.1.1.2
  · exact dist_corner_le_one_of_check (by simpa [approxCorner7] using corner7_approx ⟨2, by norm_num⟩) h.1.1.1.1.2
  · exact dist_corner_le_one_of_check (by simpa [approxCorner7] using corner7_approx ⟨3, by norm_num⟩) h.1.1.1.2
  · exact dist_corner_le_one_of_check (by simpa [approxCorner7] using corner7_approx ⟨4, by norm_num⟩) h.1.1.2
  · exact dist_corner_le_one_of_check (by simpa [approxCorner7] using corner7_approx ⟨5, by norm_num⟩) h.1.2
  · exact dist_corner_le_one_of_check (by simpa [approxCorner7] using corner7_approx ⟨6, by norm_num⟩) h.2

lemma bodyPt_norm_le_qr (b : BodyId) {i : Nat} (hi : i < bodyLen b) :
    ‖bodyPt b i‖ ≤ ((bodyGet b i).qr : ℝ) / (S_INT : ℝ) := by
  have hi512 : i < 0 + 2 ^ 9 := by have := bodyLen_le_512 b; omega
  have hchk : checkQrPt b i = true := by
    cases b
    · exact checkBin_sound ok_qr_d i (Nat.zero_le _) hi512 hi
    · exact checkBin_sound ok_qr_b3 i (Nat.zero_le _) hi512 hi
    · exact checkBin_sound ok_qr_b5 i (Nat.zero_le _) hi512 hi
    · exact checkBin_sound ok_qr_b7 i (Nat.zero_le _) hi512 hi
  simp only [checkQrPt, natAdd_eq, natMul_eq, natBle_true] at hchk
  have hS : (0 : ℝ) < (S_INT : ℝ) := by unfold S_INT; norm_num
  have hsq : ‖bodyPt b i‖ ^ 2 ≤ (((bodyGet b i).qr : ℝ) / (S_INT : ℝ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [bodyPt, ptComplex]
    have hre : (bodyGet b i).qx.toReal ^ 2 = ((bodyGet b i).qx.mag : ℝ) ^ 2 := by
      rw [← sq_abs, SInt.abs_toReal]
    have him : (bodyGet b i).qy.toReal ^ 2 = ((bodyGet b i).qy.mag : ℝ) ^ 2 := by
      rw [← sq_abs, SInt.abs_toReal]
    have hnat : ((bodyGet b i).qx.mag : ℝ) ^ 2 + ((bodyGet b i).qy.mag : ℝ) ^ 2 ≤
        ((bodyGet b i).qr : ℝ) ^ 2 := by
      have h1 : (((bodyGet b i).qx.mag * (bodyGet b i).qx.mag +
          (bodyGet b i).qy.mag * (bodyGet b i).qy.mag : Nat) : ℝ) ≤
          (((bodyGet b i).qr * (bodyGet b i).qr : Nat) : ℝ) := by exact_mod_cast hchk
      push_cast at h1; linarith
    have hdiv : ((bodyGet b i).qx.toReal / (S_INT : ℝ)) * ((bodyGet b i).qx.toReal / (S_INT : ℝ)) +
        ((bodyGet b i).qy.toReal / (S_INT : ℝ)) * ((bodyGet b i).qy.toReal / (S_INT : ℝ)) =
        ((bodyGet b i).qx.toReal ^ 2 + (bodyGet b i).qy.toReal ^ 2) / (S_INT : ℝ) ^ 2 := by ring
    rw [hdiv, hre, him, div_pow]
    exact div_le_div_of_nonneg_right hnat (by positivity)
  have hnn : 0 ≤ ((bodyGet b i).qr : ℝ) / (S_INT : ℝ) := by positivity
  nlinarith [norm_nonneg (bodyPt b i)]

private def isReul : BodyId → Bool | .d => false | _ => true

private lemma step_ok_all (b : BodyId) {i : Nat} (hi : i < bodyLen b) :
    checkStep b (isReul b) i = true := by
  have hi512 : i < 0 + 2 ^ 9 := by have := bodyLen_le_512 b; omega
  cases b
  · exact checkBin_sound ok_step_d i (Nat.zero_le _) hi512 hi
  · exact checkBin_sound ok_step_b3 i (Nat.zero_le _) hi512 hi
  · exact checkBin_sound ok_step_b5 i (Nat.zero_le _) hi512 hi
  · exact checkBin_sound ok_step_b7 i (Nat.zero_le _) hi512 hi

private lemma step_cross_pos_and_pref (b : BodyId) {i : Nat} (hi : i < bodyLen b) :
    let n := bodyLen b
    let p1 := bodyGet b i
    let p2 := bodyGet b ((i + 1) % n)
    let c := sCross p1.qx p1.qy p2.qx p2.qy
    c.toInt = (c.mag : ℤ) ∧ 0 < c.mag ∧
      (if i + 1 = n then p1.pref + c.mag = bodyTotalPref b else p1.pref + c.mag = p2.pref) := by
  have h := step_ok_all b hi
  simp only [checkStep, natAdd_eq, natMod_eq] at h
  by_cases hc : sPosGt (sCross (bodyGet b i).qx (bodyGet b i).qy
      (bodyGet b ((i + 1) % bodyLen b)).qx (bodyGet b ((i + 1) % bodyLen b)).qy) 0 = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    obtain ⟨hmag, hpos⟩ := SInt.sPosGt_mag hc
    refine ⟨hmag, hpos, ?_⟩
    have hp := h.1
    by_cases heq : i + 1 = bodyLen b
    · rw [natBeq_true.mpr heq] at hp
      simp only [↓reduceIte, natBeq_true] at hp
      rw [ite_eq_left_iff.mpr (fun hn => absurd heq hn)]; exact hp
    · rw [natBeq_false.mpr heq] at hp
      simp only [Bool.false_eq_true, ↓reduceIte, natBeq_true] at hp
      rw [ite_eq_right_iff.mpr (fun h => absurd h heq)]; exact hp
  · have hcf : sPosGt (sCross (bodyGet b i).qx (bodyGet b i).qy
        (bodyGet b ((i + 1) % bodyLen b)).qx (bodyGet b ((i + 1) % bodyLen b)).qy) 0 = false := by
      cases hv : sPosGt (sCross (bodyGet b i).qx (bodyGet b i).qy
        (bodyGet b ((i + 1) % bodyLen b)).qx (bodyGet b ((i + 1) % bodyLen b)).qy) 0
      · rfl
      · exact absurd hv hc
    simp [hcf] at h

lemma bodyPt_step_cross2_eq (b : BodyId) {i : Nat} (hi : i < bodyLen b) :
    let p1 := bodyGet b i
    let p2 := bodyGet b ((i + 1) % bodyLen b)
    cross2 (bodyPt b i) (bodyPt b ((i + 1) % bodyLen b)) =
      ((sCross p1.qx p1.qy p2.qx p2.qy).mag : ℝ) / (S_INT : ℝ) ^ 2 := by
  obtain ⟨hmag, _, _⟩ := step_cross_pos_and_pref b hi
  simp only [cross2, bodyPt, ptComplex]
  have hcr := SInt.toReal_sCross (bodyGet b i).qx (bodyGet b i).qy
    (bodyGet b ((i + 1) % bodyLen b)).qx (bodyGet b ((i + 1) % bodyLen b)).qy
  have hreal : (sCross (bodyGet b i).qx (bodyGet b i).qy
      (bodyGet b ((i + 1) % bodyLen b)).qx (bodyGet b ((i + 1) % bodyLen b)).qy).toReal =
      ((sCross (bodyGet b i).qx (bodyGet b i).qy
      (bodyGet b ((i + 1) % bodyLen b)).qx (bodyGet b ((i + 1) % bodyLen b)).qy).mag : ℝ) := by
    unfold SInt.toReal; rw [hmag]; simp
  rw [← hreal, hcr]; ring

lemma bodyPt_step_cross2_pos (b : BodyId) {i : Nat} (hi : i < bodyLen b) :
    0 < cross2 (bodyPt b i) (bodyPt b ((i + 1) % bodyLen b)) := by
  rw [bodyPt_step_cross2_eq b hi]
  obtain ⟨_, hpos, _⟩ := step_cross_pos_and_pref b hi
  have h1 : (0 : ℝ) < ((sCross (bodyGet b i).qx (bodyGet b i).qy
      (bodyGet b ((i + 1) % bodyLen b)).qx (bodyGet b ((i + 1) % bodyLen b)).qy).mag : ℝ) := by
    exact_mod_cast hpos
  have hS : (0 : ℝ) < (S_INT : ℝ) := by unfold S_INT; norm_num
  positivity

private lemma pref_eq_sum_steps (b : BodyId) :
    ∀ k ≤ bodyLen b,
      (if k = bodyLen b then bodyTotalPref b else (bodyGet b k).pref) =
        ∑ j : Fin k, (sCross (bodyGet b j.1).qx (bodyGet b j.1).qy
          (bodyGet b ((j.1 + 1) % bodyLen b)).qx (bodyGet b ((j.1 + 1) % bodyLen b)).qy).mag := by
  intro k hk
  induction k with
  | zero =>
    have hne : (0 : Nat) ≠ bodyLen b := ne_of_lt (bodyLen_pos b)
    simp only [hne, ↓reduceIte, Finset.univ_eq_empty, Finset.sum_empty]
    cases b
    · exact ok_pref0_d
    · exact ok_pref0_b3
    · exact ok_pref0_b5
    · exact ok_pref0_b7
  | succ k ih =>
    have hk' : k < bodyLen b := by omega
    have hne : k ≠ bodyLen b := ne_of_lt hk'
    have hih := ih (le_of_lt hk')
    simp only [hne, ↓reduceIte] at hih
    obtain ⟨_, _, hstep⟩ := step_cross_pos_and_pref b hk'
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← hih]
    by_cases heq : k + 1 = bodyLen b
    · simp only [heq, ↓reduceIte] at hstep ⊢; exact hstep.symm
    · simp only [heq, ↓reduceIte] at hstep ⊢
      have hlt : k + 1 < bodyLen b := by omega
      conv_lhs => rw [← Nat.mod_eq_of_lt hlt]
      exact hstep.symm

lemma prefDiff_eq_sum_cross2 (b : BodyId) {a m : Nat} (ha : a < bodyLen b) (hm : m < bodyLen b) :
    ((prefDiff b a m : ℝ) / (S_INT : ℝ) ^ 2) =
      ∑ j : Fin m, cross2 (bodyPt b ((a + j.1) % bodyLen b)) (bodyPt b ((a + j.1 + 1) % bodyLen b)) := by
  set n := bodyLen b
  let f : Nat → Nat := fun i =>
    (sCross (bodyGet b i).qx (bodyGet b i).qy
      (bodyGet b ((i + 1) % n)).qx (bodyGet b ((i + 1) % n)).qy).mag
  have hf_pref : ∀ k ≤ n, (if k = n then bodyTotalPref b else (bodyGet b k).pref) =
      ∑ j : Fin k, f j.1 := pref_eq_sum_steps b
  have hnat_sum : prefDiff b a m = ∑ j : Fin m, f ((a + j.1) % n) := by
    unfold prefDiff
    simp only [natAdd_eq, natSub_eq]
    by_cases hwrap : n ≤ a + m
    · rw [natBle_true.mpr hwrap]
      simp only [↓reduceIte]
      have htot : bodyTotalPref b = ∑ j : Fin n, f j.1 := by simpa using hf_pref n (le_refl n)
      have ha_eq : (bodyGet b a).pref = ∑ j : Fin a, f j.1 := by
        simpa [ne_of_lt ha] using hf_pref a (le_of_lt ha)
      have hrem_lt : a + m - n < n := by omega
      have hrem_eq : (bodyGet b (a + m - n)).pref = ∑ j : Fin (a + m - n), f j.1 := by
        simpa [ne_of_lt hrem_lt] using hf_pref (a + m - n) (le_of_lt hrem_lt)
      have hsplit1 : ∑ j : Fin n, f j.1 = (∑ j : Fin a, f j.1) + ∑ j : Fin (n - a), f (a + j.1) := by
        have := Fin.sum_univ_add (a := a) (b := n - a) (fun x : Fin (a + (n - a)) => f x.1)
        have hcast : ∑ j : Fin n, f j.1 = ∑ x : Fin (a + (n - a)), f x.1 := by
          refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun x _ => ⟨⟨x.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
        rw [hcast, this]; rfl
      have hsplit2 : ∑ j : Fin m, f ((a + j.1) % n) =
          (∑ j : Fin (n - a), f (a + j.1)) + ∑ j : Fin (a + m - n), f j.1 := by
        have hcast : ∑ j : Fin m, f ((a + j.1) % n) =
            ∑ x : Fin ((n - a) + (a + m - n)), f ((a + x.1) % n) := by
          refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun x _ => ⟨⟨x.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
        rw [hcast, Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Fin.val_castAdd, Nat.mod_eq_of_lt (show a + j.1 < n by omega)]
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Fin.val_natAdd]
          have heq : a + (n - a + j.1) = n + j.1 := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (show j.1 < n by omega)]
      rw [htot, ha_eq, hrem_eq, hsplit1, hsplit2]
      omega
    · rw [natBle_false.mpr (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have ham_lt : a + m < n := by omega
      have ha_eq : (bodyGet b a).pref = ∑ j : Fin a, f j.1 := by
        simpa [ne_of_lt ha] using hf_pref a (le_of_lt ha)
      have ham_eq : (bodyGet b (a + m)).pref = ∑ j : Fin (a + m), f j.1 := by
        simpa [ne_of_lt ham_lt] using hf_pref (a + m) (le_of_lt ham_lt)
      rw [ha_eq, ham_eq, Fin.sum_univ_add]
      simp only [Fin.val_castAdd, Fin.val_natAdd, Nat.add_sub_cancel_left]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.mod_eq_of_lt (show a + j.1 < n by omega)]
  rw [hnat_sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmod : (a + j.1 + 1) % n = ((a + j.1) % n + 1) % n := (Nat.mod_add_mod (a + j.1) n 1).symm
  rw [hmod]
  exact (bodyPt_step_cross2_eq b (Nat.mod_lt (a + j.1) (bodyLen_pos b))).symm

/-- Exact telescoping cross-product sum for a run of `m` steps on body `b` under translation `t` and rotation `θ`. -/
lemma bodyPt_run_cross2_sum (b : BodyId) (t : ℂ) (θ : ℝ) {a m : Nat}
    (ha : a < bodyLen b) (hm : m < bodyLen b) :
    ∑ j : Fin m, cross2 (t + unitVec θ * bodyPt b ((a + j.1) % bodyLen b))
        (t + unitVec θ * bodyPt b ((a + j.1 + 1) % bodyLen b)) =
      (prefDiff b a m : ℝ) / (S_INT : ℝ) ^ 2 +
        cross2 t (unitVec θ * (bodyPt b ((a + m) % bodyLen b) - bodyPt b a)) := by
  have hterm : ∀ j : Fin m,
      cross2 (t + unitVec θ * bodyPt b ((a + j.1) % bodyLen b))
        (t + unitVec θ * bodyPt b ((a + j.1 + 1) % bodyLen b)) =
      cross2 (bodyPt b ((a + j.1) % bodyLen b)) (bodyPt b ((a + j.1 + 1) % bodyLen b)) +
      (cross2 t (unitVec θ * bodyPt b ((a + j.1 + 1) % bodyLen b)) -
       cross2 t (unitVec θ * bodyPt b ((a + j.1) % bodyLen b))) := by
    intro j
    rw [cross2_add_left, cross2_add_right, cross2_add_right, cross2_self, zero_add,
        cross2_mul_unitVec, cross2_antisymm (unitVec θ * bodyPt b ((a + j.1) % bodyLen b)) t]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [prefDiff_eq_sum_cross2 b ha hm]
  congr 1
  have htel : ∀ k : Nat,
      ∑ j : Fin k, (cross2 t (unitVec θ * bodyPt b ((a + j.1 + 1) % bodyLen b)) -
        cross2 t (unitVec θ * bodyPt b ((a + j.1) % bodyLen b))) =
      cross2 t (unitVec θ * bodyPt b ((a + k) % bodyLen b)) -
        cross2 t (unitVec θ * bodyPt b (a % bodyLen b)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have : a + (k + 1) = a + k + 1 := by omega
      rw [this]; ring
  rw [htel m, Nat.mod_eq_of_lt ha, mul_sub, cross2_sub_right]

/-- Global step positivity for Reuleaux tables `B_3, B_5, B_7`: for ANY `‖t‖ ≤ 1/4` and ANY `θ : ℝ`,
every consecutive edge on `t + e^{iθ} B_n` has strictly positive cross product around `0`. -/
lemma reuleaux_step_pos_all_t {b : BodyId} (hb : b ≠ .d) {t : ℂ} (ht : ‖t‖ ≤ 3 / 8) (θ : ℝ)
    {i : Nat} (hi : i < bodyLen b) :
    0 < cross2 (t + unitVec θ * bodyPt b i) (t + unitVec θ * bodyPt b ((i + 1) % bodyLen b)) := by
  have hchk := step_ok_all b hi
  have hreul : isReul b = true := by cases b <;> simp_all [isReul]
  rw [hreul] at hchk
  simp only [checkStep, natAdd_eq, natMod_eq, natMul_eq] at hchk
  have hc : sPosGt (sCross (bodyGet b i).qx (bodyGet b i).qy
      (bodyGet b ((i + 1) % bodyLen b)).qx (bodyGet b ((i + 1) % bodyLen b)).qy) 0 = true := by
    cases hv : sPosGt (sCross (bodyGet b i).qx (bodyGet b i).qy
      (bodyGet b ((i + 1) % bodyLen b)).qx (bodyGet b ((i + 1) % bodyLen b)).qy) 0
    · simp [hv] at hchk
    · rfl
  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
             Bool.not_eq_true', natBle_false] at hchk
  have hsupp := hchk.2
  set p1 := bodyGet b i
  set p2 := bodyGet b ((i + 1) % bodyLen b)
  set c := sCross p1.qx p1.qy p2.qx p2.qy
  have hcr_base : cross2 (bodyPt b i) (bodyPt b ((i + 1) % bodyLen b)) =
      (c.mag : ℝ) / (S_INT : ℝ) ^ 2 := bodyPt_step_cross2_eq b hi
  have hexp : cross2 (t + unitVec θ * bodyPt b i) (t + unitVec θ * bodyPt b ((i + 1) % bodyLen b)) =
      cross2 (bodyPt b i) (bodyPt b ((i + 1) % bodyLen b)) +
      cross2 t (unitVec θ * (bodyPt b ((i + 1) % bodyLen b) - bodyPt b i)) := by
    rw [cross2_add_left, cross2_add_right, cross2_add_right, cross2_self, zero_add,
        cross2_mul_unitVec, mul_sub, cross2_sub_right,
        cross2_antisymm (unitVec θ * bodyPt b i) t]
    ring
  rw [hexp, hcr_base]
  have hcs : |cross2 t (unitVec θ * (bodyPt b ((i + 1) % bodyLen b) - bodyPt b i))| ≤
      ‖t‖ * ‖bodyPt b ((i + 1) % bodyLen b) - bodyPt b i‖ := by
    set w := unitVec θ * (bodyPt b ((i + 1) % bodyLen b) - bodyPt b i)
    have hnw : ‖w‖ = ‖bodyPt b ((i + 1) % bodyLen b) - bodyPt b i‖ := by
      simp [w, norm_unitVec]
    rw [← hnw]
    have hsq : cross2 t w ^ 2 ≤ (‖t‖ * ‖w‖) ^ 2 := by
      rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      unfold cross2
      nlinarith [sq_nonneg (t.re * w.re + t.im * w.im)]
    have hnn : 0 ≤ ‖t‖ * ‖w‖ := by positivity
    rw [abs_le]; constructor <;> nlinarith only [hsq, hnn]
  have hdiff_sq : ‖bodyPt b ((i + 1) % bodyLen b) - bodyPt b i‖ ^ 2 =
      (((sSub p2.qx p1.qx).mag : ℝ) ^ 2 + ((sSub p2.qy p1.qy).mag : ℝ) ^ 2) / (S_INT : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [bodyPt, ptComplex, Complex.sub_re, Complex.sub_im]
    have hdx : p2.qx.toReal - p1.qx.toReal = (sSub p2.qx p1.qx).toReal := (SInt.toReal_sSub _ _).symm
    have hdy : p2.qy.toReal - p1.qy.toReal = (sSub p2.qy p1.qy).toReal := (SInt.toReal_sSub _ _).symm
    have hdx2 : (sSub p2.qx p1.qx).toReal ^ 2 = ((sSub p2.qx p1.qx).mag : ℝ) ^ 2 := by
      rw [← sq_abs, SInt.abs_toReal]
    have hdy2 : (sSub p2.qy p1.qy).toReal ^ 2 = ((sSub p2.qy p1.qy).mag : ℝ) ^ 2 := by
      rw [← sq_abs, SInt.abs_toReal]
    have halg : (p2.qx.toReal / (S_INT : ℝ) - p1.qx.toReal / (S_INT : ℝ)) *
        (p2.qx.toReal / (S_INT : ℝ) - p1.qx.toReal / (S_INT : ℝ)) +
        (p2.qy.toReal / (S_INT : ℝ) - p1.qy.toReal / (S_INT : ℝ)) *
        (p2.qy.toReal / (S_INT : ℝ) - p1.qy.toReal / (S_INT : ℝ)) =
        ((p2.qx.toReal - p1.qx.toReal) ^ 2 + (p2.qy.toReal - p1.qy.toReal) ^ 2) / (S_INT : ℝ) ^ 2 := by ring
    rw [halg, hdx, hdy, hdx2, hdy2]
  have hsupp_real : 9 * ((S_INT : ℝ) ^ 2 *
      (((sSub p2.qx p1.qx).mag : ℝ) ^ 2 + ((sSub p2.qy p1.qy).mag : ℝ) ^ 2)) <
      64 * (c.mag : ℝ) ^ 2 := by
    have h1 : ((9 * (S2_INT * ((sSub p2.qx p1.qx).mag * (sSub p2.qx p1.qx).mag +
        (sSub p2.qy p1.qy).mag * (sSub p2.qy p1.qy).mag)) : Nat) : ℝ) <
        ((64 * (c.mag * c.mag) : Nat) : ℝ) := by exact_mod_cast hsupp
    have hS2 : (S2_INT : ℝ) = (S_INT : ℝ) ^ 2 := by unfold S2_INT S_INT; norm_num
    push_cast at h1; rw [hS2] at h1; linarith
  have hS_pos : (0 : ℝ) < (S_INT : ℝ) := by unfold S_INT; norm_num
  have hbound_sq : (‖t‖ * ‖bodyPt b ((i + 1) % bodyLen b) - bodyPt b i‖) ^ 2 <
      ((c.mag : ℝ) / (S_INT : ℝ) ^ 2) ^ 2 := by
    have h1 : (‖t‖ * ‖bodyPt b ((i + 1) % bodyLen b) - bodyPt b i‖) ^ 2 ≤
        (9 / 64 : ℝ) * ‖bodyPt b ((i + 1) % bodyLen b) - bodyPt b i‖ ^ 2 := by
      rw [mul_pow]
      have : ‖t‖ ^ 2 ≤ 9 / 64 := by nlinarith [norm_nonneg t]
      nlinarith [sq_nonneg ‖bodyPt b ((i + 1) % bodyLen b) - bodyPt b i‖]
    rw [hdiff_sq] at h1
    have h2 : (9 / 64 : ℝ) * ((((sSub p2.qx p1.qx).mag : ℝ) ^ 2 + ((sSub p2.qy p1.qy).mag : ℝ) ^ 2) /
        (S_INT : ℝ) ^ 2) < ((c.mag : ℝ) / (S_INT : ℝ) ^ 2) ^ 2 := by
      rw [div_pow, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hS_pos]
    linarith
  have hlt : ‖t‖ * ‖bodyPt b ((i + 1) % bodyLen b) - bodyPt b i‖ < (c.mag : ℝ) / (S_INT : ℝ) ^ 2 := by
    have hnn1 : 0 ≤ ‖t‖ * ‖bodyPt b ((i + 1) % bodyLen b) - bodyPt b i‖ := by positivity
    have hnn2 : 0 ≤ (c.mag : ℝ) / (S_INT : ℝ) ^ 2 := by positivity
    nlinarith
  linarith [(abs_le.mp hcs).1]

private lemma crossAt_cast (b : BodyId) (i : Nat) :
    ((crossAt b i : Nat) : ℝ) =
      if ¬hpProp (bodyPt b i) ∧ hpProp (bodyPt b ((i + 1) % bodyLen b)) then (1 : ℝ) else 0 := by
  have hS : (0 : ℝ) < (S_INT : ℝ) := by unfold S_INT; norm_num
  have h1 := hpInt_iff_hpProp (x := (bodyGet b i).qx) (y := (bodyGet b i).qy) hS
  have h2 := hpInt_iff_hpProp (x := (bodyGet b ((i + 1) % bodyLen b)).qx)
    (y := (bodyGet b ((i + 1) % bodyLen b)).qy) hS
  unfold crossAt
  simp only [natAdd_eq, natMod_eq]
  by_cases hp1 : hpProp (bodyPt b i) <;> by_cases hp2 : hpProp (bodyPt b ((i + 1) % bodyLen b))
  · have hb1 : hpInt (bodyGet b i).qx (bodyGet b i).qy = true := h1.mpr hp1
    have hb2 : hpInt (bodyGet b ((i + 1) % bodyLen b)).qx (bodyGet b ((i + 1) % bodyLen b)).qy = true := h2.mpr hp2
    simp [hb1, hb2, hp1, hp2]
  · have hb1 : hpInt (bodyGet b i).qx (bodyGet b i).qy = true := h1.mpr hp1
    have hb2 : hpInt (bodyGet b ((i + 1) % bodyLen b)).qx (bodyGet b ((i + 1) % bodyLen b)).qy = false := by
      cases hv : hpInt (bodyGet b ((i + 1) % bodyLen b)).qx (bodyGet b ((i + 1) % bodyLen b)).qy
      · rfl
      · exact absurd (h2.mp hv) hp2
    simp [hb1, hb2, hp1, hp2]
  · have hb1 : hpInt (bodyGet b i).qx (bodyGet b i).qy = false := by
      cases hv : hpInt (bodyGet b i).qx (bodyGet b i).qy
      · rfl
      · exact absurd (h1.mp hv) hp1
    have hb2 : hpInt (bodyGet b ((i + 1) % bodyLen b)).qx (bodyGet b ((i + 1) % bodyLen b)).qy = true := h2.mpr hp2
    simp [hb1, hb2, hp1, hp2]
  · have hb1 : hpInt (bodyGet b i).qx (bodyGet b i).qy = false := by
      cases hv : hpInt (bodyGet b i).qx (bodyGet b i).qy
      · rfl
      · exact absurd (h1.mp hv) hp1
    have hb2 : hpInt (bodyGet b ((i + 1) % bodyLen b)).qx (bodyGet b ((i + 1) % bodyLen b)).qy = false := by
      cases hv : hpInt (bodyGet b ((i + 1) % bodyLen b)).qx (bodyGet b ((i + 1) % bodyLen b)).qy
      · rfl
      · exact absurd (h2.mp hv) hp2
    simp [hb1, hb2, hp1, hp2]

lemma bodyPt_base_total_stepAngle (b : BodyId) :
    ∑ i : Fin (bodyLen b), stepAngle (bodyPt b i.1) (bodyPt b (finNext (bodyLen_pos b) i).1) =
      2 * Real.pi := by
  have hpos : ∀ i : Fin (bodyLen b), 0 < cross2 (bodyPt b i.1) (bodyPt b (finNext (bodyLen_pos b) i).1) :=
    fun i => bodyPt_step_cross2_pos b i.2
  rw [sum_stepAngle_cyclic_eq_two_pi_mul_crossings (bodyLen_pos b) (fun i => bodyPt b i.1) hpos]
  have h1 : sumBin (crossAt b) (bodyLen b) 0 9 = 1 := by
    cases b
    · exact ok_cr_d
    · exact ok_cr_b3
    · exact ok_cr_b5
    · exact ok_cr_b7
  have hsum_nat : ∑ i : Fin (bodyLen b), crossAt b i.1 = 1 := by
    rw [sumBin_eq] at h1
    have hle : bodyLen b ≤ 2 ^ 9 := bodyLen_le_512 b
    have hbij : (∑ j : Fin (2 ^ 9), if 0 + j.1 < bodyLen b then crossAt b (0 + j.1) else 0) =
        ∑ i : Fin (bodyLen b), crossAt b i.1 := by
      have hsplit : ∑ j : Fin (2 ^ 9), (if j.1 < bodyLen b then crossAt b j.1 else 0) =
          ∑ x : Fin (bodyLen b + (2 ^ 9 - bodyLen b)), (if x.1 < bodyLen b then crossAt b x.1 else 0) := by
        refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun x _ => ⟨⟨x.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
      simp only [zero_add]
      rw [hsplit, Fin.sum_univ_add]
      have hzero : ∑ x : Fin (2 ^ 9 - bodyLen b),
          (if (Fin.natAdd (bodyLen b) x).1 < bodyLen b then crossAt b (Fin.natAdd (bodyLen b) x).1 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _
        have : ¬(bodyLen b + x.1 < bodyLen b) := by omega
        simp [this]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.2]
    omega
  have hsum_real : (∑ i : Fin (bodyLen b),
      if ¬hpProp (bodyPt b i.1) ∧ hpProp (bodyPt b (finNext (bodyLen_pos b) i).1) then (1 : ℝ) else 0) = 1 := by
    have hcast : ((∑ i : Fin (bodyLen b), crossAt b i.1 : Nat) : ℝ) = 1 := by
      rw [hsum_nat]; norm_num
    rw [Nat.cast_sum] at hcast
    conv_rhs => rw [← hcast]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (crossAt_cast b i.1).symm
  rw [hsum_real, mul_one]

/-- Total winding angle of `t + e^{iθ} B_n` around `0` is `2π` for ALL `‖t‖ ≤ 1/4` and ALL `θ : ℝ`. -/
lemma reuleaux_total_stepAngle {b : BodyId} (hb : b ≠ .d) {t : ℂ} (ht : ‖t‖ ≤ 3 / 8) (θ : ℝ) :
    ∑ i : Fin (bodyLen b),
      stepAngle (t + unitVec θ * bodyPt b i.1)
        (t + unitVec θ * bodyPt b (finNext (bodyLen_pos b) i).1) = 2 * Real.pi := by
  let γ : Fin (bodyLen b) → ℝ → ℂ :=
    fun i s => (s : ℂ) * t + unitVec (s * θ) * bodyPt b i.1
  have hcont : ∀ i : Fin (bodyLen b), ContinuousOn (γ i) (Icc 0 1) := by
    intro i
    apply Continuous.continuousOn
    refine (Complex.continuous_ofReal.mul continuous_const).add ?_
    refine Continuous.mul ?_ continuous_const
    unfold unitVec
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i : Fin (bodyLen b),
      0 < cross2 (γ i s) (γ (finNext (bodyLen_pos b) i) s) := by
    intro s ⟨hs0, hs1⟩ i
    have hnorm : ‖(s : ℂ) * t‖ ≤ 3 / 8 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
      nlinarith [norm_nonneg t]
    exact reuleaux_step_pos_all_t hb hnorm (s * θ) i.2
  have hinv := sum_stepAngle_continuous_inv (bodyLen_pos b) γ hcont hpos
  have h1 : ∀ i : Fin (bodyLen b), γ i 1 = t + unitVec θ * bodyPt b i.1 := by
    intro i; simp [γ]
  have h0 : ∀ i : Fin (bodyLen b), γ i 0 = bodyPt b i.1 := by
    intro i; simp [γ, unitVec_zero]
  simp_rw [h1, h0] at hinv
  rw [hinv, bodyPt_base_total_stepAngle b]

/-- Strict sub-arc run telescoping for `B_3, B_5, B_7`: whenever `0 < m < bodyLen b` and
`cross2 X_start X_end > 0`, the sum of step angles along the run equals `stepAngle X_start X_end`. -/
lemma reuleaux_run_stepAngle {b : BodyId} (hb : b ≠ .d) {t : ℂ} (ht : ‖t‖ ≤ 3 / 8) (θ : ℝ)
    {a m : Nat} (ha : a < bodyLen b) (hm0 : 0 < m) (hm : m < bodyLen b)
    (hend : 0 < cross2 (t + unitVec θ * bodyPt b a) (t + unitVec θ * bodyPt b ((a + m) % bodyLen b))) :
    ∑ j : Fin m, stepAngle (t + unitVec θ * bodyPt b ((a + j.1) % bodyLen b))
        (t + unitVec θ * bodyPt b ((a + j.1 + 1) % bodyLen b)) =
      stepAngle (t + unitVec θ * bodyPt b a) (t + unitVec θ * bodyPt b ((a + m) % bodyLen b)) := by
  set n := bodyLen b
  let v : Fin (m + 1) → ℂ := fun j => t + unitVec θ * bodyPt b ((a + j.1) % n)
  have hstep : ∀ j : Fin m, 0 < cross2 (v j.castSucc) (v j.succ) := by
    intro j
    have hmod : (a + (j.1 + 1)) % n = ((a + j.1) % n + 1) % n := by
      rw [← add_assoc]; exact (Nat.mod_add_mod (a + j.1) n 1).symm
    simp only [v, Fin.val_castSucc, Fin.val_succ, hmod]
    exact reuleaux_step_pos_all_t hb ht θ (Nat.mod_lt _ (bodyLen_pos b))
  have hlt : ∑ j : Fin m, stepAngle (v j.castSucc) (v j.succ) < 2 * Real.pi := by
    rw [← reuleaux_total_stepAngle hb ht θ]
    let emb : Fin m ↪ Fin n :=
      ⟨fun j => ⟨(a + j.1) % n, Nat.mod_lt _ (bodyLen_pos b)⟩, by
        intro j1 j2 heq
        simp only [Fin.mk.injEq] at heq
        have h2 : j1.1 < n := lt_trans j1.2 hm
        have h3 : j2.1 < n := lt_trans j2.2 hm
        have hdiff : ((j1.1 : ℤ) - (j2.1 : ℤ)) % (n : ℤ) = 0 := by
          have hmod' : ((a : ℤ) + (j1.1 : ℤ)) % (n : ℤ) = ((a : ℤ) + (j2.1 : ℤ)) % (n : ℤ) := by
            have : ((a + j1.1 : Nat) : ℤ) % (n : ℤ) = ((a + j2.1 : Nat) : ℤ) % (n : ℤ) := by
              exact_mod_cast heq
            simpa [Nat.cast_add] using this
          have hsub : (((a : ℤ) + (j1.1 : ℤ)) - ((a : ℤ) + (j2.1 : ℤ))) % (n : ℤ) = 0 := by
            rw [Int.sub_emod, hmod', sub_self, Int.zero_emod]
          have : ((a : ℤ) + (j1.1 : ℤ)) - ((a : ℤ) + (j2.1 : ℤ)) = (j1.1 : ℤ) - (j2.1 : ℤ) := by ring
          rwa [this] at hsub
        obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hdiff
        have hq0 : q = 0 := by nlinarith
        subst hq0; exact Fin.ext (by omega)⟩
    have hsum_eq : ∑ j : Fin m, stepAngle (v j.castSucc) (v j.succ) =
        ∑ i ∈ Finset.univ.map emb,
          stepAngle (t + unitVec θ * bodyPt b i.1)
            (t + unitVec θ * bodyPt b (finNext (bodyLen_pos b) i).1) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmod : (a + (j.1 + 1)) % n = ((a + j.1) % n + 1) % n := by
        rw [← add_assoc]; exact (Nat.mod_add_mod (a + j.1) n 1).symm
      change stepAngle (t + unitVec θ * bodyPt b ((a + j.1) % n))
        (t + unitVec θ * bodyPt b ((a + (j.1 + 1)) % n)) =
        stepAngle (t + unitVec θ * bodyPt b ((a + j.1) % n))
        (t + unitVec θ * bodyPt b (((a + j.1) % n + 1) % n))
      rw [hmod]
    rw [hsum_eq]
    have hcard_lt : (Finset.univ.map emb).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_map, Finset.card_fin, Finset.card_fin]; exact hm
    have hss : Finset.univ.map emb ⊂ (Finset.univ : Finset (Fin n)) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => by rw [heq] at hcard_lt; exact lt_irrefl _ hcard_lt⟩
    obtain ⟨x, _, hx_not⟩ := Finset.exists_of_ssubset hss
    have hsplit := Finset.sum_sdiff (Finset.subset_univ (Finset.univ.map emb))
      (f := fun i : Fin n => stepAngle (t + unitVec θ * bodyPt b i.1)
        (t + unitVec θ * bodyPt b (finNext (bodyLen_pos b) i).1))
    have hrest_pos : 0 < ∑ i ∈ Finset.univ \ Finset.univ.map emb,
        stepAngle (t + unitVec θ * bodyPt b i.1)
          (t + unitVec θ * bodyPt b (finNext (bodyLen_pos b) i).1) := by
      apply Finset.sum_pos
      · intro i _; exact (stepAngle_mem_Ioo (reuleaux_step_pos_all_t hb ht θ i.2)).1
      · exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx_not⟩⟩
    linarith
  have hend' : 0 < cross2 (v 0) (v (Fin.last m)) := by
    simpa [v, Nat.mod_eq_of_lt ha] using hend
  have hres := sum_stepAngle_eq_stepAngle_endpoints hm0 v hstep hlt hend'
  simpa [v, Nat.mod_eq_of_lt ha, add_assoc] using hres

lemma disk_hpProp_iff {i : Nat} (hi : i < lenD) : hpProp (bodyPt .d i) ↔ i < 256 := by
  have h := checkBin_sound ok_disk_hp i (Nat.zero_le _) (by have : lenD = 512 := rfl; omega) hi
  simp only [checkDiskHp] at h
  have hS : (0 : ℝ) < (S_INT : ℝ) := by unfold S_INT; norm_num
  have hiff := hpInt_iff_hpProp (x := (t8Get treeD i).qx) (y := (t8Get treeD i).qy) hS
  change hpProp (ptComplex (t8Get treeD i)) ↔ i < 256
  unfold ptComplex
  rw [← hiff]
  by_cases hge : 256 ≤ i
  · rw [natBle_true.mpr hge] at h
    simp only [↓reduceIte, Bool.not_eq_true'] at h
    simp [h]; omega
  · rw [natBle_false.mpr (by omega)] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    simp [h]; omega

/-- Exact O(1) crossing count for any arc of `treeD`: the ONLY `¬hpProp → hpProp` crossing is
`511 → 0`, which occurs along `a, a+1, ..., a+m` iff `512 ≤ a + m`. -/
lemma disk_run_stepAngle {a m : Nat} (ha : a < lenD) (hm : m < lenD) :
    ∑ j : Fin m, stepAngle (bodyPt .d ((a + j.1) % lenD)) (bodyPt .d ((a + j.1 + 1) % lenD)) =
      angle02pi (bodyPt .d ((a + m) % lenD)) - angle02pi (bodyPt .d a) +
        if lenD ≤ a + m then 2 * Real.pi else 0 := by
  have hterm : ∀ j : Fin m,
      stepAngle (bodyPt .d ((a + j.1) % lenD)) (bodyPt .d ((a + j.1 + 1) % lenD)) =
      (angle02pi (bodyPt .d ((a + j.1 + 1) % lenD)) - angle02pi (bodyPt .d ((a + j.1) % lenD))) +
      (if ¬hpProp (bodyPt .d ((a + j.1) % lenD)) ∧ hpProp (bodyPt .d ((a + j.1 + 1) % lenD))
        then 2 * Real.pi else 0) := by
    intro j
    have hmod : (a + j.1 + 1) % lenD = ((a + j.1) % lenD + 1) % lenD :=
      (Nat.mod_add_mod (a + j.1) lenD 1).symm
    have hcr : 0 < cross2 (bodyPt .d ((a + j.1) % lenD)) (bodyPt .d ((a + j.1 + 1) % lenD)) := by
      rw [hmod]; exact bodyPt_step_cross2_pos .d (Nat.mod_lt _ (bodyLen_pos .d))
    exact stepAngle_eq_angle02pi_sub hcr
  simp_rw [hterm, Finset.sum_add_distrib]
  have htel : ∑ j : Fin m, (angle02pi (bodyPt .d ((a + j.1 + 1) % lenD)) -
        angle02pi (bodyPt .d ((a + j.1) % lenD))) =
      angle02pi (bodyPt .d ((a + m) % lenD)) - angle02pi (bodyPt .d a) := by
    have hrec : ∀ k : Nat, ∑ j : Fin k, (angle02pi (bodyPt .d ((a + j.1 + 1) % lenD)) -
          angle02pi (bodyPt .d ((a + j.1) % lenD))) =
        angle02pi (bodyPt .d ((a + k) % lenD)) - angle02pi (bodyPt .d (a % lenD)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        have : a + (k + 1) = a + k + 1 := by omega
        rw [this]; ring
    rw [hrec m, Nat.mod_eq_of_lt ha]
  rw [htel]
  congr 1
  have hcond : ∀ j : Fin m,
      (¬hpProp (bodyPt .d ((a + j.1) % lenD)) ∧ hpProp (bodyPt .d ((a + j.1 + 1) % lenD))) ↔
        a + j.1 = 511 := by
    intro j
    rw [disk_hpProp_iff (Nat.mod_lt _ (by decide)), disk_hpProp_iff (Nat.mod_lt _ (by decide))]
    have hlen : lenD = 512 := rfl
    rw [hlen] at ha hm ⊢
    omega
  simp_rw [hcond]
  by_cases hwrap : lenD ≤ a + m
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hwrap hn)]
    have hj_lt : 511 - a < m := by
      have : lenD = 512 := rfl; omega
    let j0 : Fin m := ⟨511 - a, hj_lt⟩
    rw [Finset.sum_eq_single j0]
    · have : a + j0.1 = 511 := by
        have : lenD = 512 := rfl; simp only [j0]; omega
      simp [this]
    · intro j _ hne
      have : a + j.1 ≠ 511 := by
        intro heq; apply hne; apply Fin.ext; simp only [j0]; omega
      simp [this]
    · intro hnot; exact absurd (Finset.mem_univ j0) hnot
  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hwrap)]
    apply Finset.sum_eq_zero
    intro j _
    have : a + j.1 ≠ 511 := by
      have : lenD = 512 := rfl; omega
    simp [this]

end C13b
