/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license as described in the file LICENSE.
-/
module

public import C13b.CertTaylor

/-!
# Soundness of `evalEdge8`, `evalWitLoop`, `evalComboLoop`, `checkTaylorLeaf`, and `checkTree`

Completes the full soundness proof for the zero-float biased-`Nat` 8D certificate checker:
1. `TayCaps`: uniform non-underflow invariant for all 30 biased-`Nat` accumulator fields
   (`|field - ACC_BIAS| ≤ cap * 10^17`, with `cap ≤ 200000` ensuring `field ∈ [0.98·10^24, 1.02·10^24]`).
2. `accumWeighted_sound`: weighted linear combination of `TayBound` witnesses.
3. General bilinear `cross2` derivative & error lemmas (`cross2_bilinear_derivs`, `cross2_approx_err`,
   `hpInt_eq_hpProp_of_margin`, `mkPointApprox`).
4. `addSameBodyChord_sound` and `crossBridge_sound`: exact `TayBound` + `TayCaps` updates for
   same-body chords/runs and cross-body bridges.
5. `evalEdge8_sound`, `evalWitLoop_sound`, `evalComboLoop_sound`, `checkTaylorLeaf_sound`, and
   `checkTree_sound` (the top-level theorem invoked by `C13b/Cert/Chunk00..31.lean`).
-/

@[expose] public section

open Set Metric Complex Real MeasureTheory
open scoped Classical

namespace C13b

-- ============================================================================
-- Section 1: `TayCaps` Non-Underflow Invariant & Biased-Nat Shifted-Real Lemmas
-- ============================================================================

def CAP_UNIT : Nat := 100000000000000000

def BiasedCap (cap x : Nat) : Prop :=
  |(x : ℤ) - (ACC_BIAS : ℤ)| ≤ (cap : ℤ) * (CAP_UNIT : ℤ)

structure TayCaps (cap : Nat) (acc : TayAcc) : Prop where
  valLb : BiasedCap cap acc.valLb
  g0 : BiasedCap cap acc.gb3.g0
  g1 : BiasedCap cap acc.gb3.g1
  g2 : BiasedCap cap acc.gb5.g2
  g3 : BiasedCap cap acc.gb5.g3
  g4 : BiasedCap cap acc.gb5.g4
  g5 : BiasedCap cap acc.gb7.g5
  g6 : BiasedCap cap acc.gb7.g6
  g7 : BiasedCap cap acc.gb7.g7
  h44 : BiasedCap cap acc.hl1.h44
  h24 : BiasedCap cap acc.hl1.h24
  h34 : BiasedCap cap acc.hl1.h34
  h03 : BiasedCap cap acc.hl1.h03
  h12 : BiasedCap cap acc.hl1.h12
  h04 : BiasedCap cap acc.hl1.h04
  h14 : BiasedCap cap acc.hl1.h14
  h77 : BiasedCap cap acc.hl2.h77
  h57 : BiasedCap cap acc.hl2.h57
  h67 : BiasedCap cap acc.hl2.h67
  h06 : BiasedCap cap acc.hl2.h06
  h15 : BiasedCap cap acc.hl2.h15
  h07 : BiasedCap cap acc.hl2.h07
  h17 : BiasedCap cap acc.hl2.h17
  h26 : BiasedCap cap acc.hl2.h26
  h35 : BiasedCap cap acc.hl2.h35
  h27 : BiasedCap cap acc.hl2.h27
  h37 : BiasedCap cap acc.hl2.h37
  h45 : BiasedCap cap acc.hl2.h45
  h46 : BiasedCap cap acc.hl2.h46
  h47 : BiasedCap cap acc.hl2.h47

private lemma BiasedCap.empty : BiasedCap 0 ACC_BIAS := by
  simp [BiasedCap]

private lemma BiasedCap.mono {c1 c2 x : Nat} (h : c1 ≤ c2) (hx : BiasedCap c1 x) :
    BiasedCap c2 x := by
  unfold BiasedCap at *
  have h1 : (c1 : ℤ) * (CAP_UNIT : ℤ) ≤ (c2 : ℤ) * (CAP_UNIT : ℤ) :=
    mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) (Int.natCast_nonneg _)
  omega

private lemma BiasedCap.le_h77_ub {cap x : Nat} (hx : BiasedCap cap x) (hcap : cap ≤ 200000) :
    x ≤ ACC_BIAS + ACC_BIAS / 4 := by
  have hB : ACC_BIAS = 1000000000000000000000000 := rfl
  have hU : CAP_UNIT = 100000000000000000 := rfl
  unfold BiasedCap at hx
  rw [hB, hU] at hx
  rw [hB]
  have := (abs_le.mp hx).2
  omega

private lemma BiasedCap.ge_half {cap x : Nat} (hx : BiasedCap cap x) (hcap : cap ≤ 200000) :
    ACC_BIAS / 2 ≤ x := by
  have hB : ACC_BIAS = 1000000000000000000000000 := rfl
  have hU : CAP_UNIT = 100000000000000000 := rfl
  unfold BiasedCap at hx
  rw [hB, hU] at hx
  rw [hB]
  have := (abs_le.mp hx).1
  omega

private lemma BiasedCap.addS {cap x : Nat} {s : SInt}
    (hx : BiasedCap cap x) (hcap : cap ≤ 200000) (hs : s.mag ≤ CAP_UNIT) :
    ((bAddS x s : ℤ) - (ACC_BIAS : ℤ)) = ((x : ℤ) - (ACC_BIAS : ℤ)) + s.toInt ∧
    BiasedCap (cap + 1) (bAddS x s) := by
  have hB : ACC_BIAS = 1000000000000000000000000 := rfl
  have hU : CAP_UNIT = 100000000000000000 := rfl
  have hge := hx.ge_half hcap
  have hno : s.mag ≤ x := by rw [hB] at hge; rw [hU] at hs; omega
  have hto := bAddS_toInt hno
  refine ⟨by omega, ?_⟩
  unfold BiasedCap at hx ⊢
  have hsabs : |s.toInt| ≤ (CAP_UNIT : ℤ) := by
    have : |s.toInt| = (s.mag : ℤ) := by
      cases s with | mk neg mag => cases neg <;> simp [SInt.toInt]
    omega
  have htri : |(bAddS x s : ℤ) - (ACC_BIAS : ℤ)| ≤ |(x : ℤ) - (ACC_BIAS : ℤ)| + |s.toInt| := by
    rw [show (bAddS x s : ℤ) - (ACC_BIAS : ℤ) = ((x : ℤ) - (ACC_BIAS : ℤ)) + s.toInt by omega]
    exact abs_add_le _ _
  push_cast
  linarith

private lemma BiasedCap.subS {cap x : Nat} {s : SInt}
    (hx : BiasedCap cap x) (hcap : cap ≤ 200000) (hs : s.mag ≤ CAP_UNIT) :
    ((bSubS x s : ℤ) - (ACC_BIAS : ℤ)) = ((x : ℤ) - (ACC_BIAS : ℤ)) - s.toInt ∧
    BiasedCap (cap + 1) (bSubS x s) := by
  have hB : ACC_BIAS = 1000000000000000000000000 := rfl
  have hU : CAP_UNIT = 100000000000000000 := rfl
  have hge := hx.ge_half hcap
  have hno : s.mag ≤ x := by rw [hB] at hge; rw [hU] at hs; omega
  have hto := bSubS_toInt hno
  refine ⟨by omega, ?_⟩
  unfold BiasedCap at hx ⊢
  have hsabs : |s.toInt| ≤ (CAP_UNIT : ℤ) := by
    have : |s.toInt| = (s.mag : ℤ) := by
      cases s with | mk neg mag => cases neg <;> simp [SInt.toInt]
    omega
  have htri : |(bSubS x s : ℤ) - (ACC_BIAS : ℤ)| ≤ |(x : ℤ) - (ACC_BIAS : ℤ)| + |s.toInt| := by
    rw [show (bSubS x s : ℤ) - (ACC_BIAS : ℤ) = ((x : ℤ) - (ACC_BIAS : ℤ)) - s.toInt by omega]
    exact abs_sub _ _
  push_cast
  linarith

private lemma BiasedCap.addSMul {cap x k : Nat} {s : SInt}
    (hx : BiasedCap cap x) (hcap : cap ≤ 200000) (hs : s.mag * k ≤ CAP_UNIT) :
    ((bAddSMul x s k : ℤ) - (ACC_BIAS : ℤ)) = ((x : ℤ) - (ACC_BIAS : ℤ)) + s.toInt * (k : ℤ) ∧
    BiasedCap (cap + 1) (bAddSMul x s k) := by
  have hB : ACC_BIAS = 1000000000000000000000000 := rfl
  have hU : CAP_UNIT = 100000000000000000 := rfl
  have hge := hx.ge_half hcap
  have hno : s.mag * k ≤ x := by rw [hB] at hge; rw [hU] at hs; omega
  have hto := bAddSMul_toInt hno
  refine ⟨by omega, ?_⟩
  unfold BiasedCap at hx ⊢
  have hsabs : |s.toInt * (k : ℤ)| ≤ (CAP_UNIT : ℤ) := by
    rw [abs_mul]
    have : |s.toInt| = (s.mag : ℤ) := by
      cases s with | mk neg mag => cases neg <;> simp [SInt.toInt]
    rw [this, abs_of_nonneg (Int.natCast_nonneg k)]
    exact_mod_cast hs
  have htri : |(bAddSMul x s k : ℤ) - (ACC_BIAS : ℤ)| ≤ |(x : ℤ) - (ACC_BIAS : ℤ)| + |s.toInt * (k : ℤ)| := by
    rw [show (bAddSMul x s k : ℤ) - (ACC_BIAS : ℤ) = ((x : ℤ) - (ACC_BIAS : ℤ)) + s.toInt * (k : ℤ) by omega]
    exact abs_add_le _ _
  push_cast
  linarith

private lemma BiasedCap.subSMul {cap x k : Nat} {s : SInt}
    (hx : BiasedCap cap x) (hcap : cap ≤ 200000) (hs : s.mag * k ≤ CAP_UNIT) :
    ((bSubSMul x s k : ℤ) - (ACC_BIAS : ℤ)) = ((x : ℤ) - (ACC_BIAS : ℤ)) - s.toInt * (k : ℤ) ∧
    BiasedCap (cap + 1) (bSubSMul x s k) := by
  have hB : ACC_BIAS = 1000000000000000000000000 := rfl
  have hU : CAP_UNIT = 100000000000000000 := rfl
  have hge := hx.ge_half hcap
  have hno : s.mag * k ≤ x := by rw [hB] at hge; rw [hU] at hs; omega
  have hto := bSubSMul_toInt hno
  refine ⟨by omega, ?_⟩
  unfold BiasedCap at hx ⊢
  have hsabs : |s.toInt * (k : ℤ)| ≤ (CAP_UNIT : ℤ) := by
    rw [abs_mul]
    have : |s.toInt| = (s.mag : ℤ) := by
      cases s with | mk neg mag => cases neg <;> simp [SInt.toInt]
    rw [this, abs_of_nonneg (Int.natCast_nonneg k)]
    exact_mod_cast hs
  have htri : |(bSubSMul x s k : ℤ) - (ACC_BIAS : ℤ)| ≤ |(x : ℤ) - (ACC_BIAS : ℤ)| + |s.toInt * (k : ℤ)| := by
    rw [show (bSubSMul x s k : ℤ) - (ACC_BIAS : ℤ) = ((x : ℤ) - (ACC_BIAS : ℤ)) - s.toInt * (k : ℤ) by omega]
    exact abs_sub _ _
  push_cast
  linarith

private lemma BiasedCap.addNat {cap x n : Nat}
    (hx : BiasedCap cap x) (hn : n ≤ CAP_UNIT) :
    ((Nat.add x n : ℤ) - (ACC_BIAS : ℤ)) = ((x : ℤ) - (ACC_BIAS : ℤ)) + (n : ℤ) ∧
    BiasedCap (cap + 1) (Nat.add x n) := by
  rw [natAdd_eq]
  refine ⟨by push_cast; ring, ?_⟩
  unfold BiasedCap at hx ⊢
  have htri : |((x + n : Nat) : ℤ) - (ACC_BIAS : ℤ)| ≤ |(x : ℤ) - (ACC_BIAS : ℤ)| + |(n : ℤ)| := by
    rw [show ((x + n : Nat) : ℤ) - (ACC_BIAS : ℤ) = ((x : ℤ) - (ACC_BIAS : ℤ)) + (n : ℤ) by push_cast; ring]
    exact abs_add_le _ _
  have : |(n : ℤ)| ≤ (CAP_UNIT : ℤ) := by rw [abs_of_nonneg (Int.natCast_nonneg n)]; exact_mod_cast hn
  push_cast at htri ⊢
  linarith

private lemma BiasedCap.subNat {cap x n : Nat}
    (hx : BiasedCap cap x) (hcap : cap ≤ 200000) (hn : n ≤ CAP_UNIT) :
    ((Nat.sub x n : ℤ) - (ACC_BIAS : ℤ)) = ((x : ℤ) - (ACC_BIAS : ℤ)) - (n : ℤ) ∧
    BiasedCap (cap + 1) (Nat.sub x n) := by
  have hB : ACC_BIAS = 1000000000000000000000000 := rfl
  have hU : CAP_UNIT = 100000000000000000 := rfl
  have hge := hx.ge_half hcap
  have hno : n ≤ x := by rw [hB] at hge; rw [hU] at hn; omega
  rw [natSub_eq]
  refine ⟨by rw [Int.ofNat_sub hno]; ring, ?_⟩
  unfold BiasedCap at hx ⊢
  have htri : |((x - n : Nat) : ℤ) - (ACC_BIAS : ℤ)| ≤ |(x : ℤ) - (ACC_BIAS : ℤ)| + |(n : ℤ)| := by
    rw [Int.ofNat_sub hno, show (x : ℤ) - (n : ℤ) - (ACC_BIAS : ℤ) = ((x : ℤ) - (ACC_BIAS : ℤ)) - (n : ℤ) by ring]
    exact abs_sub _ _
  have : |(n : ℤ)| ≤ (CAP_UNIT : ℤ) := by rw [abs_of_nonneg (Int.natCast_nonneg n)]; exact_mod_cast hn
  push_cast
  linarith

private lemma BiasedCap.addS_subNat {cap x n : Nat} {s : SInt}
    (hx : BiasedCap cap x) (hcap : cap ≤ 200000) (hs : s.mag + n ≤ CAP_UNIT) :
    ((Nat.sub (bAddS x s) n : ℤ) - (ACC_BIAS : ℤ)) = ((x : ℤ) - (ACC_BIAS : ℤ)) + s.toInt - (n : ℤ) ∧
    BiasedCap (cap + 1) (Nat.sub (bAddS x s) n) := by
  have hB : ACC_BIAS = 1000000000000000000000000 := rfl
  have hU : CAP_UNIT = 100000000000000000 := rfl
  have hge := hx.ge_half hcap
  have hno1 : s.mag ≤ x := by rw [hB] at hge; rw [hU] at hs; omega
  have h1 := bAddS_toInt hno1
  have hno2 : n ≤ bAddS x s := by
    have : -(s.mag : ℤ) ≤ s.toInt := by cases s with | mk neg mag => cases neg <;> simp [SInt.toInt]
    rw [hB] at hge; rw [hU] at hs; omega
  rw [natSub_eq]
  have heq : ((bAddS x s - n : Nat) : ℤ) - (ACC_BIAS : ℤ) = ((x : ℤ) - (ACC_BIAS : ℤ)) + s.toInt - (n : ℤ) := by
    rw [Int.ofNat_sub hno2]; omega
  refine ⟨heq, ?_⟩
  unfold BiasedCap at hx ⊢
  have hsabs : |s.toInt| = (s.mag : ℤ) := by cases s with | mk neg mag => cases neg <;> simp [SInt.toInt]
  have htri : |((bAddS x s - n : Nat) : ℤ) - (ACC_BIAS : ℤ)| ≤
      |(x : ℤ) - (ACC_BIAS : ℤ)| + |s.toInt| + (n : ℤ) := by
    rw [heq]
    have hA := abs_sub (((x : ℤ) - (ACC_BIAS : ℤ)) + s.toInt) (n : ℤ)
    have hB' := abs_add_le ((x : ℤ) - (ACC_BIAS : ℤ)) s.toInt
    rw [abs_of_nonneg (Int.natCast_nonneg n)] at hA
    linarith
  have hsum : (s.mag : ℤ) + (n : ℤ) ≤ (CAP_UNIT : ℤ) := by exact_mod_cast hs
  push_cast
  linarith

private lemma BiasedCap.addNat_subNat {cap x m n : Nat}
    (hx : BiasedCap cap x) (hcap : cap ≤ 200000) (hmn : m + n ≤ CAP_UNIT) :
    ((Nat.sub (Nat.add x m) n : ℤ) - (ACC_BIAS : ℤ)) = ((x : ℤ) - (ACC_BIAS : ℤ)) + (m : ℤ) - (n : ℤ) ∧
    BiasedCap (cap + 1) (Nat.sub (Nat.add x m) n) := by
  have h := hx.addS_subNat (s := sPos m) hcap (by simpa [sPos] using hmn)
  simpa [bAddS, sPos, SInt.toInt] using h

private lemma BiasedCap.addS_addS {cap x : Nat} {s1 s2 : SInt}
    (hx : BiasedCap cap x) (hcap : cap ≤ 200000) (hs : s1.mag + s2.mag ≤ CAP_UNIT) :
    ((bAddS (bAddS x s1) s2 : ℤ) - (ACC_BIAS : ℤ)) = ((x : ℤ) - (ACC_BIAS : ℤ)) + s1.toInt + s2.toInt ∧
    BiasedCap (cap + 1) (bAddS (bAddS x s1) s2) := by
  have hB : ACC_BIAS = 1000000000000000000000000 := rfl
  have hU : CAP_UNIT = 100000000000000000 := rfl
  have hge := hx.ge_half hcap
  have hno1 : s1.mag ≤ x := by rw [hB] at hge; rw [hU] at hs; omega
  have h1 := bAddS_toInt hno1
  have hno2 : s2.mag ≤ bAddS x s1 := by
    have : -(s1.mag : ℤ) ≤ s1.toInt := by cases s1 with | mk neg mag => cases neg <;> simp [SInt.toInt]
    rw [hB] at hge; rw [hU] at hs; omega
  have h2 := bAddS_toInt hno2
  have heq : ((bAddS (bAddS x s1) s2 : ℤ) - (ACC_BIAS : ℤ)) = ((x : ℤ) - (ACC_BIAS : ℤ)) + s1.toInt + s2.toInt := by omega
  refine ⟨heq, ?_⟩
  unfold BiasedCap at hx ⊢
  have hs1 : |s1.toInt| = (s1.mag : ℤ) := by cases s1 with | mk neg mag => cases neg <;> simp [SInt.toInt]
  have hs2 : |s2.toInt| = (s2.mag : ℤ) := by cases s2 with | mk neg mag => cases neg <;> simp [SInt.toInt]
  have htri : |(bAddS (bAddS x s1) s2 : ℤ) - (ACC_BIAS : ℤ)| ≤
      |(x : ℤ) - (ACC_BIAS : ℤ)| + |s1.toInt| + |s2.toInt| := by
    rw [heq]
    have hA := abs_add_le (((x : ℤ) - (ACC_BIAS : ℤ)) + s1.toInt) s2.toInt
    have hB' := abs_add_le ((x : ℤ) - (ACC_BIAS : ℤ)) s1.toInt
    linarith
  have hsum : (s1.mag : ℤ) + (s2.mag : ℤ) ≤ (CAP_UNIT : ℤ) := by exact_mod_cast hs
  push_cast
  linarith

private lemma BiasedCap.subS_subS {cap x : Nat} {s1 s2 : SInt}
    (hx : BiasedCap cap x) (hcap : cap ≤ 200000) (hs : s1.mag + s2.mag ≤ CAP_UNIT) :
    ((bSubS (bSubS x s1) s2 : ℤ) - (ACC_BIAS : ℤ)) = ((x : ℤ) - (ACC_BIAS : ℤ)) - s1.toInt - s2.toInt ∧
    BiasedCap (cap + 1) (bSubS (bSubS x s1) s2) := by
  have hB : ACC_BIAS = 1000000000000000000000000 := rfl
  have hU : CAP_UNIT = 100000000000000000 := rfl
  have hge := hx.ge_half hcap
  have hno1 : s1.mag ≤ x := by rw [hB] at hge; rw [hU] at hs; omega
  have h1 := bSubS_toInt hno1
  have hno2 : s2.mag ≤ bSubS x s1 := by
    have : s1.toInt ≤ (s1.mag : ℤ) := by cases s1 with | mk neg mag => cases neg <;> simp [SInt.toInt]
    rw [hB] at hge; rw [hU] at hs; omega
  have h2 := bSubS_toInt hno2
  have heq : ((bSubS (bSubS x s1) s2 : ℤ) - (ACC_BIAS : ℤ)) = ((x : ℤ) - (ACC_BIAS : ℤ)) - s1.toInt - s2.toInt := by omega
  refine ⟨heq, ?_⟩
  unfold BiasedCap at hx ⊢
  have hs1 : |s1.toInt| = (s1.mag : ℤ) := by cases s1 with | mk neg mag => cases neg <;> simp [SInt.toInt]
  have hs2 : |s2.toInt| = (s2.mag : ℤ) := by cases s2 with | mk neg mag => cases neg <;> simp [SInt.toInt]
  have htri : |(bSubS (bSubS x s1) s2 : ℤ) - (ACC_BIAS : ℤ)| ≤
      |(x : ℤ) - (ACC_BIAS : ℤ)| + |s1.toInt| + |s2.toInt| := by
    rw [heq]
    have hA := abs_sub (((x : ℤ) - (ACC_BIAS : ℤ)) - s1.toInt) s2.toInt
    have hB' := abs_sub ((x : ℤ) - (ACC_BIAS : ℤ)) s1.toInt
    linarith
  have hsum : (s1.mag : ℤ) + (s2.mag : ℤ) ≤ (CAP_UNIT : ℤ) := by exact_mod_cast hs
  push_cast
  linarith

private lemma BiasedCap.addW {ca ce a e w : Nat}
    (ha : BiasedCap ca a) (he : BiasedCap ce e) (hcap : ca + w * ce ≤ 200000) :
    ((bAddW a e w : ℤ) - (ACC_BIAS : ℤ)) =
      ((a : ℤ) - (ACC_BIAS : ℤ)) + (w : ℤ) * ((e : ℤ) - (ACC_BIAS : ℤ)) ∧
    BiasedCap (ca + w * ce) (bAddW a e w) := by
  have hB : ACC_BIAS = 1000000000000000000000000 := rfl
  have hU : CAP_UNIT = 100000000000000000 := rfl
  have hca_le : ca ≤ 200000 := by omega
  have hge := ha.ge_half hca_le
  have hbabs : (bAbs e : ℤ) ≤ (ce : ℤ) * (CAP_UNIT : ℤ) := by
    rw [bAbs_toInt]; exact he
  have hno : w * bAbs e ≤ a := by
    have h1 : (w : ℤ) * (bAbs e : ℤ) ≤ (w : ℤ) * ((ce : ℤ) * (CAP_UNIT : ℤ)) :=
      mul_le_mul_of_nonneg_left hbabs (Int.natCast_nonneg w)
    have h2 : (w * ce : Nat) ≤ 200000 := by omega
    have h3 : (w : ℤ) * ((ce : ℤ) * (CAP_UNIT : ℤ)) ≤ 200000 * (CAP_UNIT : ℤ) := by
      have : ((w * ce : Nat) : ℤ) ≤ 200000 := by exact_mod_cast h2
      have hU_nn : (0 : ℤ) ≤ (CAP_UNIT : ℤ) := Int.natCast_nonneg _
      nlinarith only [this, hU_nn, show (w : ℤ) * ((ce : ℤ) * (CAP_UNIT : ℤ)) = ((w * ce : Nat) : ℤ) * (CAP_UNIT : ℤ) by push_cast; ring]
    rw [hB] at hge; rw [hU] at h1 h3
    push_cast at h1 h3
    have hge_z : (500000000000000000000000 : ℤ) ≤ (a : ℤ) := by omega
    have : ((w * bAbs e : Nat) : ℤ) ≤ (a : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have hto := bAddW_toInt hno
  have heq : ((bAddW a e w : ℤ) - (ACC_BIAS : ℤ)) =
      ((a : ℤ) - (ACC_BIAS : ℤ)) + (w : ℤ) * ((e : ℤ) - (ACC_BIAS : ℤ)) := by omega
  refine ⟨heq, ?_⟩
  unfold BiasedCap at ha he ⊢
  have htri : |(bAddW a e w : ℤ) - (ACC_BIAS : ℤ)| ≤
      |(a : ℤ) - (ACC_BIAS : ℤ)| + (w : ℤ) * |(e : ℤ) - (ACC_BIAS : ℤ)| := by
    rw [heq]
    have h1 := abs_add_le ((a : ℤ) - (ACC_BIAS : ℤ)) ((w : ℤ) * ((e : ℤ) - (ACC_BIAS : ℤ)))
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg w)] at h1
    exact h1
  have hmul : (w : ℤ) * |(e : ℤ) - (ACC_BIAS : ℤ)| ≤ (w : ℤ) * ((ce : ℤ) * (CAP_UNIT : ℤ)) :=
    mul_le_mul_of_nonneg_left he (Int.natCast_nonneg w)
  have hring : ((ca + w * ce : Nat) : ℤ) * (CAP_UNIT : ℤ) =
      (ca : ℤ) * (CAP_UNIT : ℤ) + (w : ℤ) * ((ce : ℤ) * (CAP_UNIT : ℤ)) := by push_cast; ring
  linarith

private lemma TayCaps.empty : TayCaps 0 emptyTayAcc :=
  { valLb := BiasedCap.empty, g0 := BiasedCap.empty, g1 := BiasedCap.empty,
    g2 := BiasedCap.empty, g3 := BiasedCap.empty, g4 := BiasedCap.empty,
    g5 := BiasedCap.empty, g6 := BiasedCap.empty, g7 := BiasedCap.empty,
    h44 := BiasedCap.empty, h24 := BiasedCap.empty, h34 := BiasedCap.empty,
    h03 := BiasedCap.empty, h12 := BiasedCap.empty, h04 := BiasedCap.empty, h14 := BiasedCap.empty,
    h77 := BiasedCap.empty, h57 := BiasedCap.empty, h67 := BiasedCap.empty,
    h06 := BiasedCap.empty, h15 := BiasedCap.empty, h07 := BiasedCap.empty, h17 := BiasedCap.empty,
    h26 := BiasedCap.empty, h35 := BiasedCap.empty, h27 := BiasedCap.empty, h37 := BiasedCap.empty,
    h45 := BiasedCap.empty, h46 := BiasedCap.empty, h47 := BiasedCap.empty }

private lemma TayCaps.mono {c1 c2 : Nat} {acc : TayAcc} (h : c1 ≤ c2) (hc : TayCaps c1 acc) :
    TayCaps c2 acc :=
  { valLb := hc.valLb.mono h, g0 := hc.g0.mono h, g1 := hc.g1.mono h,
    g2 := hc.g2.mono h, g3 := hc.g3.mono h, g4 := hc.g4.mono h,
    g5 := hc.g5.mono h, g6 := hc.g6.mono h, g7 := hc.g7.mono h,
    h44 := hc.h44.mono h, h24 := hc.h24.mono h, h34 := hc.h34.mono h,
    h03 := hc.h03.mono h, h12 := hc.h12.mono h, h04 := hc.h04.mono h, h14 := hc.h14.mono h,
    h77 := hc.h77.mono h, h57 := hc.h57.mono h, h67 := hc.h67.mono h,
    h06 := hc.h06.mono h, h15 := hc.h15.mono h, h07 := hc.h07.mono h, h17 := hc.h17.mono h,
    h26 := hc.h26.mono h, h35 := hc.h35.mono h, h27 := hc.h27.mono h, h37 := hc.h37.mono h,
    h45 := hc.h45.mono h, h46 := hc.h46.mono h, h47 := hc.h47.mono h }

private lemma abs_add_err {x1 x2 a1 a2 r1 r2 : ℝ}
    (h1 : |x1 - a1| ≤ r1) (h2 : |x2 - a2| ≤ r2) :
    |(x1 + x2) - (a1 + a2)| ≤ r1 + r2 := by
  have heq : (x1 + x2) - (a1 + a2) = (x1 - a1) + (x2 - a2) := by ring
  rw [heq]; exact le_trans (abs_add_le _ _) (add_le_add h1 h2)

private lemma abs_scale_add_err {x1 x2 a1 a2 r1 r2 : ℝ} (w : Nat)
    (h1 : |x1 - a1| ≤ r1) (h2 : |x2 - a2| ≤ r2) :
    |(x1 + (w : ℝ) * x2) - (a1 + (w : ℝ) * a2)| ≤ r1 + (w : ℝ) * r2 := by
  have heq : (x1 + (w : ℝ) * x2) - (a1 + (w : ℝ) * a2) = (x1 - a1) + (w : ℝ) * (x2 - a2) := by ring
  rw [heq]
  have hmul : |(w : ℝ) * (x2 - a2)| ≤ (w : ℝ) * r2 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg w)]
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg w)
  exact le_trans (abs_add_le _ _) (add_le_add h1 hmul)

private lemma int_to_div_W2_add {a b d : ℤ} (h : a = b + d) :
    (a : ℝ) / (W_INT : ℝ) ^ 2 = (b : ℝ) / (W_INT : ℝ) ^ 2 + (d : ℝ) / (W_INT : ℝ) ^ 2 := by
  rw [h, Int.cast_add, add_div]

private lemma int_to_div_W2_sub {a b d : ℤ} (h : a = b - d) :
    (a : ℝ) / (W_INT : ℝ) ^ 2 = (b : ℝ) / (W_INT : ℝ) ^ 2 - (d : ℝ) / (W_INT : ℝ) ^ 2 := by
  rw [h, Int.cast_sub, sub_div]

private lemma int_to_div_W2_addW {a b c : ℤ} {w : Nat} (h : a = b + (w : ℤ) * c) :
    (a : ℝ) / (W_INT : ℝ) ^ 2 = (b : ℝ) / (W_INT : ℝ) ^ 2 + (w : ℝ) * ((c : ℝ) / (W_INT : ℝ) ^ 2) := by
  rw [h]; push_cast; ring

-- ============================================================================
-- Section 2: `TayBound` Zero, Const, `accumWeighted`, and Bilinear Helpers
-- ============================================================================

noncomputable section

private def tayBound_zero (lk : LeafK) (δ : Fin 8 → ℝ) :
    TayBound lk δ (fun _ => 0) emptyTayAcc where
  f' := fun _ => 0
  f'' := fun _ => 0
  hf1 := fun s _ => hasDerivAt_const s (0 : ℝ)
  hf2 := fun s _ => hasDerivAt_const s (0 : ℝ)
  G := fun _ => 0
  hf'0 := by simp
  H44 := fun _ => 0
  H24 := fun _ => 0
  H34 := fun _ => 0
  H03 := fun _ => 0
  H12 := fun _ => 0
  H04 := fun _ => 0
  H14 := fun _ => 0
  H77 := fun _ => 0
  H57 := fun _ => 0
  H67 := fun _ => 0
  H06 := fun _ => 0
  H15 := fun _ => 0
  H07 := fun _ => 0
  H17 := fun _ => 0
  H26 := fun _ => 0
  H35 := fun _ => 0
  H27 := fun _ => 0
  H37 := fun _ => 0
  H45 := fun _ => 0
  H46 := fun _ => 0
  H47 := fun _ => 0
  hf'' := fun _ _ => by cases lk <;> simp
  hval := by simp [emptyTayAcc]
  hg0 := by simp [emptyTayAcc, emptyGradB3]
  hg1 := by simp [emptyTayAcc, emptyGradB3]
  hg2 := by cases lk <;> simp [emptyTayAcc, emptyGradB5]
  hg3 := by cases lk <;> simp [emptyTayAcc, emptyGradB5]
  hg4 := by cases lk <;> simp [emptyTayAcc, emptyGradB5]
  hg5 := by cases lk <;> simp [emptyTayAcc, emptyGradB7]
  hg6 := by cases lk <;> simp [emptyTayAcc, emptyGradB7]
  hg7 := by cases lk <;> simp [emptyTayAcc, emptyGradB7]
  hH44 := fun _ _ _ => by simp [emptyTayAcc, emptyHessL1]
  hH24 := fun _ _ _ => by simp [emptyTayAcc, emptyHessL1]
  hH34 := fun _ _ _ => by simp [emptyTayAcc, emptyHessL1]
  hH03 := fun _ _ _ => by simp [emptyTayAcc, emptyHessL1]
  hH12 := fun _ _ _ => by simp [emptyTayAcc, emptyHessL1]
  hH04 := fun _ _ _ => by simp [emptyTayAcc, emptyHessL1]
  hH14 := fun _ _ _ => by simp [emptyTayAcc, emptyHessL1]
  hH77 := fun _ _ _ => by simp [emptyTayAcc, emptyHessL2]
  hH57 := fun _ _ _ => by simp [emptyTayAcc, emptyHessL2]
  hH67 := fun _ _ _ => by simp [emptyTayAcc, emptyHessL2]
  hH06 := fun _ _ _ => by simp [emptyTayAcc, emptyHessL2]
  hH15 := fun _ _ _ => by simp [emptyTayAcc, emptyHessL2]
  hH07 := fun _ _ _ => by simp [emptyTayAcc, emptyHessL2]
  hH17 := fun _ _ _ => by simp [emptyTayAcc, emptyHessL2]
  hH26 := fun _ _ _ => by simp [emptyTayAcc, emptyHessL2]
  hH35 := fun _ _ _ => by simp [emptyTayAcc, emptyHessL2]
  hH27 := fun _ _ _ => by simp [emptyTayAcc, emptyHessL2]
  hH37 := fun _ _ _ => by simp [emptyTayAcc, emptyHessL2]
  hH45 := fun _ _ _ => by simp [emptyTayAcc, emptyHessL2]
  hH46 := fun _ _ _ => by simp [emptyTayAcc, emptyHessL2]
  hH47 := fun _ _ _ => by simp [emptyTayAcc, emptyHessL2]

private def tayBound_add_const {lk : LeafK} {δ : Fin 8 → ℝ} {f : ℝ → ℝ} {acc : TayAcc}
    {cap ps cr : Nat} {c0 : ℝ}
    (htb : TayBound lk δ f acc) (hcap_acc : TayCaps cap acc)
    (hps : ps ≤ CAP_UNIT) (hc0 : (ps : ℝ) / (W_INT : ℝ) ^ 2 ≤ c0) :
    let acc' : TayAcc := ⟨true, cr, Nat.add acc.valLb ps, acc.gb3, acc.gb5, acc.gb7, acc.hl1, acc.hl2⟩
    TayBound lk δ (fun s => f s + c0) acc' ×' PLift (TayCaps (cap + 1) acc') := by
  have hval := hcap_acc.valLb.addNat hps
  refine ⟨
    { f' := htb.f', f'' := htb.f'',
      hf1 := fun s hs => (htb.hf1 s hs).add_const c0,
      hf2 := htb.hf2, G := htb.G, hf'0 := htb.hf'0,
      H44 := htb.H44, H24 := htb.H24, H34 := htb.H34,
      H03 := htb.H03, H12 := htb.H12, H04 := htb.H04, H14 := htb.H14,
      H77 := htb.H77, H57 := htb.H57, H67 := htb.H67,
      H06 := htb.H06, H15 := htb.H15, H07 := htb.H07, H17 := htb.H17,
      H26 := htb.H26, H35 := htb.H35, H27 := htb.H27, H37 := htb.H37,
      H45 := htb.H45, H46 := htb.H46, H47 := htb.H47,
      hf'' := htb.hf'',
      hval := by
        dsimp only
        rw [int_to_div_W2_add hval.1]
        have h1 := htb.hval
        push_cast at h1 ⊢; linarith,
      hg0 := htb.hg0, hg1 := htb.hg1, hg2 := htb.hg2, hg3 := htb.hg3, hg4 := htb.hg4,
      hg5 := htb.hg5, hg6 := htb.hg6, hg7 := htb.hg7,
      hH44 := htb.hH44, hH24 := htb.hH24, hH34 := htb.hH34,
      hH03 := htb.hH03, hH12 := htb.hH12, hH04 := htb.hH04, hH14 := htb.hH14,
      hH77 := htb.hH77, hH57 := htb.hH57, hH67 := htb.hH67,
      hH06 := htb.hH06, hH15 := htb.hH15, hH07 := htb.hH07, hH17 := htb.hH17,
      hH26 := htb.hH26, hH35 := htb.hH35, hH27 := htb.hH27, hH37 := htb.hH37,
      hH45 := htb.hH45, hH46 := htb.hH46, hH47 := htb.hH47 },
    ⟨{ valLb := hval.2,
       g0 := hcap_acc.g0.mono (Nat.le_succ _), g1 := hcap_acc.g1.mono (Nat.le_succ _),
       g2 := hcap_acc.g2.mono (Nat.le_succ _), g3 := hcap_acc.g3.mono (Nat.le_succ _), g4 := hcap_acc.g4.mono (Nat.le_succ _),
       g5 := hcap_acc.g5.mono (Nat.le_succ _), g6 := hcap_acc.g6.mono (Nat.le_succ _), g7 := hcap_acc.g7.mono (Nat.le_succ _),
       h44 := hcap_acc.h44.mono (Nat.le_succ _), h24 := hcap_acc.h24.mono (Nat.le_succ _), h34 := hcap_acc.h34.mono (Nat.le_succ _),
       h03 := hcap_acc.h03.mono (Nat.le_succ _), h12 := hcap_acc.h12.mono (Nat.le_succ _),
       h04 := hcap_acc.h04.mono (Nat.le_succ _), h14 := hcap_acc.h14.mono (Nat.le_succ _),
       h77 := hcap_acc.h77.mono (Nat.le_succ _), h57 := hcap_acc.h57.mono (Nat.le_succ _), h67 := hcap_acc.h67.mono (Nat.le_succ _),
       h06 := hcap_acc.h06.mono (Nat.le_succ _), h15 := hcap_acc.h15.mono (Nat.le_succ _),
       h07 := hcap_acc.h07.mono (Nat.le_succ _), h17 := hcap_acc.h17.mono (Nat.le_succ _),
       h26 := hcap_acc.h26.mono (Nat.le_succ _), h35 := hcap_acc.h35.mono (Nat.le_succ _),
       h27 := hcap_acc.h27.mono (Nat.le_succ _), h37 := hcap_acc.h37.mono (Nat.le_succ _),
       h45 := hcap_acc.h45.mono (Nat.le_succ _), h46 := hcap_acc.h46.mono (Nat.le_succ _), h47 := hcap_acc.h47.mono (Nat.le_succ _) }⟩⟩

private lemma bAddW_err_step {ca ce a e w r1 r2 : Nat} {x1 x2 : ℝ}
    (ha : BiasedCap ca a) (he : BiasedCap ce e) (hcap : ca + w * ce ≤ 200000)
    (h1 : |x1 - (((a : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (r1 : ℝ) / (W_INT : ℝ) ^ 2)
    (h2 : |x2 - (((e : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (r2 : ℝ) / (W_INT : ℝ) ^ 2) :
    |(x1 + (w : ℝ) * x2) - (((bAddW a e w : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤
      ((Nat.add r1 (Nat.mul w r2) : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
  have hw := ha.addW he hcap
  rw [int_to_div_W2_addW hw.1]
  have h := abs_scale_add_err w h1 h2
  rw [natAdd_eq, natMul_eq]
  have hr : ((r1 + w * r2 : Nat) : ℝ) / (W_INT : ℝ) ^ 2 =
      (r1 : ℝ) / (W_INT : ℝ) ^ 2 + (w : ℝ) * ((r2 : ℝ) / (W_INT : ℝ) ^ 2) := by push_cast; ring
  rw [hr]; exact h

private lemma bAddW_eq_step {ca ce a e w : Nat} {x1 x2 : ℝ}
    (ha : BiasedCap ca a) (he : BiasedCap ce e) (hcap : ca + w * ce ≤ 200000)
    (h1 : x1 = (((a : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2)
    (h2 : x2 = (((e : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2) :
    x1 + (w : ℝ) * x2 = (((bAddW a e w : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 := by
  have hw := ha.addW he hcap
  rw [int_to_div_W2_addW hw.1, h1, h2]

private def accumWeighted_sound {lk : LeafK} {δ : Fin 8 → ℝ} {fa fe : ℝ → ℝ} {a e : TayAcc}
    {ca ce w : Nat}
    (hta : TayBound lk δ fa a) (hte : TayBound lk δ fe e)
    (hca : TayCaps ca a) (hce : TayCaps ce e) (hcap : ca + w * ce ≤ 200000) :
    TayBound lk δ (fun s => fa s + (w : ℝ) * fe s) (accumWeighted lk w e a) ×'
    PLift (TayCaps (ca + w * ce) (accumWeighted lk w e a)) := by
  have hca_le : ca ≤ ca + w * ce := Nat.le_add_right _ _
  refine ⟨
    { f' := fun s => hta.f' s + (w : ℝ) * hte.f' s,
      f'' := fun s => hta.f'' s + (w : ℝ) * hte.f'' s,
      hf1 := fun s hs => (hta.hf1 s hs).add ((hte.hf1 s hs).const_mul (w : ℝ)),
      hf2 := fun s hs => (hta.hf2 s hs).add ((hte.hf2 s hs).const_mul (w : ℝ)),
      G := fun k => hta.G k + (w : ℝ) * hte.G k,
      hf'0 := by
        rw [hta.hf'0, hte.hf'0, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring,
      H44 := fun s => hta.H44 s + (w : ℝ) * hte.H44 s,
      H24 := fun s => hta.H24 s + (w : ℝ) * hte.H24 s,
      H34 := fun s => hta.H34 s + (w : ℝ) * hte.H34 s,
      H03 := fun s => hta.H03 s + (w : ℝ) * hte.H03 s,
      H12 := fun s => hta.H12 s + (w : ℝ) * hte.H12 s,
      H04 := fun s => hta.H04 s + (w : ℝ) * hte.H04 s,
      H14 := fun s => hta.H14 s + (w : ℝ) * hte.H14 s,
      H77 := fun s => hta.H77 s + (w : ℝ) * hte.H77 s,
      H57 := fun s => hta.H57 s + (w : ℝ) * hte.H57 s,
      H67 := fun s => hta.H67 s + (w : ℝ) * hte.H67 s,
      H06 := fun s => hta.H06 s + (w : ℝ) * hte.H06 s,
      H15 := fun s => hta.H15 s + (w : ℝ) * hte.H15 s,
      H07 := fun s => hta.H07 s + (w : ℝ) * hte.H07 s,
      H17 := fun s => hta.H17 s + (w : ℝ) * hte.H17 s,
      H26 := fun s => hta.H26 s + (w : ℝ) * hte.H26 s,
      H35 := fun s => hta.H35 s + (w : ℝ) * hte.H35 s,
      H27 := fun s => hta.H27 s + (w : ℝ) * hte.H27 s,
      H37 := fun s => hta.H37 s + (w : ℝ) * hte.H37 s,
      H45 := fun s => hta.H45 s + (w : ℝ) * hte.H45 s,
      H46 := fun s => hta.H46 s + (w : ℝ) * hte.H46 s,
      H47 := fun s => hta.H47 s + (w : ℝ) * hte.H47 s,
      hf'' := fun s hs => by
        rw [hta.hf'' s hs, hte.hf'' s hs]
        cases lk <;> ring,
      hval := by
        dsimp only [accumWeighted]
        rw [int_to_div_W2_addW (hca.valLb.addW hce.valLb hcap).1]
        have h1 := hta.hval; have h2 := hte.hval
        have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
        nlinarith only [h1, h2, hw0],
      hg0 := bAddW_err_step hca.g0 hce.g0 hcap hta.hg0 hte.hg0,
      hg1 := bAddW_err_step hca.g1 hce.g1 hcap hta.hg1 hte.hg1,
      hg2 := by
        cases lk with
        | l0 =>
          left; refine ⟨rfl, ?_⟩
          rcases hta.hg2 with ⟨_, ha0⟩ | ⟨hne, _⟩
          · rcases hte.hg2 with ⟨_, he0⟩ | ⟨hne, _⟩
            · simp [ha0, he0]
            · exact absurd rfl hne
          · exact absurd rfl hne
        | wedge | cut | l1 | l2 =>
          right; refine ⟨(by intro h; cases h), ?_⟩
          rcases hta.hg2 with ⟨hlk, _⟩ | ⟨_, ha2⟩
          · cases hlk
          · rcases hte.hg2 with ⟨hlk, _⟩ | ⟨_, he2⟩
            · cases hlk
            · exact bAddW_err_step hca.g2 hce.g2 hcap ha2 he2,
      hg3 := by
        cases lk with
        | l0 =>
          left; refine ⟨rfl, ?_⟩
          rcases hta.hg3 with ⟨_, ha0⟩ | ⟨hne, _⟩
          · rcases hte.hg3 with ⟨_, he0⟩ | ⟨hne, _⟩
            · simp [ha0, he0]
            · exact absurd rfl hne
          · exact absurd rfl hne
        | wedge | cut | l1 | l2 =>
          right; refine ⟨(by intro h; cases h), ?_⟩
          rcases hta.hg3 with ⟨hlk, _⟩ | ⟨_, ha3⟩
          · cases hlk
          · rcases hte.hg3 with ⟨hlk, _⟩ | ⟨_, he3⟩
            · cases hlk
            · exact bAddW_err_step hca.g3 hce.g3 hcap ha3 he3,
      hg4 := by
        cases lk with
        | l0 =>
          left; refine ⟨rfl, ?_⟩
          rcases hta.hg4 with ⟨_, ha0⟩ | ⟨hne, _⟩
          · rcases hte.hg4 with ⟨_, he0⟩ | ⟨hne, _⟩
            · simp [ha0, he0]
            · exact absurd rfl hne
          · exact absurd rfl hne
        | wedge | cut | l1 | l2 =>
          right; refine ⟨(by intro h; cases h), ?_⟩
          rcases hta.hg4 with ⟨hlk, _⟩ | ⟨_, ha4⟩
          · cases hlk
          · rcases hte.hg4 with ⟨hlk, _⟩ | ⟨_, he4⟩
            · cases hlk
            · exact bAddW_err_step hca.g4 hce.g4 hcap ha4 he4,
      hg5 := by
        cases lk with
        | l2 =>
          right; refine ⟨rfl, ?_⟩
          rcases hta.hg5 with ⟨hne, _⟩ | ⟨_, ha5⟩
          · exact absurd rfl hne
          · rcases hte.hg5 with ⟨hne, _⟩ | ⟨_, he5⟩
            · exact absurd rfl hne
            · exact bAddW_err_step hca.g5 hce.g5 hcap ha5 he5
        | wedge | cut | l0 | l1 =>
          left; refine ⟨(by intro h; cases h), ?_⟩
          rcases hta.hg5 with ⟨_, ha0⟩ | ⟨hlk, _⟩
          · rcases hte.hg5 with ⟨_, he0⟩ | ⟨hlk, _⟩
            · simp [ha0, he0]
            · exact False.elim (by cases hlk)
          · exact False.elim (by cases hlk),
      hg6 := by
        cases lk with
        | l2 =>
          right; refine ⟨rfl, ?_⟩
          rcases hta.hg6 with ⟨hne, _⟩ | ⟨_, ha6⟩
          · exact absurd rfl hne
          · rcases hte.hg6 with ⟨hne, _⟩ | ⟨_, he6⟩
            · exact absurd rfl hne
            · exact bAddW_err_step hca.g6 hce.g6 hcap ha6 he6
        | wedge | cut | l0 | l1 =>
          left; refine ⟨(by intro h; cases h), ?_⟩
          rcases hta.hg6 with ⟨_, ha0⟩ | ⟨hlk, _⟩
          · rcases hte.hg6 with ⟨_, he0⟩ | ⟨hlk, _⟩
            · simp [ha0, he0]
            · exact False.elim (by cases hlk)
          · exact False.elim (by cases hlk),
      hg7 := by
        cases lk with
        | l2 =>
          right; refine ⟨rfl, ?_⟩
          rcases hta.hg7 with ⟨hne, _⟩ | ⟨_, ha7⟩
          · exact absurd rfl hne
          · rcases hte.hg7 with ⟨hne, _⟩ | ⟨_, he7⟩
            · exact absurd rfl hne
            · exact bAddW_err_step hca.g7 hce.g7 hcap ha7 he7
        | wedge | cut | l0 | l1 =>
          left; refine ⟨(by intro h; cases h), ?_⟩
          rcases hta.hg7 with ⟨_, ha0⟩ | ⟨hlk, _⟩
          · rcases hte.hg7 with ⟨_, he0⟩ | ⟨hlk, _⟩
            · simp [ha0, he0]
            · exact False.elim (by cases hlk)
          · exact False.elim (by cases hlk),
      hH44 := fun hne s hs => by cases lk with | l0 => exact absurd rfl hne | _ => exact bAddW_err_step hca.h44 hce.h44 hcap (hta.hH44 hne s hs) (hte.hH44 hne s hs),
      hH24 := fun hne s hs => by cases lk with | l0 => exact absurd rfl hne | _ => exact bAddW_err_step hca.h24 hce.h24 hcap (hta.hH24 hne s hs) (hte.hH24 hne s hs),
      hH34 := fun hne s hs => by cases lk with | l0 => exact absurd rfl hne | _ => exact bAddW_err_step hca.h34 hce.h34 hcap (hta.hH34 hne s hs) (hte.hH34 hne s hs),
      hH03 := fun hne s hs => by cases lk with | l0 => exact absurd rfl hne | _ => exact bAddW_eq_step hca.h03 hce.h03 hcap (hta.hH03 hne s hs) (hte.hH03 hne s hs),
      hH12 := fun hne s hs => by cases lk with | l0 => exact absurd rfl hne | _ => exact bAddW_eq_step hca.h12 hce.h12 hcap (hta.hH12 hne s hs) (hte.hH12 hne s hs),
      hH04 := fun hne s hs => by cases lk with | l0 => exact absurd rfl hne | _ => exact bAddW_err_step hca.h04 hce.h04 hcap (hta.hH04 hne s hs) (hte.hH04 hne s hs),
      hH14 := fun hne s hs => by cases lk with | l0 => exact absurd rfl hne | _ => exact bAddW_err_step hca.h14 hce.h14 hcap (hta.hH14 hne s hs) (hte.hH14 hne s hs),
      hH77 := fun hlk s hs => by subst hlk; exact bAddW_err_step hca.h77 hce.h77 hcap (hta.hH77 rfl s hs) (hte.hH77 rfl s hs),
      hH57 := fun hlk s hs => by subst hlk; exact bAddW_err_step hca.h57 hce.h57 hcap (hta.hH57 rfl s hs) (hte.hH57 rfl s hs),
      hH67 := fun hlk s hs => by subst hlk; exact bAddW_err_step hca.h67 hce.h67 hcap (hta.hH67 rfl s hs) (hte.hH67 rfl s hs),
      hH06 := fun hlk s hs => by subst hlk; exact bAddW_eq_step hca.h06 hce.h06 hcap (hta.hH06 rfl s hs) (hte.hH06 rfl s hs),
      hH15 := fun hlk s hs => by subst hlk; exact bAddW_eq_step hca.h15 hce.h15 hcap (hta.hH15 rfl s hs) (hte.hH15 rfl s hs),
      hH07 := fun hlk s hs => by subst hlk; exact bAddW_err_step hca.h07 hce.h07 hcap (hta.hH07 rfl s hs) (hte.hH07 rfl s hs),
      hH17 := fun hlk s hs => by subst hlk; exact bAddW_err_step hca.h17 hce.h17 hcap (hta.hH17 rfl s hs) (hte.hH17 rfl s hs),
      hH26 := fun hlk s hs => by subst hlk; exact bAddW_eq_step hca.h26 hce.h26 hcap (hta.hH26 rfl s hs) (hte.hH26 rfl s hs),
      hH35 := fun hlk s hs => by subst hlk; exact bAddW_eq_step hca.h35 hce.h35 hcap (hta.hH35 rfl s hs) (hte.hH35 rfl s hs),
      hH27 := fun hlk s hs => by subst hlk; exact bAddW_err_step hca.h27 hce.h27 hcap (hta.hH27 rfl s hs) (hte.hH27 rfl s hs),
      hH37 := fun hlk s hs => by subst hlk; exact bAddW_err_step hca.h37 hce.h37 hcap (hta.hH37 rfl s hs) (hte.hH37 rfl s hs),
      hH45 := fun hlk s hs => by subst hlk; exact bAddW_err_step hca.h45 hce.h45 hcap (hta.hH45 rfl s hs) (hte.hH45 rfl s hs),
      hH46 := fun hlk s hs => by subst hlk; exact bAddW_err_step hca.h46 hce.h46 hcap (hta.hH46 rfl s hs) (hte.hH46 rfl s hs),
      hH47 := fun hlk s hs => by subst hlk; exact bAddW_err_step hca.h47 hce.h47 hcap (hta.hH47 rfl s hs) (hte.hH47 rfl s hs) },
    ⟨{ valLb := (hca.valLb.addW hce.valLb hcap).2,
       g0 := (hca.g0.addW hce.g0 hcap).2, g1 := (hca.g1.addW hce.g1 hcap).2,
       g2 := by cases lk <;> [exact (hca.g2.addW hce.g2 hcap).2; exact (hca.g2.addW hce.g2 hcap).2; exact hca.g2.mono hca_le; exact (hca.g2.addW hce.g2 hcap).2; exact (hca.g2.addW hce.g2 hcap).2],
       g3 := by cases lk <;> [exact (hca.g3.addW hce.g3 hcap).2; exact (hca.g3.addW hce.g3 hcap).2; exact hca.g3.mono hca_le; exact (hca.g3.addW hce.g3 hcap).2; exact (hca.g3.addW hce.g3 hcap).2],
       g4 := by cases lk <;> [exact (hca.g4.addW hce.g4 hcap).2; exact (hca.g4.addW hce.g4 hcap).2; exact hca.g4.mono hca_le; exact (hca.g4.addW hce.g4 hcap).2; exact (hca.g4.addW hce.g4 hcap).2],
       g5 := by cases lk <;> [exact hca.g5.mono hca_le; exact hca.g5.mono hca_le; exact hca.g5.mono hca_le; exact hca.g5.mono hca_le; exact (hca.g5.addW hce.g5 hcap).2],
       g6 := by cases lk <;> [exact hca.g6.mono hca_le; exact hca.g6.mono hca_le; exact hca.g6.mono hca_le; exact hca.g6.mono hca_le; exact (hca.g6.addW hce.g6 hcap).2],
       g7 := by cases lk <;> [exact hca.g7.mono hca_le; exact hca.g7.mono hca_le; exact hca.g7.mono hca_le; exact hca.g7.mono hca_le; exact (hca.g7.addW hce.g7 hcap).2],
       h44 := by cases lk <;> [exact (hca.h44.addW hce.h44 hcap).2; exact (hca.h44.addW hce.h44 hcap).2; exact hca.h44.mono hca_le; exact (hca.h44.addW hce.h44 hcap).2; exact (hca.h44.addW hce.h44 hcap).2],
       h24 := by cases lk <;> [exact (hca.h24.addW hce.h24 hcap).2; exact (hca.h24.addW hce.h24 hcap).2; exact hca.h24.mono hca_le; exact (hca.h24.addW hce.h24 hcap).2; exact (hca.h24.addW hce.h24 hcap).2],
       h34 := by cases lk <;> [exact (hca.h34.addW hce.h34 hcap).2; exact (hca.h34.addW hce.h34 hcap).2; exact hca.h34.mono hca_le; exact (hca.h34.addW hce.h34 hcap).2; exact (hca.h34.addW hce.h34 hcap).2],
       h03 := by cases lk <;> [exact (hca.h03.addW hce.h03 hcap).2; exact (hca.h03.addW hce.h03 hcap).2; exact hca.h03.mono hca_le; exact (hca.h03.addW hce.h03 hcap).2; exact (hca.h03.addW hce.h03 hcap).2],
       h12 := by cases lk <;> [exact (hca.h12.addW hce.h12 hcap).2; exact (hca.h12.addW hce.h12 hcap).2; exact hca.h12.mono hca_le; exact (hca.h12.addW hce.h12 hcap).2; exact (hca.h12.addW hce.h12 hcap).2],
       h04 := by cases lk <;> [exact (hca.h04.addW hce.h04 hcap).2; exact (hca.h04.addW hce.h04 hcap).2; exact hca.h04.mono hca_le; exact (hca.h04.addW hce.h04 hcap).2; exact (hca.h04.addW hce.h04 hcap).2],
       h14 := by cases lk <;> [exact (hca.h14.addW hce.h14 hcap).2; exact (hca.h14.addW hce.h14 hcap).2; exact hca.h14.mono hca_le; exact (hca.h14.addW hce.h14 hcap).2; exact (hca.h14.addW hce.h14 hcap).2],
       h77 := by cases lk <;> [exact hca.h77.mono hca_le; exact hca.h77.mono hca_le; exact hca.h77.mono hca_le; exact hca.h77.mono hca_le; exact (hca.h77.addW hce.h77 hcap).2],
       h57 := by cases lk <;> [exact hca.h57.mono hca_le; exact hca.h57.mono hca_le; exact hca.h57.mono hca_le; exact hca.h57.mono hca_le; exact (hca.h57.addW hce.h57 hcap).2],
       h67 := by cases lk <;> [exact hca.h67.mono hca_le; exact hca.h67.mono hca_le; exact hca.h67.mono hca_le; exact hca.h67.mono hca_le; exact (hca.h67.addW hce.h67 hcap).2],
       h06 := by cases lk <;> [exact hca.h06.mono hca_le; exact hca.h06.mono hca_le; exact hca.h06.mono hca_le; exact hca.h06.mono hca_le; exact (hca.h06.addW hce.h06 hcap).2],
       h15 := by cases lk <;> [exact hca.h15.mono hca_le; exact hca.h15.mono hca_le; exact hca.h15.mono hca_le; exact hca.h15.mono hca_le; exact (hca.h15.addW hce.h15 hcap).2],
       h07 := by cases lk <;> [exact hca.h07.mono hca_le; exact hca.h07.mono hca_le; exact hca.h07.mono hca_le; exact hca.h07.mono hca_le; exact (hca.h07.addW hce.h07 hcap).2],
       h17 := by cases lk <;> [exact hca.h17.mono hca_le; exact hca.h17.mono hca_le; exact hca.h17.mono hca_le; exact hca.h17.mono hca_le; exact (hca.h17.addW hce.h17 hcap).2],
       h26 := by cases lk <;> [exact hca.h26.mono hca_le; exact hca.h26.mono hca_le; exact hca.h26.mono hca_le; exact hca.h26.mono hca_le; exact (hca.h26.addW hce.h26 hcap).2],
       h35 := by cases lk <;> [exact hca.h35.mono hca_le; exact hca.h35.mono hca_le; exact hca.h35.mono hca_le; exact hca.h35.mono hca_le; exact (hca.h35.addW hce.h35 hcap).2],
       h27 := by cases lk <;> [exact hca.h27.mono hca_le; exact hca.h27.mono hca_le; exact hca.h27.mono hca_le; exact hca.h27.mono hca_le; exact (hca.h27.addW hce.h27 hcap).2],
       h37 := by cases lk <;> [exact hca.h37.mono hca_le; exact hca.h37.mono hca_le; exact hca.h37.mono hca_le; exact hca.h37.mono hca_le; exact (hca.h37.addW hce.h37 hcap).2],
       h45 := by cases lk <;> [exact hca.h45.mono hca_le; exact hca.h45.mono hca_le; exact hca.h45.mono hca_le; exact hca.h45.mono hca_le; exact (hca.h45.addW hce.h45 hcap).2],
       h46 := by cases lk <;> [exact hca.h46.mono hca_le; exact hca.h46.mono hca_le; exact hca.h46.mono hca_le; exact hca.h46.mono hca_le; exact (hca.h46.addW hce.h46 hcap).2],
       h47 := by cases lk <;> [exact hca.h47.mono hca_le; exact hca.h47.mono hca_le; exact hca.h47.mono hca_le; exact hca.h47.mono hca_le; exact (hca.h47.addW hce.h47 hcap).2] }⟩⟩

-- ============================================================================
-- Section 2B: Bilinear `cross2` Derivatives, Perturbations, and Half-Plane Stability
-- ============================================================================

private def bodyT (c : Param8D) : BodyId → ℂ
  | .d => 0 | .b3 => c.t3 | .b5 => c.t5 | .b7 => c.t7

private def bodyDT (δ : Fin 8 → ℝ) : BodyId → ℂ
  | .d => 0 | .b3 => ⟨δ 0, δ 1⟩ | .b5 => ⟨δ 2, δ 3⟩ | .b7 => ⟨δ 5, δ 6⟩

private noncomputable def bodyPhi (c : Param8D) : BodyId → ℝ
  | .b5 => c.phi5 | .b7 => c.phi7 | _ => 0

private def bodyDPhi (δ : Fin 8 → ℝ) : BodyId → ℝ
  | .b5 => δ 4 | .b7 => δ 7 | _ => 0

private def bodyEps : BodyId → Nat
  | .b5 | .b7 => EPS_ROT | _ => 0

private def bodyQn (b : BodyId) (qr : Nat) : Nat :=
  match b with | .d => 0 | _ => Nat.mul qr LIFT

private def bodyRd (P : Pose8) (b : BodyId) (qr : Nat) : Nat :=
  match b with
  | .b5 => Nat.add (ceilDivPos (Nat.mul (Nat.mul qr LIFT) P.hphi2) W_INT) EPS_ROT
  | .b7 => Nat.add (ceilDivPos (Nat.mul (Nat.mul qr LIFT) P.hphi3) W_INT) EPS_ROT
  | _ => 0

private def bodyRX (P : Pose8) (b : BodyId) (qr : Nat) : Nat :=
  match b with
  | .d => 0 | .b3 => P.hxy1 | .b5 => Nat.add P.hxy2 (bodyRd P .b5 qr) | .b7 => Nat.add P.hxy3 (bodyRd P .b7 qr)

private lemma cross2_approx_err {a a' b b' : ℂ} {na nb ea eb : ℝ}
    (hna : ‖a'‖ ≤ na) (hnb : ‖b'‖ ≤ nb) (hea : ‖a - a'‖ ≤ ea) (heb : ‖b - b'‖ ≤ eb) :
    |cross2 a b - cross2 a' b'| ≤ na * eb + nb * ea + ea * eb := by
  have hexp : cross2 a b - cross2 a' b' =
      cross2 a' (b - b') + cross2 (a - a') b' + cross2 (a - a') (b - b') := by
    simp only [cross2, Complex.sub_re, Complex.sub_im]; ring
  rw [hexp]
  have h1 : |cross2 a' (b - b')| ≤ na * eb :=
    le_trans (cross2_le_norm_mul _ _) (mul_le_mul hna heb (norm_nonneg _) (le_trans (norm_nonneg _) hna))
  have h2 : |cross2 (a - a') b'| ≤ nb * ea := by
    have := le_trans (cross2_le_norm_mul (a - a') b')
      (mul_le_mul hea hnb (norm_nonneg _) (le_trans (norm_nonneg _) hea))
    linarith
  have h3 : |cross2 (a - a') (b - b')| ≤ ea * eb :=
    le_trans (cross2_le_norm_mul _ _) (mul_le_mul hea heb (norm_nonneg _) (le_trans (norm_nonneg _) hea))
  have htri1 := abs_add_le (cross2 a' (b - b') + cross2 (a - a') b') (cross2 (a - a') (b - b'))
  have htri2 := abs_add_le (cross2 a' (b - b')) (cross2 (a - a') b')
  linarith

private lemma cross2_neg_left (a b : ℂ) : cross2 (-a) b = -cross2 a b := by
  simp only [cross2, Complex.neg_re, Complex.neg_im]; ring

private lemma cross2_neg_right (a b : ℂ) : cross2 a (-b) = -cross2 a b := by
  simp only [cross2, Complex.neg_re, Complex.neg_im]; ring

private lemma cross2_I_mul_both (a b : ℂ) : cross2 (Complex.I * a) (Complex.I * b) = cross2 a b := by
  simp only [cross2, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring

private lemma norm_unitVec_sub_le (α β : ℝ) : ‖unitVec α - unitVec β‖ ≤ |α - β| := by
  rw [norm_sub_unitVec]
  have hsin : ∀ x : ℝ, |Real.sin x| ≤ |x| := fun x => by
    have hlip : ∀ a b : ℝ, a ≤ b → |Real.sin b - Real.sin a| ≤ b - a := fun a b hab => by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hlt
          Real.continuous_sin.continuousOn (fun t _ => Real.hasDerivAt_sin t)
        have h1 : Real.sin b - Real.sin a = Real.cos c * (b - a) := by
          field_simp [ne_of_gt (sub_pos.mpr hlt)] at hc; linarith
        rw [h1, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
        nlinarith only [Real.abs_cos_le_one c, sub_pos.mpr hlt]
    by_cases hx : 0 ≤ x
    · simpa [Real.sin_zero, abs_of_nonneg hx] using hlip 0 x hx
    · have hle : x ≤ 0 := le_of_lt (lt_of_not_ge hx)
      have h := hlip x 0 hle
      simpa [Real.sin_zero, abs_of_neg (lt_of_not_ge hx)] using h
  have h1 := hsin ((α - β) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  linarith

private lemma unitVec_rot_step_err {φ dφ : ℝ} {q : ℂ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖unitVec (φ + s * dφ) * q - unitVec φ * q‖ ≤ |dφ| * ‖q‖ := by
  rw [← sub_mul, norm_mul]
  have h1 : ‖unitVec (φ + s * dφ) - unitVec φ‖ ≤ |s * dφ| := by
    have := norm_unitVec_sub_le (φ + s * dφ) φ
    simpa [add_sub_cancel_left] using this
  have h2 : |s * dφ| ≤ |dφ| := by
    rw [abs_mul, abs_of_nonneg hs.1]
    nlinarith only [hs.2, abs_nonneg dφ]
  exact mul_le_mul_of_nonneg_right (le_trans h1 h2) (norm_nonneg q)

private lemma hasDerivAt_unitVec_mul (φ dφ : ℝ) (q : ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => unitVec (φ + t * dφ) * q)
      (Complex.I * (dφ : ℂ) * (unitVec (φ + s * dφ) * q)) s := by
  have hlin : HasDerivAt (fun t : ℝ => ((φ + t * dφ : ℝ) : ℂ) * Complex.I) ((dφ : ℂ) * Complex.I) s := by
    have h1 : HasDerivAt (fun t : ℝ => φ + t * dφ) dφ s := by
      simpa using ((hasDerivAt_id s).mul_const dφ).const_add φ
    have h2 : HasDerivAt (fun t : ℝ => ((φ + t * dφ : ℝ) : ℂ)) (dφ : ℂ) s :=
      h1.ofReal_comp
    exact h2.mul_const Complex.I
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (((φ + t * dφ : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((φ + s * dφ : ℝ) : ℂ) * Complex.I) * ((dφ : ℂ) * Complex.I)) s :=
    HasDerivAt.cexp hlin
  have hmul := hexp.mul_const q
  have hring : Complex.exp (((φ + s * dφ : ℝ) : ℂ) * Complex.I) * ((dφ : ℂ) * Complex.I) * q =
      Complex.I * (dφ : ℂ) * (unitVec (φ + s * dφ) * q) := by unfold unitVec; ring
  rw [hring] at hmul
  exact hmul

private lemma hasDerivAt_cross2 {f g f' g' : ℝ → ℂ} {s : ℝ}
    (hf : HasDerivAt f (f' s) s) (hg : HasDerivAt g (g' s) s) :
    HasDerivAt (fun t => cross2 (f t) (g t)) (cross2 (f' s) (g s) + cross2 (f s) (g' s)) s := by
  have hfr : HasDerivAt (fun t => (f t).re) (f' s).re s := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf
  have hfi : HasDerivAt (fun t => (f t).im) (f' s).im s := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf
  have hgr : HasDerivAt (fun t => (g t).re) (g' s).re s := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hg
  have hgi : HasDerivAt (fun t => (g t).im) (g' s).im s := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hg
  have hsub := (hfr.mul hgi).sub (hfi.mul hgr)
  have heq_d : (f' s).re * (g s).im + (f s).re * (g' s).im - ((f' s).im * (g s).re + (f s).im * (g' s).re) =
      cross2 (f' s) (g s) + cross2 (f s) (g' s) := by simp only [cross2]; ring
  rw [heq_d] at hsub
  exact hsub

private lemma cross2_bilinear_derivs
    (t1 dt1 q1 t2 dt2 q2 : ℂ) (φ1 dφ1 φ2 dφ2 : ℝ) :
    let X : ℝ → ℂ := fun s => t1 + (s : ℂ) * dt1 + unitVec (φ1 + s * dφ1) * q1
    let Y : ℝ → ℂ := fun s => t2 + (s : ℂ) * dt2 + unitVec (φ2 + s * dφ2) * q2
    let X' : ℝ → ℂ := fun s => dt1 + Complex.I * (dφ1 : ℂ) * (unitVec (φ1 + s * dφ1) * q1)
    let Y' : ℝ → ℂ := fun s => dt2 + Complex.I * (dφ2 : ℂ) * (unitVec (φ2 + s * dφ2) * q2)
    let X'' : ℝ → ℂ := fun s => -(((dφ1 ^ 2 : ℝ) : ℂ)) * (unitVec (φ1 + s * dφ1) * q1)
    let Y'' : ℝ → ℂ := fun s => -(((dφ2 ^ 2 : ℝ) : ℂ)) * (unitVec (φ2 + s * dφ2) * q2)
    (∀ s, HasDerivAt (fun s => cross2 (X s) (Y s)) (cross2 (X' s) (Y s) + cross2 (X s) (Y' s)) s) ∧
    (∀ s, HasDerivAt (fun s => cross2 (X' s) (Y s) + cross2 (X s) (Y' s))
      (cross2 (X'' s) (Y s) + 2 * cross2 (X' s) (Y' s) + cross2 (X s) (Y'' s)) s) := by
  intro X Y X' Y' X'' Y''
  have hXd : ∀ s, HasDerivAt X (X' s) s := fun s => by
    have h1 : HasDerivAt (fun t : ℝ => t1 + (t : ℂ) * dt1) dt1 s := by
      have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := (hasDerivAt_id s).ofReal_comp
      simpa using (hof.mul_const dt1).const_add t1
    exact h1.add (hasDerivAt_unitVec_mul φ1 dφ1 q1 s)
  have hYd : ∀ s, HasDerivAt Y (Y' s) s := fun s => by
    have h1 : HasDerivAt (fun t : ℝ => t2 + (t : ℂ) * dt2) dt2 s := by
      have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := (hasDerivAt_id s).ofReal_comp
      simpa using (hof.mul_const dt2).const_add t2
    exact h1.add (hasDerivAt_unitVec_mul φ2 dφ2 q2 s)
  have hX'd : ∀ s, HasDerivAt X' (X'' s) s := fun s => by
    have h1 := ((hasDerivAt_unitVec_mul φ1 dφ1 q1 s).const_mul (Complex.I * (dφ1 : ℂ))).const_add dt1
    have hring : Complex.I * (dφ1 : ℂ) * (Complex.I * (dφ1 : ℂ) * (unitVec (φ1 + s * dφ1) * q1)) = X'' s := by
      simp only [X'', Complex.ofReal_pow]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc Complex.I * (dφ1 : ℂ) * (Complex.I * (dφ1 : ℂ) * (unitVec (φ1 + s * dφ1) * q1))
          = (Complex.I * Complex.I) * ((dφ1 : ℂ) ^ 2) * (unitVec (φ1 + s * dφ1) * q1) := by ring
        _ = -((dφ1 : ℂ) ^ 2) * (unitVec (φ1 + s * dφ1) * q1) := by rw [hI2]; ring
    rw [hring] at h1; exact h1
  have hY'd : ∀ s, HasDerivAt Y' (Y'' s) s := fun s => by
    have h1 := ((hasDerivAt_unitVec_mul φ2 dφ2 q2 s).const_mul (Complex.I * (dφ2 : ℂ))).const_add dt2
    have hring : Complex.I * (dφ2 : ℂ) * (Complex.I * (dφ2 : ℂ) * (unitVec (φ2 + s * dφ2) * q2)) = Y'' s := by
      simp only [Y'', Complex.ofReal_pow]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc Complex.I * (dφ2 : ℂ) * (Complex.I * (dφ2 : ℂ) * (unitVec (φ2 + s * dφ2) * q2))
          = (Complex.I * Complex.I) * ((dφ2 : ℂ) ^ 2) * (unitVec (φ2 + s * dφ2) * q2) := by ring
        _ = -((dφ2 : ℂ) ^ 2) * (unitVec (φ2 + s * dφ2) * q2) := by rw [hI2]; ring
    rw [hring] at h1; exact h1
  refine ⟨fun s => hasDerivAt_cross2 (hXd s) (hYd s), fun s => ?_⟩
  have hA := hasDerivAt_cross2 (hX'd s) (hYd s)
  have hB := hasDerivAt_cross2 (hXd s) (hY'd s)
  convert hA.add hB using 1
  ring

private lemma hpInt_eq_hpProp_of_margin {Xx Xy : SInt} {z : ℂ} {eps : Nat}
    (hre : |Xx.toReal / (W_INT : ℝ) - z.re| ≤ (eps : ℝ) / (W_INT : ℝ))
    (him : |Xy.toReal / (W_INT : ℝ) - z.im| ≤ (eps : ℝ) / (W_INT : ℝ))
    (hguard : eps = 0 ∨ eps < Xy.mag) :
    hpInt Xx Xy = true ↔ hpProp z := by
  have hW_pos : (0 : ℝ) < (W_INT : ℝ) := by unfold W_INT; norm_num
  rcases hguard with rfl | hgt
  · simp only [Nat.cast_zero, zero_div, abs_nonpos_iff, sub_eq_zero] at hre him
    have hz : z = ⟨Xx.toReal / (W_INT : ℝ), Xy.toReal / (W_INT : ℝ)⟩ :=
      Complex.ext hre.symm him.symm
    rw [hz]; exact hpInt_iff_hpProp hW_pos
  · have hmag_gt : (eps : ℝ) / (W_INT : ℝ) < |Xy.toReal / (W_INT : ℝ)| := by
      rw [abs_div, SInt.abs_toReal, abs_of_pos hW_pos]
      exact div_lt_div_of_pos_right (by exact_mod_cast hgt) hW_pos
    rw [hpInt_iff, hpProp]
    cases hyn : Xy.neg with
    | false =>
      have hy_pos : 0 < Xy.toReal / (W_INT : ℝ) := by
        have hm_pos : 0 < Xy.mag := by omega
        have h1 : 0 < Xy.toReal := by
          simp only [SInt.toReal, SInt.toInt, hyn, Bool.false_eq_true, ↓reduceIte]
          exact_mod_cast hm_pos
        exact div_pos h1 hW_pos
      have hy_int : 0 < Xy.toInt := by
        simp only [SInt.toInt, hyn, Bool.false_eq_true, ↓reduceIte]; omega
      have hzim : 0 < z.im := by
        rw [abs_of_pos hy_pos] at hmag_gt
        have := (abs_le.mp him).2
        linarith
      simp [hy_int, hzim]
    | true =>
      have hy_neg : Xy.toReal / (W_INT : ℝ) < 0 := by
        have hm_pos : 0 < Xy.mag := by omega
        have h1 : Xy.toReal < 0 := by
          simp only [SInt.toReal, SInt.toInt, hyn, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
          have : (0 : ℝ) < (Xy.mag : ℝ) := by exact_mod_cast hm_pos
          linarith
        exact div_neg_of_neg_of_pos h1 hW_pos
      have hy_int : Xy.toInt < 0 := by
        simp only [SInt.toInt, hyn, ↓reduceIte]; omega
      have hzim : z.im < 0 := by
        rw [abs_of_neg hy_neg] at hmag_gt
        have := (abs_le.mp him).1
        linarith
      constructor
      · rintro (h | ⟨h0, _⟩) <;> omega
      · rintro (h | ⟨h0, _⟩) <;> linarith

private lemma rotVec_mag_le {P : Pose8} {c : Param8D} {δ : Fin 8 → ℝ} (hP : PoseBounds P c δ)
    (b : BodyId) (vx vy : SInt)
    (hv : ‖(⟨vx.toReal / (S_INT : ℝ), vy.toReal / (S_INT : ℝ)⟩ : ℂ)‖ ≤ 1) :
    (rotVec P b vx vy).1.mag ≤ 2 * W_INT ∧ (rotVec P b vx vy).2.mag ≤ 2 * W_INT := by
  have hW_pos : (0 : ℝ) < (W_INT : ℝ) := by unfold W_INT; norm_num
  have hE : (EPS_ROT : ℝ) = 5 := by unfold EPS_ROT; norm_num
  have hW_val : W_INT = 67108864 := rfl
  have hrot := rotVec_approx hP b vx vy hv
  set v : ℂ := ⟨vx.toReal / (S_INT : ℝ), vy.toReal / (S_INT : ℝ)⟩
  set u : ℂ := unitVec (bodyPhi c b) * v
  have hnorm_u : ‖u‖ ≤ 1 := by rw [norm_mul, norm_unitVec, one_mul]; exact hv
  have hre_u : |u.re| ≤ 1 := le_trans (Complex.abs_re_le_norm _) hnorm_u
  have him_u : |u.im| ≤ 1 := le_trans (Complex.abs_im_le_norm _) hnorm_u
  have heps_le : (bodyEps b : ℝ) / (W_INT : ℝ) ≤ 1 := by
    cases b <;> simp only [bodyEps, Nat.cast_zero, zero_div, zero_le_one, hE]
    all_goals (rw [div_le_one hW_pos]; rw [hW_val]; norm_num)
  have hrot1 : |(rotVec P b vx vy).1.toReal / (W_INT : ℝ) - u.re| ≤ (bodyEps b : ℝ) / (W_INT : ℝ) := by
    cases b <;> exact hrot.1
  have hrot2 : |(rotVec P b vx vy).2.toReal / (W_INT : ℝ) - u.im| ≤ (bodyEps b : ℝ) / (W_INT : ℝ) := by
    cases b <;> exact hrot.2.1
  constructor
  · have h1 : |(rotVec P b vx vy).1.toReal / (W_INT : ℝ)| ≤ 2 := by
      have htri := abs_add_le ((rotVec P b vx vy).1.toReal / (W_INT : ℝ) - u.re) u.re
      simp only [sub_add_cancel] at htri; linarith
    rw [abs_div, SInt.abs_toReal, abs_of_pos hW_pos, div_le_iff₀ hW_pos] at h1
    exact_mod_cast h1
  · have h1 : |(rotVec P b vx vy).2.toReal / (W_INT : ℝ)| ≤ 2 := by
      have htri := abs_add_le ((rotVec P b vx vy).2.toReal / (W_INT : ℝ) - u.im) u.im
      simp only [sub_add_cancel] at htri; linarith
    rw [abs_div, SInt.abs_toReal, abs_of_pos hW_pos, div_le_iff₀ hW_pos] at h1
    exact_mod_cast h1

private lemma bodyPt_chord_norm_le_one {b : BodyId} (hb : b ≠ .d) {i j : Nat}
    (hi : i < bodyLen b) (hj : j < bodyLen b) :
    ‖bodyPt b i - bodyPt b j‖ ≤ 1 := by
  cases b with
  | d => exact absurd rfl hb
  | b3 =>
    have h1 := bodyPt_mem_reuleaux3 hi
    have h2 := bodyPt_mem_reuleaux3 hj
    have hd := hasUnitDiameter_reuleaux (m := 1) (by omega) _ h1 _ h2
    simpa [dist_eq_norm] using hd
  | b5 =>
    have h1 := bodyPt_mem_reuleaux5 hi
    have h2 := bodyPt_mem_reuleaux5 hj
    have hd := hasUnitDiameter_reuleaux (m := 2) (by omega) _ h1 _ h2
    simpa [dist_eq_norm] using hd
  | b7 =>
    have h1 := bodyPt_mem_reuleaux7 hi
    have h2 := bodyPt_mem_reuleaux7 hj
    have hd := hasUnitDiameter_reuleaux (m := 3) (by omega) _ h1 _ h2
    simpa [dist_eq_norm] using hd

private lemma bodyPt_sub_eq_sSub (b : BodyId) (i j : Nat) :
    bodyPt b i - bodyPt b j =
      ⟨(sSub (bodyGet b i).qx (bodyGet b j).qx).toReal / (S_INT : ℝ),
       (sSub (bodyGet b i).qy (bodyGet b j).qy).toReal / (S_INT : ℝ)⟩ := by
  apply Complex.ext <;>
    simp [bodyPt, ptComplex, SInt.toReal_sSub, sub_div]

private lemma posePt8_affine (c : Param8D) (δ : Fin 8 → ℝ) (b : BodyId) (idx : Nat) (s : ℝ) :
    posePt8 c δ s b idx =
      bodyT c b + (s : ℂ) * bodyDT δ b + unitVec (bodyPhi c b + s * bodyDPhi δ b) * bodyPt b idx := by
  cases b <;> simp [posePt8, bodyT, bodyDT, bodyPhi, bodyDPhi, unitVec_zero]

/-- Bundled geometric and magnitude invariants for one vertex `bodyGet b idx` evaluated via `rotVec` + `addTrans`. -/
private structure PointApprox (P : Pose8) (c : Param8D) (δ : Fin 8 → ℝ) (b : BodyId) (idx : Nat) : Prop where
  re_err :
    let p := bodyGet b idx
    let (rqx, rqy) := rotVec P b p.qx p.qy
    let (Xx, _) := addTrans P b rqx rqy
    |Xx.toReal / (W_INT : ℝ) - (posePt8 c δ 0 b idx).re| ≤ (bodyEps b : ℝ) / (W_INT : ℝ)
  im_err :
    let p := bodyGet b idx
    let (rqx, rqy) := rotVec P b p.qx p.qy
    let (_, Xy) := addTrans P b rqx rqy
    |Xy.toReal / (W_INT : ℝ) - (posePt8 c δ 0 b idx).im| ≤ (bodyEps b : ℝ) / (W_INT : ℝ)
  pt0_err :
    let p := bodyGet b idx
    let (rqx, rqy) := rotVec P b p.qx p.qy
    let (Xx, Xy) := addTrans P b rqx rqy
    ‖posePt8 c δ 0 b idx - (⟨Xx.toReal / (W_INT : ℝ), Xy.toReal / (W_INT : ℝ)⟩ : ℂ)‖ ≤ (bodyEps b : ℝ) / (W_INT : ℝ)
  rq0_err :
    let p := bodyGet b idx
    let (rqx, rqy) := rotVec P b p.qx p.qy
    ‖unitVec (bodyPhi c b) * bodyPt b idx - (⟨rqx.toReal / (W_INT : ℝ), rqy.toReal / (W_INT : ℝ)⟩ : ℂ)‖ ≤
      (bodyEps b : ℝ) / (W_INT : ℝ)
  X_norm :
    let p := bodyGet b idx
    let (rqx, rqy) := rotVec P b p.qx p.qy
    let (Xx, Xy) := addTrans P b rqx rqy
    ‖(⟨Xx.toReal / (W_INT : ℝ), Xy.toReal / (W_INT : ℝ)⟩ : ℂ)‖ ≤ (normUb Xx.mag Xy.mag : ℝ) / (W_INT : ℝ)
  X_mag_x : (addTrans P b (rotVec P b (bodyGet b idx).qx (bodyGet b idx).qy).1
              (rotVec P b (bodyGet b idx).qx (bodyGet b idx).qy).2).1.mag ≤ 3 * W_INT
  X_mag_y : (addTrans P b (rotVec P b (bodyGet b idx).qx (bodyGet b idx).qy).1
              (rotVec P b (bodyGet b idx).qx (bodyGet b idx).qy).2).2.mag ≤ 3 * W_INT
  rq_mag_x : (rotVec P b (bodyGet b idx).qx (bodyGet b idx).qy).1.mag ≤ 2 * W_INT
  rq_mag_y : (rotVec P b (bodyGet b idx).qx (bodyGet b idx).qy).2.mag ≤ 2 * W_INT
  seg_err :
    let p := bodyGet b idx
    let (rqx, rqy) := rotVec P b p.qx p.qy
    let (Xx, Xy) := addTrans P b rqx rqy
    ∀ s ∈ Icc (0 : ℝ) 1,
      ‖posePt8 c δ s b idx - (⟨Xx.toReal / (W_INT : ℝ), Xy.toReal / (W_INT : ℝ)⟩ : ℂ)‖ ≤
        (bodyRX P b p.qr : ℝ) / (W_INT : ℝ)
  rot_seg_err :
    let p := bodyGet b idx
    let (rqx, rqy) := rotVec P b p.qx p.qy
    ∀ s ∈ Icc (0 : ℝ) 1,
      ‖unitVec (bodyPhi c b + s * bodyDPhi δ b) * bodyPt b idx -
        (⟨rqx.toReal / (W_INT : ℝ), rqy.toReal / (W_INT : ℝ)⟩ : ℂ)‖ ≤ (bodyRd P b p.qr : ℝ) / (W_INT : ℝ)
  rq_norm : b ≠ .d →
    let p := bodyGet b idx
    let (rqx, rqy) := rotVec P b p.qx p.qy
    ‖(⟨rqx.toReal / (W_INT : ℝ), rqy.toReal / (W_INT : ℝ)⟩ : ℂ)‖ ≤
      ((Nat.add (bodyQn b p.qr) EPS_ROT : Nat) : ℝ) / (W_INT : ℝ)

private lemma mkPointApprox {P : Pose8} {c : Param8D} {δ : Fin 8 → ℝ}
    (hP : PoseBounds P c δ) (b : BodyId) {idx : Nat} (hidx : idx < bodyLen b) :
    PointApprox P c δ b idx := by
  have hW_pos : (0 : ℝ) < (W_INT : ℝ) := by unfold W_INT; norm_num
  have hW_nat : 0 < W_INT := by unfold W_INT; norm_num
  have hW_eq : (W_INT : ℝ) = (LIFT : ℝ) * (S_INT : ℝ) := by unfold W_INT LIFT S_INT; norm_num
  have hL_ne : (LIFT : ℝ) ≠ 0 := by unfold LIFT; norm_num
  set p := bodyGet b idx
  have hp1 : ‖(⟨p.qx.toReal / (S_INT : ℝ), p.qy.toReal / (S_INT : ℝ)⟩ : ℂ)‖ ≤ 1 := by
    simpa [bodyPt, ptComplex, p] using bodyPt_norm_le_one b hidx
  have hrot := rotVec_approx hP b p.qx p.qy hp1
  have hrmag := rotVec_mag_le hP b p.qx p.qy hp1
  have hqr : ‖bodyPt b idx‖ ≤ ((Nat.mul p.qr LIFT : Nat) : ℝ) / (W_INT : ℝ) := by
    have h1 := bodyPt_norm_le_qr b hidx
    rw [natMul_eq, Nat.cast_mul, hW_eq]
    have : ((p.qr : ℝ) * (LIFT : ℝ)) / ((LIFT : ℝ) * (S_INT : ℝ)) = (p.qr : ℝ) / (S_INT : ℝ) := by
      field_simp [hL_ne]
    rw [this]; exact h1
  set rqx := (rotVec P b p.qx p.qy).1
  set rqy := (rotVec P b p.qx p.qy).2
  set Xx := (addTrans P b rqx rqy).1
  set Xy := (addTrans P b rqx rqy).2
  set rqApp : ℂ := ⟨rqx.toReal / (W_INT : ℝ), rqy.toReal / (W_INT : ℝ)⟩
  set Xapp : ℂ := ⟨Xx.toReal / (W_INT : ℝ), Xy.toReal / (W_INT : ℝ)⟩
  have hXnorm : ‖Xapp‖ ≤ (normUb Xx.mag Xy.mag : ℝ) / (W_INT : ℝ) := by
    have h1 : ‖((W_INT : ℝ) : ℂ) * Xapp‖ ≤ (normUb Xx.mag Xy.mag : ℝ) := by
      apply norm_le_normUb
      · simp [Xapp, mul_div_cancel₀ _ (ne_of_gt hW_pos), SInt.abs_toReal]
      · simp [Xapp, mul_div_cancel₀ _ (ne_of_gt hW_pos), SInt.abs_toReal]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hW_pos)] at h1
    exact (le_div_iff₀' hW_pos).mpr h1
  have hsAdd_mag : ∀ a b : SInt, (sAdd a b).mag ≤ a.mag + b.mag := by
    intro a b
    have h1 : ((sAdd a b).mag : ℤ) = |(sAdd a b).toInt| := by
      cases sAdd a b with | mk neg mag => cases neg <;> simp [SInt.toInt]
    have h2 : |a.toInt| = (a.mag : ℤ) := by cases a with | mk neg mag => cases neg <;> simp [SInt.toInt]
    have h3 : |b.toInt| = (b.mag : ℤ) := by cases b with | mk neg mag => cases neg <;> simp [SInt.toInt]
    rw [SInt.toInt_sAdd] at h1
    have htri := abs_add_le a.toInt b.toInt
    omega
  have hXeq : Xapp = bodyT c b + rqApp := by
    cases b with
    | d => apply Complex.ext <;> simp [Xapp, rqApp, Xx, Xy, addTrans, bodyT]
    | b3 =>
      apply Complex.ext <;>
        simp [Xapp, rqApp, Xx, Xy, addTrans, bodyT, SInt.toReal_sAdd, add_div, hP.tx1_eq, hP.ty1_eq, Param8D.t3]
    | b5 =>
      apply Complex.ext <;>
        simp [Xapp, rqApp, Xx, Xy, addTrans, bodyT, SInt.toReal_sAdd, add_div, hP.tx2_eq, hP.ty2_eq, Param8D.t5]
    | b7 =>
      apply Complex.ext <;>
        simp [Xapp, rqApp, Xx, Xy, addTrans, bodyT, SInt.toReal_sAdd, add_div, hP.tx3_eq, hP.ty3_eq, Param8D.t7]
  have hpt0_diff : posePt8 c δ 0 b idx - Xapp = unitVec (bodyPhi c b) * bodyPt b idx - rqApp := by
    rw [posePt8_affine, hXeq]; simp
  have hrq0_err : ‖unitVec (bodyPhi c b) * bodyPt b idx - rqApp‖ ≤ (bodyEps b : ℝ) / (W_INT : ℝ) := by
    rw [norm_sub_rev]
    cases b <;> simpa [rotVec, bodyPt, ptComplex, p, rqApp, rqx, rqy, bodyPhi, bodyEps] using hrot.2.2
  have hrot_seg : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖unitVec (bodyPhi c b + s * bodyDPhi δ b) * bodyPt b idx - rqApp‖ ≤
        (bodyRd P b p.qr : ℝ) / (W_INT : ℝ) := by
    intro s hs
    have htri : ∀ φ dφ : ℝ,
        ‖unitVec (φ + s * dφ) * bodyPt b idx - rqApp‖ ≤
        ‖unitVec (φ + s * dφ) * bodyPt b idx - unitVec φ * bodyPt b idx‖ +
        ‖unitVec φ * bodyPt b idx - rqApp‖ := fun φ dφ => by
      simpa [sub_add_sub_cancel] using norm_add_le
        (unitVec (φ + s * dφ) * bodyPt b idx - unitVec φ * bodyPt b idx)
        (unitVec φ * bodyPt b idx - rqApp)
    cases b with
    | d | b3 =>
      simpa [bodyPhi, bodyDPhi, bodyRd, bodyEps] using hrq0_err
    | b5 =>
      have hstep1 := htri c.phi5 (δ 4)
      have hstep2 : ‖unitVec (c.phi5 + s * δ 4) * bodyPt .b5 idx - unitVec c.phi5 * bodyPt .b5 idx‖ ≤
          ((ceilDivPos (Nat.mul (Nat.mul p.qr LIFT) P.hphi2) W_INT : Nat) : ℝ) / (W_INT : ℝ) := by
        have h1 := unitVec_rot_step_err (φ := c.phi5) (dφ := δ 4) (q := bodyPt .b5 idx) hs
        have h2 : |δ 4| * ‖bodyPt .b5 idx‖ ≤
            ((P.hphi2 : ℝ) / (W_INT : ℝ)) * (((Nat.mul p.qr LIFT : Nat) : ℝ) / (W_INT : ℝ)) :=
          mul_le_mul (by rw [← hP.h4_eq]; exact hP.d4_le) hqr (norm_nonneg _) (by positivity)
        have h3 : ((P.hphi2 : ℝ) / (W_INT : ℝ)) * (((Nat.mul p.qr LIFT : Nat) : ℝ) / (W_INT : ℝ)) =
            (((Nat.mul (Nat.mul p.qr LIFT) P.hphi2 : Nat) : ℝ) / (W_INT : ℝ)) / (W_INT : ℝ) := by
          simp only [natMul_eq, Nat.cast_mul]; ring
        have h4 := ceilDivPos_ge (a := Nat.mul (Nat.mul p.qr LIFT) P.hphi2) hW_nat
        exact le_trans h1 (le_trans h2 (by rw [h3]; exact div_le_div_of_nonneg_right h4 (le_of_lt hW_pos)))
      simp only [bodyPhi, bodyDPhi, bodyRd, bodyEps] at hrq0_err ⊢
      rw [natAdd_eq, Nat.cast_add, add_div]
      linarith [hstep1, hstep2, hrq0_err]
    | b7 =>
      have hstep1 := htri c.phi7 (δ 7)
      have hstep2 : ‖unitVec (c.phi7 + s * δ 7) * bodyPt .b7 idx - unitVec c.phi7 * bodyPt .b7 idx‖ ≤
          ((ceilDivPos (Nat.mul (Nat.mul p.qr LIFT) P.hphi3) W_INT : Nat) : ℝ) / (W_INT : ℝ) := by
        have h1 := unitVec_rot_step_err (φ := c.phi7) (dφ := δ 7) (q := bodyPt .b7 idx) hs
        have h2 : |δ 7| * ‖bodyPt .b7 idx‖ ≤
            ((P.hphi3 : ℝ) / (W_INT : ℝ)) * (((Nat.mul p.qr LIFT : Nat) : ℝ) / (W_INT : ℝ)) :=
          mul_le_mul (by rw [← hP.h7_eq]; exact hP.d7_le) hqr (norm_nonneg _) (by positivity)
        have h3 : ((P.hphi3 : ℝ) / (W_INT : ℝ)) * (((Nat.mul p.qr LIFT : Nat) : ℝ) / (W_INT : ℝ)) =
            (((Nat.mul (Nat.mul p.qr LIFT) P.hphi3 : Nat) : ℝ) / (W_INT : ℝ)) / (W_INT : ℝ) := by
          simp only [natMul_eq, Nat.cast_mul]; ring
        have h4 := ceilDivPos_ge (a := Nat.mul (Nat.mul p.qr LIFT) P.hphi3) hW_nat
        exact le_trans h1 (le_trans h2 (by rw [h3]; exact div_le_div_of_nonneg_right h4 (le_of_lt hW_pos)))
      simp only [bodyPhi, bodyDPhi, bodyRd, bodyEps] at hrq0_err ⊢
      rw [natAdd_eq, Nat.cast_add, add_div]
      linarith [hstep1, hstep2, hrq0_err]
  refine
    { re_err := by
        dsimp only
        have h1 : Xx.toReal / (W_INT : ℝ) - (posePt8 c δ 0 b idx).re = -(posePt8 c δ 0 b idx - Xapp).re := by
          simp [Xapp]
        rw [h1, abs_neg, hpt0_diff]
        exact le_trans (Complex.abs_re_le_norm _) hrq0_err,
      im_err := by
        dsimp only
        have h1 : Xy.toReal / (W_INT : ℝ) - (posePt8 c δ 0 b idx).im = -(posePt8 c δ 0 b idx - Xapp).im := by
          simp [Xapp]
        rw [h1, abs_neg, hpt0_diff]
        exact le_trans (Complex.abs_im_le_norm _) hrq0_err,
      pt0_err := by dsimp only; rw [hpt0_diff]; exact hrq0_err,
      rq0_err := hrq0_err,
      X_norm := hXnorm,
      X_mag_x := by
        cases b with
        | d => exact le_trans hrmag.1 (by omega)
        | b3 => exact le_trans (hsAdd_mag P.tx1 rqx) (by have := hP.tx1_mag; omega)
        | b5 => exact le_trans (hsAdd_mag P.tx2 rqx) (by have := hP.tx2_mag; omega)
        | b7 => exact le_trans (hsAdd_mag P.tx3 rqx) (by have := hP.tx3_mag; omega),
      X_mag_y := by
        cases b with
        | d => exact le_trans hrmag.2 (by omega)
        | b3 => exact le_trans (hsAdd_mag P.ty1 rqy) (by have := hP.ty1_mag; omega)
        | b5 => exact le_trans (hsAdd_mag P.ty2 rqy) (by have := hP.ty2_mag; omega)
        | b7 => exact le_trans (hsAdd_mag P.ty3 rqy) (by have := hP.ty3_mag; omega),
      rq_mag_x := hrmag.1,
      rq_mag_y := hrmag.2,
      seg_err := fun s hs => by
        change ‖posePt8 c δ s b idx - Xapp‖ ≤ _
        have hdiff : posePt8 c δ s b idx - Xapp =
            (s : ℂ) * bodyDT δ b + (unitVec (bodyPhi c b + s * bodyDPhi δ b) * bodyPt b idx - rqApp) := by
          rw [posePt8_affine, hXeq]; ring
        rw [hdiff]
        have htri := norm_add_le ((s : ℂ) * bodyDT δ b)
          (unitVec (bodyPhi c b + s * bodyDPhi δ b) * bodyPt b idx - rqApp)
        have hsn : ∀ z : ℂ, ‖(s : ℂ) * z‖ ≤ ‖z‖ := fun z => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
          nlinarith only [hs.2, norm_nonneg z]
        have hrot_s := hrot_seg s hs
        cases b with
        | d => simpa [bodyDT, bodyRX, bodyRd] using hrot_s
        | b3 =>
          have h1 := hsn ⟨δ 0, δ 1⟩
          have h2 := hP.hxy1_ge
          have h3 : ‖unitVec (0 + s * 0) * bodyPt .b3 idx - rqApp‖ ≤ 0 := by
            simpa [bodyPhi, bodyDPhi, bodyRd] using hrot_s
          simp only [bodyDT, bodyRX, bodyPhi, bodyDPhi] at htri ⊢
          linarith
        | b5 =>
          have h1 := hsn ⟨δ 2, δ 3⟩
          have h2 := hP.hxy2_ge
          simp only [bodyDT, bodyRX, natAdd_eq, Nat.cast_add, add_div] at htri ⊢
          linarith
        | b7 =>
          have h1 := hsn ⟨δ 5, δ 6⟩
          have h2 := hP.hxy3_ge
          simp only [bodyDT, bodyRX, natAdd_eq, Nat.cast_add, add_div] at htri ⊢
          linarith,
      rot_seg_err := hrot_seg,
      rq_norm := fun hne => by
        dsimp only
        have htri : ‖rqApp‖ ≤ ‖unitVec (bodyPhi c b) * bodyPt b idx - rqApp‖ + ‖unitVec (bodyPhi c b) * bodyPt b idx‖ := by
          have := norm_add_le (rqApp - unitVec (bodyPhi c b) * bodyPt b idx) (unitVec (bodyPhi c b) * bodyPt b idx)
          rw [sub_add_cancel, norm_sub_rev] at this; exact this
        rw [norm_mul, norm_unitVec, one_mul] at htri
        have hE_nn : (0 : ℝ) ≤ (EPS_ROT : ℝ) := Nat.cast_nonneg _
        cases b with
        | d => exact absurd rfl hne
        | b3 =>
          have h0 : ‖unitVec 0 * bodyPt .b3 idx - rqApp‖ ≤ 0 := by simpa [bodyPhi, bodyEps] using hrq0_err
          simp only [bodyQn, bodyPhi, natAdd_eq, Nat.cast_add, add_div] at htri ⊢
          change ‖rqApp‖ ≤ _
          have hqr' : ‖bodyPt .b3 idx‖ ≤ ((bodyGet .b3 idx).qr.mul LIFT : ℝ) / (W_INT : ℝ) := hqr
          linarith [div_nonneg hE_nn (le_of_lt hW_pos), hqr']
        | b5 =>
          simp only [bodyQn, bodyPhi, bodyEps, natAdd_eq, Nat.cast_add, add_div] at hrq0_err htri ⊢
          change ‖rqApp‖ ≤ _
          have hqr' : ‖bodyPt .b5 idx‖ ≤ ((bodyGet .b5 idx).qr.mul LIFT : ℝ) / (W_INT : ℝ) := hqr
          linarith [hqr']
        | b7 =>
          simp only [bodyQn, bodyPhi, bodyEps, natAdd_eq, Nat.cast_add, add_div] at hrq0_err htri ⊢
          change ‖rqApp‖ ≤ _
          have hqr' : ‖bodyPt .b7 idx‖ ≤ ((bodyGet .b7 idx).qr.mul LIFT : ℝ) / (W_INT : ℝ) := hqr
          linarith [hqr'] }

end

-- ============================================================================
-- Section 3: Tight `prefDiff` Cap, `addSameBodyChord_sound`, `crossBridge_sound`
-- ============================================================================

private def checkPrefLe (b : BodyId) (i : Nat) : Bool :=
  Nat.ble (bodyGet b i).pref (bodyTotalPref b)

private lemma ok_prefLe_d  : checkBin (checkPrefLe .d)  lenD  0 9 = true := rfl
private lemma ok_prefLe_b3 : checkBin (checkPrefLe .b3) lenB3 0 9 = true := rfl
private lemma ok_prefLe_b5 : checkBin (checkPrefLe .b5) lenB5 0 9 = true := rfl
private lemma ok_prefLe_b7 : checkBin (checkPrefLe .b7) lenB7 0 9 = true := rfl

private lemma bodyGet_pref_le_total (b : BodyId) {i : Nat} (hi : i < bodyLen b) :
    (bodyGet b i).pref ≤ bodyTotalPref b := by
  have h512 : bodyLen b ≤ 512 := bodyLen_le_512 b
  have hcheck : checkPrefLe b i = true := by
    cases b with
    | d  => exact checkBin_sound ok_prefLe_d  i (Nat.zero_le _) (by omega) hi
    | b3 => exact checkBin_sound ok_prefLe_b3 i (Nat.zero_le _) (by omega) hi
    | b5 => exact checkBin_sound ok_prefLe_b5 i (Nat.zero_le _) (by omega) hi
    | b7 => exact checkBin_sound ok_prefLe_b7 i (Nat.zero_le _) (by omega) hi
  exact natBle_true.mp hcheck

noncomputable section

private lemma bodyTotalPref_le (b : BodyId) : bodyTotalPref b ≤ 4 * S2_INT := by
  cases b <;> decide

private lemma prefDiff_mul_LIFT2_le (b : BodyId) {a m : Nat}
    (ha : a < bodyLen b) (hm : m < bodyLen b) :
    Nat.mul (prefDiff b a m) LIFT2 ≤ 40000000000000000 := by
  have htot : bodyTotalPref b ≤ 4 * S2_INT := bodyTotalPref_le b
  have hpd : prefDiff b a m ≤ 2 * bodyTotalPref b := by
    unfold prefDiff
    simp only [natAdd_eq, natSub_eq]
    by_cases hwrap : bodyLen b ≤ a + m
    · rw [natBle_true.mpr hwrap]; simp only [↓reduceIte]
      have h1 : (bodyGet b (a + m - bodyLen b)).pref ≤ bodyTotalPref b :=
        bodyGet_pref_le_total b (by omega)
      omega
    · rw [natBle_false.mpr (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : (bodyGet b (a + m)).pref ≤ bodyTotalPref b :=
        bodyGet_pref_le_total b (by omega)
      omega
  have hS2 : S2_INT = 1099511627776 := rfl
  have hL2 : LIFT2 = 4096 := rfl
  rw [natMul_eq, hL2]
  rw [hS2] at htot
  omega

private lemma sMul_mag_le {a b : SInt} {A B : Nat} (ha : a.mag ≤ A) (hb : b.mag ≤ B) :
    (sMul a b).mag ≤ A * B := by
  have h1 : (sMul a b).mag = a.mag * b.mag := by
    cases a with | mk na ma => cases b with | mk nb mb => cases na <;> cases nb <;> rfl
  rw [h1]; exact Nat.mul_le_mul ha hb

private lemma sAdd_mag_le {a b : SInt} {A B : Nat} (ha : a.mag ≤ A) (hb : b.mag ≤ B) :
    (sAdd a b).mag ≤ A + B := by
  have h1 : ((sAdd a b).mag : ℤ) = |(sAdd a b).toInt| := by
    cases sAdd a b with | mk neg mag => cases neg <;> simp [SInt.toInt]
  have h2 : |a.toInt| = (a.mag : ℤ) := by cases a with | mk neg mag => cases neg <;> simp [SInt.toInt]
  have h3 : |b.toInt| = (b.mag : ℤ) := by cases b with | mk neg mag => cases neg <;> simp [SInt.toInt]
  rw [SInt.toInt_sAdd] at h1
  have := abs_add_le a.toInt b.toInt
  omega

private lemma sSub_mag_le {a b : SInt} {A B : Nat} (ha : a.mag ≤ A) (hb : b.mag ≤ B) :
    (sSub a b).mag ≤ A + B := by
  have h1 : ((sSub a b).mag : ℤ) = |(sSub a b).toInt| := by
    cases sSub a b with | mk neg mag => cases neg <;> simp [SInt.toInt]
  have h2 : |a.toInt| = (a.mag : ℤ) := by cases a with | mk neg mag => cases neg <;> simp [SInt.toInt]
  have h3 : |b.toInt| = (b.mag : ℤ) := by cases b with | mk neg mag => cases neg <;> simp [SInt.toInt]
  rw [SInt.toInt_sSub] at h1
  have := abs_sub a.toInt b.toInt
  omega

private lemma sCross_mag_le {ax ay bx by_ : SInt} {A B : Nat}
    (hax : ax.mag ≤ A) (hay : ay.mag ≤ A) (hbx : bx.mag ≤ B) (hby : by_.mag ≤ B) :
    (sCross ax ay bx by_).mag ≤ 2 * (A * B) := by
  unfold sCross
  have h1 := sSub_mag_le (sMul_mag_le hax hby) (sMul_mag_le hay hbx)
  omega

private lemma sNeg_mag (a : SInt) : (sNeg a).mag = a.mag := by
  cases a with | mk neg mag => cases neg <;> rfl

/-- Soundness of `addSameBodyChord` for `b ∈ {.b3, .b5, .b7}`: updates `TayBound`, `TayCaps`,
and certifies the `sameBodyCrad` perturbation bound over `s ∈ [0, 1]`. -/
private def addSameBodyChord_sound {P : Pose8} {c : Param8D} {δ : Fin 8 → ℝ} {lk : LeafK}
    {b : BodyId} {wx wy : SInt} {cr cap : Nat} {acc : TayAcc} {addVal : SInt} {f : ℝ → ℝ} {c0 : ℝ}
    (hP : PoseBounds P c δ) (hb : b ≠ .d) (hallow : bodyAllowed lk b = true)
    (hw : ‖(⟨wx.toReal / (S_INT : ℝ), wy.toReal / (S_INT : ℝ)⟩ : ℂ)‖ ≤ 1)
    (htb : TayBound lk δ f acc) (hcap_acc : TayCaps cap acc) (hcap : cap ≤ 200000)
    (haddVal_mag : addVal.mag ≤ 90000000000000000)
    (haddVal_eq : addVal.toReal / (W_INT : ℝ) ^ 2 = c0 + cross2 (bodyT c b)
      (⟨(rotVec P b wx wy).1.toReal / (W_INT : ℝ), (rotVec P b wx wy).2.toReal / (W_INT : ℝ)⟩ : ℂ)) :
    let w : ℂ := ⟨wx.toReal / (S_INT : ℝ), wy.toReal / (S_INT : ℝ)⟩
    let f_ch : ℝ → ℝ := fun s => c0 + cross2
      (bodyT c b + (s : ℂ) * bodyDT δ b)
      (unitVec (bodyPhi c b + s * bodyDPhi δ b) * w)
    let acc' := addSameBodyChord P b wx wy cr acc addVal (sameBodyCrad P b wx wy)
    TayBound lk δ (fun s => f s + f_ch s) acc' ×' PLift (TayCaps (cap + 1) acc') ×'
    PLift (∀ s ∈ Icc (0 : ℝ) 1,
      |f_ch s - addVal.toReal / (W_INT : ℝ) ^ 2| ≤ (sameBodyCrad P b wx wy : ℝ) / (W_INT : ℝ) ^ 2) := by
  have hW_pos : (0 : ℝ) < (W_INT : ℝ) := by unfold W_INT; norm_num
  have hW_nat : 0 < W_INT := by unfold W_INT; norm_num
  have hW_val : W_INT = 67108864 := rfl
  have hW_eq : (W_INT : ℝ) = (LIFT : ℝ) * (S_INT : ℝ) := by unfold W_INT LIFT S_INT; norm_num
  have hL_ne : (LIFT : ℝ) ≠ 0 := by unfold LIFT; norm_num
  have hU_val : CAP_UNIT = 100000000000000000 := rfl
  have hE_val : EPS_ROT = 5 := rfl
  set w : ℂ := ⟨wx.toReal / (S_INT : ℝ), wy.toReal / (S_INT : ℝ)⟩
  set wn := normUb (Nat.mul wx.mag LIFT) (Nat.mul wy.mag LIFT)
  set rwx := (rotVec P b wx wy).1
  set rwy := (rotVec P b wx wy).2
  set rwApp : ℂ := ⟨rwx.toReal / (W_INT : ℝ), rwy.toReal / (W_INT : ℝ)⟩
  have hrot := rotVec_approx hP b wx wy hw
  have hrmag := rotVec_mag_le hP b wx wy hw
  have hwn_ge : ‖w‖ ≤ (wn : ℝ) / (W_INT : ℝ) := by
    have h1 : ‖((W_INT : ℝ) : ℂ) * w‖ ≤ (wn : ℝ) := by
      apply norm_le_normUb
      · simp only [w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
                   hW_eq, natMul_eq, Nat.cast_mul, abs_mul, abs_div, SInt.abs_toReal,
                   abs_of_pos (show (0 : ℝ) < (LIFT : ℝ) by unfold LIFT; norm_num),
                   abs_of_pos (show (0 : ℝ) < (S_INT : ℝ) by unfold S_INT; norm_num)]
        have : (LIFT : ℝ) * (S_INT : ℝ) * ((wx.mag : ℝ) / (S_INT : ℝ)) = (wx.mag : ℝ) * (LIFT : ℝ) := by
          field_simp [show (S_INT : ℝ) ≠ 0 by unfold S_INT; norm_num]
        linarith
      · simp only [w, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
                   hW_eq, natMul_eq, Nat.cast_mul, abs_mul, abs_div, SInt.abs_toReal,
                   abs_of_pos (show (0 : ℝ) < (LIFT : ℝ) by unfold LIFT; norm_num),
                   abs_of_pos (show (0 : ℝ) < (S_INT : ℝ) by unfold S_INT; norm_num)]
        have : (LIFT : ℝ) * (S_INT : ℝ) * ((wy.mag : ℝ) / (S_INT : ℝ)) = (wy.mag : ℝ) * (LIFT : ℝ) := by
          field_simp [show (S_INT : ℝ) ≠ 0 by unfold S_INT; norm_num]
        linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hW_pos)] at h1
    exact (le_div_iff₀' hW_pos).mpr h1
  have hrw_mul_W : rwx.mag * W_INT ≤ CAP_UNIT ∧ rwy.mag * W_INT ≤ CAP_UNIT := by
    have h1 : rwx.mag ≤ 2 * W_INT := hrmag.1
    have h2 : rwy.mag ≤ 2 * W_INT := hrmag.2
    rw [hW_val] at h1 h2 ⊢; rw [hU_val]; constructor <;> omega
  cases b with
  | d => exact absurd rfl hb
  | b3 =>
    have hrot_eq : rwApp = w := by
      have h0 : ‖rwApp - unitVec 0 * w‖ ≤ 0 := by simpa [rotVec, rwApp, rwx, rwy, w] using hrot.2.2
      rw [unitVec_zero, one_mul, norm_le_zero_iff, sub_eq_zero] at h0; exact h0
    have hrwx_eq : rwx.toReal / (W_INT : ℝ) = w.re := by rw [← hrot_eq]
    have hrwy_eq : rwy.toReal / (W_INT : ℝ) = w.im := by rw [← hrot_eq]
    have hval := hcap_acc.valLb.addS (s := addVal) hcap (by rw [hU_val]; omega)
    have hg0 := hcap_acc.g0.addSMul hcap hrw_mul_W.2
    have hg1 := hcap_acc.g1.subSMul hcap hrw_mul_W.1
    have hder := cross2_bilinear_derivs c.t3 ⟨δ 0, δ 1⟩ 0 0 0 w 0 0 0 0
    have hch_eq : (fun s : ℝ => c0 + cross2 (c.t3 + (s : ℂ) * ⟨δ 0, δ 1⟩) (unitVec ((0 : ℝ) + s * 0) * w)) =
        fun s : ℝ => c0 + cross2 (c.t3 + (s : ℂ) * ⟨δ 0, δ 1⟩ + unitVec ((0 : ℝ) + s * 0) * 0)
          (0 + (s : ℂ) * 0 + unitVec ((0 : ℝ) + s * 0) * w) := by ext s; simp
    have hf1_ch : ∀ s, HasDerivAt (fun s : ℝ => c0 + cross2 (c.t3 + (s : ℂ) * ⟨δ 0, δ 1⟩) (unitVec ((0 : ℝ) + s * 0) * w))
        (w.im * δ 0 + (-w.re) * δ 1) s := fun s => by
      rw [hch_eq]
      have hd := (hder.1 s).const_add c0
      have hring : cross2 ((⟨δ 0, δ 1⟩ : ℂ) + Complex.I * ((0 : ℝ) : ℂ) * (unitVec ((0 : ℝ) + s * 0) * 0))
            (0 + (s : ℂ) * 0 + unitVec ((0 : ℝ) + s * 0) * w) +
          cross2 (c.t3 + (s : ℂ) * ⟨δ 0, δ 1⟩ + unitVec ((0 : ℝ) + s * 0) * 0)
            (0 + Complex.I * ((0 : ℝ) : ℂ) * (unitVec ((0 : ℝ) + s * 0) * w)) =
          w.im * δ 0 + (-w.re) * δ 1 := by
        simp only [zero_add, mul_zero, add_zero, zero_mul, Complex.ofReal_zero, unitVec_zero, one_mul, cross2,
                   Complex.zero_re, Complex.zero_im]; ring
      rw [hring] at hd; exact hd
    have hcrad : ∀ s ∈ Icc (0 : ℝ) 1,
        |(c0 + cross2 (c.t3 + (s : ℂ) * ⟨δ 0, δ 1⟩) (unitVec ((0 : ℝ) + s * 0) * w)) - addVal.toReal / (W_INT : ℝ) ^ 2| ≤
          (sameBodyCrad P .b3 wx wy : ℝ) / (W_INT : ℝ) ^ 2 := fun s hs => by
      rw [haddVal_eq, hrot_eq]; dsimp only [bodyT]
      have hdiff : (c0 + cross2 (c.t3 + (s : ℂ) * ⟨δ 0, δ 1⟩) (unitVec ((0 : ℝ) + s * 0) * w)) -
          (c0 + cross2 c.t3 w) = cross2 ((s : ℂ) * ⟨δ 0, δ 1⟩) w := by
        simp only [mul_zero, add_zero, unitVec_zero, one_mul, cross2, Complex.add_re, Complex.add_im]; ring
      rw [hdiff]
      have hsn : ‖(s : ℂ) * ⟨δ 0, δ 1⟩‖ ≤ (P.hxy1 : ℝ) / (W_INT : ℝ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        have h1 := hP.hxy1_ge
        nlinarith only [hs.2, h1, norm_nonneg (⟨δ 0, δ 1⟩ : ℂ)]
      calc |cross2 ((s : ℂ) * ⟨δ 0, δ 1⟩) w|
          ≤ ‖(s : ℂ) * ⟨δ 0, δ 1⟩‖ * ‖w‖ := cross2_le_norm_mul _ _
        _ ≤ ((P.hxy1 : ℝ) / (W_INT : ℝ)) * ((wn : ℝ) / (W_INT : ℝ)) :=
            mul_le_mul hsn hwn_ge (norm_nonneg w) (by positivity)
        _ = (sameBodyCrad P .b3 wx wy : ℝ) / (W_INT : ℝ) ^ 2 := by
            simp only [sameBodyCrad, wn, natMul_eq, Nat.cast_mul]; ring
    refine ⟨
      { f' := fun s => htb.f' s + (w.im * δ 0 + (-w.re) * δ 1),
        f'' := htb.f'',
        hf1 := fun s hs => (htb.hf1 s hs).add (hf1_ch s),
        hf2 := fun s hs => (htb.hf2 s hs).add_const (w.im * δ 0 + (-w.re) * δ 1),
        G := fun k => htb.G k + (match k.1 with | 0 => w.im | 1 => -w.re | _ => 0),
        hf'0 := by
          simp_rw [add_mul]; rw [Finset.sum_add_distrib, htb.hf'0]
          congr 1; simp [Fin.sum_univ_eight],
        H44 := htb.H44, H24 := htb.H24, H34 := htb.H34,
        H03 := htb.H03, H12 := htb.H12, H04 := htb.H04, H14 := htb.H14,
        H77 := htb.H77, H57 := htb.H57, H67 := htb.H67,
        H06 := htb.H06, H15 := htb.H15, H07 := htb.H07, H17 := htb.H17,
        H26 := htb.H26, H35 := htb.H35, H27 := htb.H27, H37 := htb.H37,
        H45 := htb.H45, H46 := htb.H46, H47 := htb.H47,
        hf'' := htb.hf'',
        hval := by
          dsimp only [addSameBodyChord, bodyT, bodyDT, bodyPhi, bodyDPhi]
          rw [int_to_div_W2_add hval.1]
          have h1 := htb.hval
          have h2 : (addVal.toInt : ℝ) / (W_INT : ℝ) ^ 2 = c0 + cross2 c.t3 w := by
            simpa [SInt.toReal, hrot_eq, bodyT] using haddVal_eq
          simp only [Complex.ofReal_zero, zero_mul, add_zero, unitVec_zero, one_mul]
          linarith,
        hg0 := by
          dsimp only [addSameBodyChord]
          rw [int_to_div_W2_add hg0.1]
          have hr : ((rwy.toInt * (W_INT : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 = w.im := by
            rw [← hrwy_eq, SInt.toReal]; push_cast; field_simp [ne_of_gt hW_pos]
          rw [hr]
          have h := htb.hg0
          have hG : (match (0 : Fin 8).1 with | 0 => w.im | 1 => -w.re | _ => 0) = w.im := rfl
          rw [hG]; simpa [add_sub_add_right_eq_sub] using h,
        hg1 := by
          dsimp only [addSameBodyChord]
          rw [int_to_div_W2_sub hg1.1]
          have hr : ((rwx.toInt * (W_INT : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 = w.re := by
            rw [← hrwx_eq, SInt.toReal]; push_cast; field_simp [ne_of_gt hW_pos]
          rw [hr]
          have h := htb.hg1
          have hG : (match (1 : Fin 8).1 with | 0 => w.im | 1 => -w.re | _ => 0) = -w.re := rfl
          rw [hG]
          have heq : (htb.G 1 + -w.re) - ((((acc.gb3.g1 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 - w.re) =
              htb.G 1 - (((acc.gb3.g1 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 := by ring
          rw [heq]; exact h,
        hg2 := by dsimp only [addSameBodyChord]; change lk = .l0 ∧ htb.G 2 + 0 = 0 ∨ _; simpa using htb.hg2,
        hg3 := by dsimp only [addSameBodyChord]; change lk = .l0 ∧ htb.G 3 + 0 = 0 ∨ _; simpa using htb.hg3,
        hg4 := by dsimp only [addSameBodyChord]; change lk = .l0 ∧ htb.G 4 + 0 = 0 ∨ _; simpa using htb.hg4,
        hg5 := by dsimp only [addSameBodyChord]; change lk ≠ .l2 ∧ htb.G 5 + 0 = 0 ∨ _; simpa using htb.hg5,
        hg6 := by dsimp only [addSameBodyChord]; change lk ≠ .l2 ∧ htb.G 6 + 0 = 0 ∨ _; simpa using htb.hg6,
        hg7 := by dsimp only [addSameBodyChord]; change lk ≠ .l2 ∧ htb.G 7 + 0 = 0 ∨ _; simpa using htb.hg7,
        hH44 := htb.hH44, hH24 := htb.hH24, hH34 := htb.hH34,
        hH03 := htb.hH03, hH12 := htb.hH12, hH04 := htb.hH04, hH14 := htb.hH14,
        hH77 := htb.hH77, hH57 := htb.hH57, hH67 := htb.hH67,
        hH06 := htb.hH06, hH15 := htb.hH15, hH07 := htb.hH07, hH17 := htb.hH17,
        hH26 := htb.hH26, hH35 := htb.hH35, hH27 := htb.hH27, hH37 := htb.hH37,
        hH45 := htb.hH45, hH46 := htb.hH46, hH47 := htb.hH47 },
      ⟨{ valLb := hval.2, g0 := hg0.2, g1 := hg1.2,
         g2 := hcap_acc.g2.mono (Nat.le_succ _), g3 := hcap_acc.g3.mono (Nat.le_succ _), g4 := hcap_acc.g4.mono (Nat.le_succ _),
         g5 := hcap_acc.g5.mono (Nat.le_succ _), g6 := hcap_acc.g6.mono (Nat.le_succ _), g7 := hcap_acc.g7.mono (Nat.le_succ _),
         h44 := hcap_acc.h44.mono (Nat.le_succ _), h24 := hcap_acc.h24.mono (Nat.le_succ _), h34 := hcap_acc.h34.mono (Nat.le_succ _),
         h03 := hcap_acc.h03.mono (Nat.le_succ _), h12 := hcap_acc.h12.mono (Nat.le_succ _),
         h04 := hcap_acc.h04.mono (Nat.le_succ _), h14 := hcap_acc.h14.mono (Nat.le_succ _),
         h77 := hcap_acc.h77.mono (Nat.le_succ _), h57 := hcap_acc.h57.mono (Nat.le_succ _), h67 := hcap_acc.h67.mono (Nat.le_succ _),
         h06 := hcap_acc.h06.mono (Nat.le_succ _), h15 := hcap_acc.h15.mono (Nat.le_succ _),
         h07 := hcap_acc.h07.mono (Nat.le_succ _), h17 := hcap_acc.h17.mono (Nat.le_succ _),
         h26 := hcap_acc.h26.mono (Nat.le_succ _), h35 := hcap_acc.h35.mono (Nat.le_succ _),
         h27 := hcap_acc.h27.mono (Nat.le_succ _), h37 := hcap_acc.h37.mono (Nat.le_succ _),
         h45 := hcap_acc.h45.mono (Nat.le_succ _), h46 := hcap_acc.h46.mono (Nat.le_succ _), h47 := hcap_acc.h47.mono (Nat.le_succ _) }⟩,
      ⟨hcrad⟩⟩
  | b5 =>
    have hlk_ne : lk ≠ .l0 := by intro h; subst h; simp [bodyAllowed] at hallow
    set tcr := sCross P.tx2 P.ty2 rwx rwy
    set tdot := sAdd (sMul P.tx2 rwx) (sMul P.ty2 rwy)
    set hrwE := Nat.add (ceilDivPos (Nat.mul wn P.hphi2) W_INT) EPS_ROT
    set hrwW := Nat.mul hrwE W_INT
    have htcr_mag : tcr.mag ≤ CAP_UNIT := by
      have h1 : tcr.mag ≤ 2 * ((W_INT / 4) * (2 * W_INT)) :=
        sCross_mag_le hP.tx2_mag hP.ty2_mag hrmag.1 hrmag.2
      rw [hW_val] at h1; rw [hU_val]; omega
    have htdot_mag : tdot.mag ≤ CAP_UNIT := by
      have h1 : tdot.mag ≤ (W_INT / 4) * (2 * W_INT) + (W_INT / 4) * (2 * W_INT) :=
        sAdd_mag_le (sMul_mag_le hP.tx2_mag hrmag.1) (sMul_mag_le hP.ty2_mag hrmag.2)
      rw [hW_val] at h1; rw [hU_val]; omega
    have htnE : Nat.mul P.tn2 EPS_ROT ≤ 1000000000 := by
      have h1 := hP.tn2_le; rw [hW_val] at h1; rw [natMul_eq, hE_val]; omega
    have hval := hcap_acc.valLb.addS_subNat (s := addVal) (n := Nat.mul P.tn2 EPS_ROT) hcap (by rw [hU_val]; omega)
    have hg2 := hcap_acc.g2.addSMul hcap hrw_mul_W.2
    have hg3 := hcap_acc.g3.subSMul hcap hrw_mul_W.1
    have hg4 := hcap_acc.g4.addS hcap htdot_mag
    have hh44 := hcap_acc.h44.subS hcap htcr_mag
    have hh24 := hcap_acc.h24.addSMul hcap hrw_mul_W.1
    have hh34 := hcap_acc.h34.addSMul hcap hrw_mul_W.2
    have hrot0_err : ‖unitVec c.phi5 * w - rwApp‖ ≤ (EPS_ROT : ℝ) / (W_INT : ℝ) := by
      rw [norm_sub_rev]; simpa [rotVec, rwApp, rwx, rwy, w] using hrot.2.2
    have hrwApp_norm : ‖rwApp‖ ≤ ((Nat.add wn EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) := by
      have htri : ‖rwApp‖ ≤ ‖unitVec c.phi5 * w - rwApp‖ + ‖unitVec c.phi5 * w‖ := by
        simpa [sub_add_cancel, norm_sub_rev] using norm_add_le (rwApp - unitVec c.phi5 * w) (unitVec c.phi5 * w)
      rw [norm_mul, norm_unitVec, one_mul] at htri
      rw [natAdd_eq, Nat.cast_add, add_div]; linarith
    have hrw_seg : ∀ s ∈ Icc (0 : ℝ) 1,
        ‖unitVec (c.phi5 + s * δ 4) * w - rwApp‖ ≤ (hrwE : ℝ) / (W_INT : ℝ) := fun s hs => by
      have htri : ‖unitVec (c.phi5 + s * δ 4) * w - rwApp‖ ≤
          ‖unitVec (c.phi5 + s * δ 4) * w - unitVec c.phi5 * w‖ + ‖unitVec c.phi5 * w - rwApp‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le
          (unitVec (c.phi5 + s * δ 4) * w - unitVec c.phi5 * w) (unitVec c.phi5 * w - rwApp)
      have hstep := unitVec_rot_step_err (φ := c.phi5) (dφ := δ 4) (q := w) hs
      have hd4 : |δ 4| ≤ (P.hphi2 : ℝ) / (W_INT : ℝ) := by rw [← hP.h4_eq]; exact hP.d4_le
      have hmul : |δ 4| * ‖w‖ ≤ (((Nat.mul wn P.hphi2 : Nat) : ℝ) / (W_INT : ℝ)) / (W_INT : ℝ) := by
        have h1 := mul_le_mul hd4 hwn_ge (norm_nonneg w) (by positivity)
        have h2 : ((P.hphi2 : ℝ) / (W_INT : ℝ)) * ((wn : ℝ) / (W_INT : ℝ)) =
            (((Nat.mul wn P.hphi2 : Nat) : ℝ) / (W_INT : ℝ)) / (W_INT : ℝ) := by
          simp only [natMul_eq, Nat.cast_mul]; ring
        linarith
      have hceil := ceilDivPos_ge (a := Nat.mul wn P.hphi2) hW_nat
      have hstep2 : ‖unitVec (c.phi5 + s * δ 4) * w - unitVec c.phi5 * w‖ ≤
          (ceilDivPos (Nat.mul wn P.hphi2) W_INT : ℝ) / (W_INT : ℝ) :=
        le_trans hstep (le_trans hmul (div_le_div_of_nonneg_right hceil (le_of_lt hW_pos)))
      dsimp only [hrwE]; rw [natAdd_eq, Nat.cast_add, add_div]; linarith
    have htcr_eq : (tcr.toInt : ℝ) / (W_INT : ℝ) ^ 2 = cross2 c.t5 rwApp := by
      have h1 : (tcr.toInt : ℝ) = tcr.toReal := rfl
      rw [h1]; dsimp only [tcr]
      rw [SInt.toReal_sCross]
      simp only [cross2, rwApp, Param8D.t5, ← hP.tx2_eq, ← hP.ty2_eq]; ring
    have htdot_eq : (tdot.toInt : ℝ) / (W_INT : ℝ) ^ 2 = cross2 c.t5 (Complex.I * rwApp) := by
      have h1 : (tdot.toInt : ℝ) = tdot.toReal := rfl
      rw [h1]; dsimp only [tdot]
      rw [SInt.toReal_sAdd, SInt.toReal_sMul, SInt.toReal_sMul]
      simp only [cross2, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
                 rwApp, Param8D.t5, ← hP.tx2_eq, ← hP.ty2_eq]; ring
    have hcrad_core : ∀ s ∈ Icc (0 : ℝ) 1,
        |cross2 (c.t5 + (s : ℂ) * ⟨δ 2, δ 3⟩) (unitVec (c.phi5 + s * δ 4) * w) - cross2 c.t5 rwApp| ≤
          (sameBodyCrad P .b5 wx wy : ℝ) / (W_INT : ℝ) ^ 2 := fun s hs => by
      have hdt : ‖(c.t5 + (s : ℂ) * ⟨δ 2, δ 3⟩) - c.t5‖ ≤ (P.hxy2 : ℝ) / (W_INT : ℝ) := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        have h1 := hP.hxy2_ge
        nlinarith only [hs.2, h1, norm_nonneg (⟨δ 2, δ 3⟩ : ℂ)]
      have h := cross2_approx_err hP.tn2_ge hrwApp_norm hdt (hrw_seg s hs)
      have hrhs : (P.tn2 : ℝ) / (W_INT : ℝ) * ((hrwE : ℝ) / (W_INT : ℝ)) +
          ((Nat.add wn EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) * ((P.hxy2 : ℝ) / (W_INT : ℝ)) +
          (P.hxy2 : ℝ) / (W_INT : ℝ) * ((hrwE : ℝ) / (W_INT : ℝ)) =
          (sameBodyCrad P .b5 wx wy : ℝ) / (W_INT : ℝ) ^ 2 := by
        simp only [sameBodyCrad, wn, hrwE, natAdd_eq, natMul_eq, Nat.cast_add, Nat.cast_mul]; ring
      rw [← hrhs]; exact h
    have hder := cross2_bilinear_derivs c.t5 ⟨δ 2, δ 3⟩ 0 0 0 w 0 0 c.phi5 (δ 4)
    set u : ℝ → ℂ := fun s => unitVec (c.phi5 + s * δ 4) * w
    set t5s : ℝ → ℂ := fun s => c.t5 + (s : ℂ) * ⟨δ 2, δ 3⟩
    have hch_eq : (fun s : ℝ => c0 + cross2 (t5s s) (u s)) =
        fun s : ℝ => c0 + cross2 (c.t5 + (s : ℂ) * ⟨δ 2, δ 3⟩ + unitVec ((0 : ℝ) + s * 0) * 0)
          (0 + (s : ℂ) * 0 + unitVec (c.phi5 + s * δ 4) * w) := by ext s; simp [t5s, u]
    have hf1_ch : ∀ s, HasDerivAt (fun s : ℝ => c0 + cross2 (t5s s) (u s))
        (cross2 ⟨δ 2, δ 3⟩ (u s) + cross2 (t5s s) (Complex.I * (δ 4 : ℂ) * u s)) s := fun s => by
      rw [hch_eq]
      have hd := (hder.1 s).const_add c0
      have hring : cross2 ((⟨δ 2, δ 3⟩ : ℂ) + Complex.I * ((0 : ℝ) : ℂ) * (unitVec ((0 : ℝ) + s * 0) * 0))
            (0 + (s : ℂ) * 0 + unitVec (c.phi5 + s * δ 4) * w) +
          cross2 (c.t5 + (s : ℂ) * ⟨δ 2, δ 3⟩ + unitVec ((0 : ℝ) + s * 0) * 0)
            (0 + Complex.I * (δ 4 : ℂ) * (unitVec (c.phi5 + s * δ 4) * w)) =
          cross2 ⟨δ 2, δ 3⟩ (u s) + cross2 (t5s s) (Complex.I * (δ 4 : ℂ) * u s) := by simp [t5s, u]
      rw [hring] at hd; exact hd
    have hf2_ch : ∀ s, HasDerivAt (fun s : ℝ => cross2 ⟨δ 2, δ 3⟩ (u s) + cross2 (t5s s) (Complex.I * (δ 4 : ℂ) * u s))
        ((-cross2 (t5s s) (u s)) * (δ 4) ^ 2 + 2 * ((u s).re * (δ 2 * δ 4) + (u s).im * (δ 3 * δ 4))) s := fun s => by
      have hd := hder.2 s
      have heq_fn : (fun s : ℝ => cross2 ⟨δ 2, δ 3⟩ (u s) + cross2 (t5s s) (Complex.I * (δ 4 : ℂ) * u s)) =
          fun s : ℝ => cross2 ((⟨δ 2, δ 3⟩ : ℂ) + Complex.I * ((0 : ℝ) : ℂ) * (unitVec ((0 : ℝ) + s * 0) * 0))
            (0 + (s : ℂ) * 0 + unitVec (c.phi5 + s * δ 4) * w) +
          cross2 (c.t5 + (s : ℂ) * ⟨δ 2, δ 3⟩ + unitVec ((0 : ℝ) + s * 0) * 0)
            (0 + Complex.I * (δ 4 : ℂ) * (unitVec (c.phi5 + s * δ 4) * w)) := by ext t; simp [t5s, u]
      rw [heq_fn]
      have hring : cross2 (-((((0 : ℝ) ^ 2 : ℝ) : ℂ)) * (unitVec ((0 : ℝ) + s * 0) * 0))
            (0 + (s : ℂ) * 0 + unitVec (c.phi5 + s * δ 4) * w) +
          2 * cross2 ((⟨δ 2, δ 3⟩ : ℂ) + Complex.I * ((0 : ℝ) : ℂ) * (unitVec ((0 : ℝ) + s * 0) * 0))
            (0 + Complex.I * (δ 4 : ℂ) * (unitVec (c.phi5 + s * δ 4) * w)) +
          cross2 (c.t5 + (s : ℂ) * ⟨δ 2, δ 3⟩ + unitVec ((0 : ℝ) + s * 0) * 0)
            (-((((δ 4) ^ 2 : ℝ) : ℂ)) * (unitVec (c.phi5 + s * δ 4) * w)) =
          (-cross2 (t5s s) (u s)) * (δ 4) ^ 2 + 2 * ((u s).re * (δ 2 * δ 4) + (u s).im * (δ 3 * δ 4)) := by
        simp only [t5s, u, Complex.ofReal_zero, zero_mul, add_zero, zero_add, mul_zero,
                   cross2, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
                   Complex.I_re, Complex.I_im,
                   Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
                   Complex.zero_re, Complex.zero_im, neg_zero]
        ring
      rw [hring] at hd; exact hd
    have hg2_ex : |(u 0).im - ((rwy.toInt * (W_INT : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤
        ((Nat.mul EPS_ROT W_INT : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
      have h1 : ((rwy.toInt * (W_INT : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 = rwApp.im := by
        simp only [rwApp, SInt.toReal]; push_cast; field_simp [ne_of_gt hW_pos]
      have h2 : ((Nat.mul EPS_ROT W_INT : Nat) : ℝ) / (W_INT : ℝ) ^ 2 = (EPS_ROT : ℝ) / (W_INT : ℝ) := by
        rw [natMul_eq, Nat.cast_mul]; field_simp [ne_of_gt hW_pos]
      rw [h1, h2]
      have : (u 0).im - rwApp.im = (unitVec c.phi5 * w - rwApp).im := by simp [u]
      rw [this]; exact le_trans (Complex.abs_im_le_norm _) hrot0_err
    have hg3_ex : |(-(u 0).re) - (-(((rwx.toInt * (W_INT : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2))| ≤
        ((Nat.mul EPS_ROT W_INT : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
      have h1 : ((rwx.toInt * (W_INT : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 = rwApp.re := by
        simp only [rwApp, SInt.toReal]; push_cast; field_simp [ne_of_gt hW_pos]
      have h2 : ((Nat.mul EPS_ROT W_INT : Nat) : ℝ) / (W_INT : ℝ) ^ 2 = (EPS_ROT : ℝ) / (W_INT : ℝ) := by
        rw [natMul_eq, Nat.cast_mul]; field_simp [ne_of_gt hW_pos]
      rw [h1, h2]
      have : -(u 0).re - -rwApp.re = -(unitVec c.phi5 * w - rwApp).re := by simp [u]; ring
      rw [this, abs_neg]; exact le_trans (Complex.abs_re_le_norm _) hrot0_err
    have hg4_ex : |cross2 c.t5 (Complex.I * u 0) - (tdot.toInt : ℝ) / (W_INT : ℝ) ^ 2| ≤
        ((Nat.mul P.tn2 EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
      rw [htdot_eq]
      have hdiff : cross2 c.t5 (Complex.I * u 0) - cross2 c.t5 (Complex.I * rwApp) =
          cross2 c.t5 (Complex.I * (unitVec c.phi5 * w - rwApp)) := by
        simp only [u, zero_mul, add_zero, cross2, Complex.mul_re, Complex.mul_im,
                   Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im]; ring
      rw [hdiff]
      calc |cross2 c.t5 (Complex.I * (unitVec c.phi5 * w - rwApp))|
          ≤ ‖c.t5‖ * ‖Complex.I * (unitVec c.phi5 * w - rwApp)‖ := cross2_le_norm_mul _ _
        _ = ‖c.t5‖ * ‖unitVec c.phi5 * w - rwApp‖ := by rw [norm_mul, Complex.norm_I, one_mul]
        _ ≤ ((P.tn2 : ℝ) / (W_INT : ℝ)) * ((EPS_ROT : ℝ) / (W_INT : ℝ)) :=
            mul_le_mul hP.tn2_ge hrot0_err (norm_nonneg _) (by positivity)
        _ = ((Nat.mul P.tn2 EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
            rw [natMul_eq, Nat.cast_mul]; ring
    refine ⟨
      { f' := fun s => htb.f' s + (cross2 ⟨δ 2, δ 3⟩ (u s) + cross2 (t5s s) (Complex.I * (δ 4 : ℂ) * u s)),
        f'' := fun s => htb.f'' s + ((-cross2 (t5s s) (u s)) * (δ 4) ^ 2 +
          2 * ((u s).re * (δ 2 * δ 4) + (u s).im * (δ 3 * δ 4))),
        hf1 := fun s hs => (htb.hf1 s hs).add (hf1_ch s),
        hf2 := fun s hs => (htb.hf2 s hs).add (hf2_ch s),
        G := fun k => htb.G k + (match k.1 with
          | 2 => (u 0).im | 3 => -(u 0).re | 4 => cross2 c.t5 (Complex.I * u 0) | _ => 0),
        hf'0 := by
          simp_rw [add_mul]; rw [Finset.sum_add_distrib, htb.hf'0]; congr 1
          simp [Fin.sum_univ_eight, t5s, cross2]; ring,
        H44 := fun s => htb.H44 s + (-cross2 (t5s s) (u s)),
        H24 := fun s => htb.H24 s + (u s).re,
        H34 := fun s => htb.H34 s + (u s).im,
        H03 := htb.H03, H12 := htb.H12, H04 := htb.H04, H14 := htb.H14,
        H77 := htb.H77, H57 := htb.H57, H67 := htb.H67,
        H06 := htb.H06, H15 := htb.H15, H07 := htb.H07, H17 := htb.H17,
        H26 := htb.H26, H35 := htb.H35, H27 := htb.H27, H37 := htb.H37,
        H45 := htb.H45, H46 := htb.H46, H47 := htb.H47,
        hf'' := fun s hs => by
          rw [htb.hf'' s hs]; cases lk with | l0 => exact absurd rfl hlk_ne | _ => ring,
        hval := by
          dsimp only [addSameBodyChord, bodyT, bodyDT, bodyPhi, bodyDPhi]
          have h1 : (((Nat.sub (bAddS acc.valLb addVal) (Nat.mul P.tn2 EPS_ROT) : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 =
              (((acc.valLb : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 +
              addVal.toReal / (W_INT : ℝ) ^ 2 - ((Nat.mul P.tn2 EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
            rw [hval.1]; simp only [SInt.toReal]; push_cast; ring
          rw [h1, haddVal_eq]; dsimp only [bodyT]
          have h0err : |cross2 c.t5 (u 0) - cross2 c.t5 rwApp| ≤ ((Nat.mul P.tn2 EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
            have hdiff : cross2 c.t5 (u 0) - cross2 c.t5 rwApp = cross2 c.t5 (unitVec c.phi5 * w - rwApp) := by
              simp only [u, zero_mul, add_zero, cross2, Complex.sub_re, Complex.sub_im]; ring
            rw [hdiff]
            calc |cross2 c.t5 (unitVec c.phi5 * w - rwApp)|
                ≤ ‖c.t5‖ * ‖unitVec c.phi5 * w - rwApp‖ := cross2_le_norm_mul _ _
              _ ≤ ((P.tn2 : ℝ) / (W_INT : ℝ)) * ((EPS_ROT : ℝ) / (W_INT : ℝ)) :=
                  mul_le_mul hP.tn2_ge hrot0_err (norm_nonneg _) (by positivity)
              _ = ((Nat.mul P.tn2 EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
                  rw [natMul_eq, Nat.cast_mul]; ring
          have hlow := (abs_le.mp h0err).1
          have hv := htb.hval
          simp only [u, Complex.ofReal_zero, zero_mul, add_zero] at hlow ⊢
          linarith,
        hg0 := by dsimp only [addSameBodyChord]; change |htb.G 0 + 0 - _| ≤ _; simpa using htb.hg0,
        hg1 := by dsimp only [addSameBodyChord]; change |htb.G 1 + 0 - _| ≤ _; simpa using htb.hg1,
        hg2 := by
          right; refine ⟨hlk_ne, ?_⟩
          rcases htb.hg2 with ⟨hlk, _⟩ | ⟨_, hprev⟩
          · exact absurd hlk hlk_ne
          · dsimp only [addSameBodyChord]
            rw [int_to_div_W2_add hg2.1, natAdd_eq, Nat.cast_add, add_div]
            exact abs_add_err hprev hg2_ex,
        hg3 := by
          right; refine ⟨hlk_ne, ?_⟩
          rcases htb.hg3 with ⟨hlk, _⟩ | ⟨_, hprev⟩
          · exact absurd hlk hlk_ne
          · dsimp only [addSameBodyChord]
            rw [int_to_div_W2_sub hg3.1, natAdd_eq, Nat.cast_add, add_div]
            have h := abs_add_err hprev hg3_ex
            change |(htb.G 3 + -(u 0).re) - _| ≤ _
            simpa [sub_eq_add_neg] using h,
        hg4 := by
          right; refine ⟨hlk_ne, ?_⟩
          rcases htb.hg4 with ⟨hlk, _⟩ | ⟨_, hprev⟩
          · exact absurd hlk hlk_ne
          · dsimp only [addSameBodyChord]
            rw [int_to_div_W2_add hg4.1, natAdd_eq, Nat.cast_add, add_div]
            exact abs_add_err hprev hg4_ex,
        hg5 := by dsimp only [addSameBodyChord]; change lk ≠ .l2 ∧ htb.G 5 + 0 = 0 ∨ _; simpa using htb.hg5,
        hg6 := by dsimp only [addSameBodyChord]; change lk ≠ .l2 ∧ htb.G 6 + 0 = 0 ∨ _; simpa using htb.hg6,
        hg7 := by dsimp only [addSameBodyChord]; change lk ≠ .l2 ∧ htb.G 7 + 0 = 0 ∨ _; simpa using htb.hg7,
        hH44 := fun hne s hs => by
          dsimp only [addSameBodyChord]
          rw [int_to_div_W2_sub hh44.1, natAdd_eq, Nat.cast_add, add_div]
          have h1 := htb.hH44 hne s hs
          have h2 : |(-cross2 (t5s s) (u s)) - (-(tcr.toInt : ℝ) / (W_INT : ℝ) ^ 2)| ≤
              (sameBodyCrad P .b5 wx wy : ℝ) / (W_INT : ℝ) ^ 2 := by
            rw [neg_div, htcr_eq, show -cross2 (t5s s) (u s) - -cross2 c.t5 rwApp =
                -(cross2 (t5s s) (u s) - cross2 c.t5 rwApp) by ring, abs_neg]
            exact hcrad_core s hs
          have h := abs_add_err h1 h2
          simpa [sub_eq_add_neg, neg_div] using h,
        hH24 := fun hne s hs => by
          dsimp only [addSameBodyChord]
          rw [int_to_div_W2_add hh24.1, natAdd_eq, Nat.cast_add, add_div]
          have h2 : |(u s).re - ((rwx.toInt * (W_INT : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤
              (hrwW : ℝ) / (W_INT : ℝ) ^ 2 := by
            have hA : ((rwx.toInt * (W_INT : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 = rwApp.re := by
              simp only [rwApp, SInt.toReal]; push_cast; field_simp [ne_of_gt hW_pos]
            have hB : (hrwW : ℝ) / (W_INT : ℝ) ^ 2 = (hrwE : ℝ) / (W_INT : ℝ) := by
              dsimp only [hrwW]; rw [natMul_eq, Nat.cast_mul]; field_simp [ne_of_gt hW_pos]
            rw [hA, hB, show (u s).re - rwApp.re = (u s - rwApp).re by simp]
            exact le_trans (Complex.abs_re_le_norm _) (hrw_seg s hs)
          exact abs_add_err (htb.hH24 hne s hs) h2,
        hH34 := fun hne s hs => by
          dsimp only [addSameBodyChord]
          rw [int_to_div_W2_add hh34.1, natAdd_eq, Nat.cast_add, add_div]
          have h2 : |(u s).im - ((rwy.toInt * (W_INT : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤
              (hrwW : ℝ) / (W_INT : ℝ) ^ 2 := by
            have hA : ((rwy.toInt * (W_INT : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 = rwApp.im := by
              simp only [rwApp, SInt.toReal]; push_cast; field_simp [ne_of_gt hW_pos]
            have hB : (hrwW : ℝ) / (W_INT : ℝ) ^ 2 = (hrwE : ℝ) / (W_INT : ℝ) := by
              dsimp only [hrwW]; rw [natMul_eq, Nat.cast_mul]; field_simp [ne_of_gt hW_pos]
            rw [hA, hB, show (u s).im - rwApp.im = (u s - rwApp).im by simp]
            exact le_trans (Complex.abs_im_le_norm _) (hrw_seg s hs)
          exact abs_add_err (htb.hH34 hne s hs) h2,
        hH03 := htb.hH03, hH12 := htb.hH12, hH04 := htb.hH04, hH14 := htb.hH14,
        hH77 := htb.hH77, hH57 := htb.hH57, hH67 := htb.hH67,
        hH06 := htb.hH06, hH15 := htb.hH15, hH07 := htb.hH07, hH17 := htb.hH17,
        hH26 := htb.hH26, hH35 := htb.hH35, hH27 := htb.hH27, hH37 := htb.hH37,
        hH45 := htb.hH45, hH46 := htb.hH46, hH47 := htb.hH47 },
      ⟨{ valLb := hval.2,
         g0 := hcap_acc.g0.mono (Nat.le_succ _), g1 := hcap_acc.g1.mono (Nat.le_succ _),
         g2 := hg2.2, g3 := hg3.2, g4 := hg4.2,
         g5 := hcap_acc.g5.mono (Nat.le_succ _), g6 := hcap_acc.g6.mono (Nat.le_succ _), g7 := hcap_acc.g7.mono (Nat.le_succ _),
         h44 := hh44.2, h24 := hh24.2, h34 := hh34.2,
         h03 := hcap_acc.h03.mono (Nat.le_succ _), h12 := hcap_acc.h12.mono (Nat.le_succ _),
         h04 := hcap_acc.h04.mono (Nat.le_succ _), h14 := hcap_acc.h14.mono (Nat.le_succ _),
         h77 := hcap_acc.h77.mono (Nat.le_succ _), h57 := hcap_acc.h57.mono (Nat.le_succ _), h67 := hcap_acc.h67.mono (Nat.le_succ _),
         h06 := hcap_acc.h06.mono (Nat.le_succ _), h15 := hcap_acc.h15.mono (Nat.le_succ _),
         h07 := hcap_acc.h07.mono (Nat.le_succ _), h17 := hcap_acc.h17.mono (Nat.le_succ _),
         h26 := hcap_acc.h26.mono (Nat.le_succ _), h35 := hcap_acc.h35.mono (Nat.le_succ _),
         h27 := hcap_acc.h27.mono (Nat.le_succ _), h37 := hcap_acc.h37.mono (Nat.le_succ _),
         h45 := hcap_acc.h45.mono (Nat.le_succ _), h46 := hcap_acc.h46.mono (Nat.le_succ _), h47 := hcap_acc.h47.mono (Nat.le_succ _) }⟩,
      ⟨fun s hs => by rw [haddVal_eq]; dsimp only [bodyT, bodyDT, bodyPhi, bodyDPhi]; rw [add_sub_add_left_eq_sub]; exact hcrad_core s hs⟩⟩
  | b7 =>
    have hlk_eq : lk = .l2 := by cases lk <;> simp [bodyAllowed] at hallow ⊢
    set tcr := sCross P.tx3 P.ty3 rwx rwy
    set tdot := sAdd (sMul P.tx3 rwx) (sMul P.ty3 rwy)
    set hrwE := Nat.add (ceilDivPos (Nat.mul wn P.hphi3) W_INT) EPS_ROT
    set hrwW := Nat.mul hrwE W_INT
    have htcr_mag : tcr.mag ≤ CAP_UNIT := by
      have h1 : tcr.mag ≤ 2 * ((W_INT / 4) * (2 * W_INT)) :=
        sCross_mag_le hP.tx3_mag hP.ty3_mag hrmag.1 hrmag.2
      rw [hW_val] at h1; rw [hU_val]; omega
    have htdot_mag : tdot.mag ≤ CAP_UNIT := by
      have h1 : tdot.mag ≤ (W_INT / 4) * (2 * W_INT) + (W_INT / 4) * (2 * W_INT) :=
        sAdd_mag_le (sMul_mag_le hP.tx3_mag hrmag.1) (sMul_mag_le hP.ty3_mag hrmag.2)
      rw [hW_val] at h1; rw [hU_val]; omega
    have htnE : Nat.mul P.tn3 EPS_ROT ≤ 1000000000 := by
      have h1 := hP.tn3_le; rw [hW_val] at h1; rw [natMul_eq, hE_val]; omega
    have hval := hcap_acc.valLb.addS_subNat (s := addVal) (n := Nat.mul P.tn3 EPS_ROT) hcap (by rw [hU_val]; omega)
    have hg5 := hcap_acc.g5.addSMul hcap hrw_mul_W.2
    have hg6 := hcap_acc.g6.subSMul hcap hrw_mul_W.1
    have hg7 := hcap_acc.g7.addS hcap htdot_mag
    have hh77 := hcap_acc.h77.subS hcap htcr_mag
    have hh57 := hcap_acc.h57.addSMul hcap hrw_mul_W.1
    have hh67 := hcap_acc.h67.addSMul hcap hrw_mul_W.2
    have hrot0_err : ‖unitVec c.phi7 * w - rwApp‖ ≤ (EPS_ROT : ℝ) / (W_INT : ℝ) := by
      rw [norm_sub_rev]; simpa [rotVec, rwApp, rwx, rwy, w] using hrot.2.2
    have hrwApp_norm : ‖rwApp‖ ≤ ((Nat.add wn EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) := by
      have htri : ‖rwApp‖ ≤ ‖unitVec c.phi7 * w - rwApp‖ + ‖unitVec c.phi7 * w‖ := by
        simpa [sub_add_cancel, norm_sub_rev] using norm_add_le (rwApp - unitVec c.phi7 * w) (unitVec c.phi7 * w)
      rw [norm_mul, norm_unitVec, one_mul] at htri
      rw [natAdd_eq, Nat.cast_add, add_div]; linarith
    have hrw_seg : ∀ s ∈ Icc (0 : ℝ) 1,
        ‖unitVec (c.phi7 + s * δ 7) * w - rwApp‖ ≤ (hrwE : ℝ) / (W_INT : ℝ) := fun s hs => by
      have htri : ‖unitVec (c.phi7 + s * δ 7) * w - rwApp‖ ≤
          ‖unitVec (c.phi7 + s * δ 7) * w - unitVec c.phi7 * w‖ + ‖unitVec c.phi7 * w - rwApp‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le
          (unitVec (c.phi7 + s * δ 7) * w - unitVec c.phi7 * w) (unitVec c.phi7 * w - rwApp)
      have hstep := unitVec_rot_step_err (φ := c.phi7) (dφ := δ 7) (q := w) hs
      have hd7 : |δ 7| ≤ (P.hphi3 : ℝ) / (W_INT : ℝ) := by rw [← hP.h7_eq]; exact hP.d7_le
      have hmul : |δ 7| * ‖w‖ ≤ (((Nat.mul wn P.hphi3 : Nat) : ℝ) / (W_INT : ℝ)) / (W_INT : ℝ) := by
        have h1 := mul_le_mul hd7 hwn_ge (norm_nonneg w) (by positivity)
        have h2 : ((P.hphi3 : ℝ) / (W_INT : ℝ)) * ((wn : ℝ) / (W_INT : ℝ)) =
            (((Nat.mul wn P.hphi3 : Nat) : ℝ) / (W_INT : ℝ)) / (W_INT : ℝ) := by
          simp only [natMul_eq, Nat.cast_mul]; ring
        linarith
      have hceil := ceilDivPos_ge (a := Nat.mul wn P.hphi3) hW_nat
      have hstep2 : ‖unitVec (c.phi7 + s * δ 7) * w - unitVec c.phi7 * w‖ ≤
          (ceilDivPos (Nat.mul wn P.hphi3) W_INT : ℝ) / (W_INT : ℝ) :=
        le_trans hstep (le_trans hmul (div_le_div_of_nonneg_right hceil (le_of_lt hW_pos)))
      dsimp only [hrwE]; rw [natAdd_eq, Nat.cast_add, add_div]; linarith
    have htcr_eq : (tcr.toInt : ℝ) / (W_INT : ℝ) ^ 2 = cross2 c.t7 rwApp := by
      have h1 : (tcr.toInt : ℝ) = tcr.toReal := rfl
      rw [h1]; dsimp only [tcr]
      rw [SInt.toReal_sCross]
      simp only [cross2, rwApp, Param8D.t7, ← hP.tx3_eq, ← hP.ty3_eq]; ring
    have htdot_eq : (tdot.toInt : ℝ) / (W_INT : ℝ) ^ 2 = cross2 c.t7 (Complex.I * rwApp) := by
      have h1 : (tdot.toInt : ℝ) = tdot.toReal := rfl
      rw [h1]; dsimp only [tdot]
      rw [SInt.toReal_sAdd, SInt.toReal_sMul, SInt.toReal_sMul]
      simp only [cross2, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
                 rwApp, Param8D.t7, ← hP.tx3_eq, ← hP.ty3_eq]; ring
    have hcrad_core : ∀ s ∈ Icc (0 : ℝ) 1,
        |cross2 (c.t7 + (s : ℂ) * ⟨δ 5, δ 6⟩) (unitVec (c.phi7 + s * δ 7) * w) - cross2 c.t7 rwApp| ≤
          (sameBodyCrad P .b7 wx wy : ℝ) / (W_INT : ℝ) ^ 2 := fun s hs => by
      have hdt : ‖(c.t7 + (s : ℂ) * ⟨δ 5, δ 6⟩) - c.t7‖ ≤ (P.hxy3 : ℝ) / (W_INT : ℝ) := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        have h1 := hP.hxy3_ge
        nlinarith only [hs.2, h1, norm_nonneg (⟨δ 5, δ 6⟩ : ℂ)]
      have h := cross2_approx_err hP.tn3_ge hrwApp_norm hdt (hrw_seg s hs)
      have hrhs : (P.tn3 : ℝ) / (W_INT : ℝ) * ((hrwE : ℝ) / (W_INT : ℝ)) +
          ((Nat.add wn EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) * ((P.hxy3 : ℝ) / (W_INT : ℝ)) +
          (P.hxy3 : ℝ) / (W_INT : ℝ) * ((hrwE : ℝ) / (W_INT : ℝ)) =
          (sameBodyCrad P .b7 wx wy : ℝ) / (W_INT : ℝ) ^ 2 := by
        simp only [sameBodyCrad, wn, hrwE, natAdd_eq, natMul_eq, Nat.cast_add, Nat.cast_mul]; ring
      rw [← hrhs]; exact h
    have hder := cross2_bilinear_derivs c.t7 ⟨δ 5, δ 6⟩ 0 0 0 w 0 0 c.phi7 (δ 7)
    set u : ℝ → ℂ := fun s => unitVec (c.phi7 + s * δ 7) * w
    set t7s : ℝ → ℂ := fun s => c.t7 + (s : ℂ) * ⟨δ 5, δ 6⟩
    have hch_eq : (fun s : ℝ => c0 + cross2 (t7s s) (u s)) =
        fun s : ℝ => c0 + cross2 (c.t7 + (s : ℂ) * ⟨δ 5, δ 6⟩ + unitVec ((0 : ℝ) + s * 0) * 0)
          (0 + (s : ℂ) * 0 + unitVec (c.phi7 + s * δ 7) * w) := by ext s; simp [t7s, u]
    have hf1_ch : ∀ s, HasDerivAt (fun s : ℝ => c0 + cross2 (t7s s) (u s))
        (cross2 ⟨δ 5, δ 6⟩ (u s) + cross2 (t7s s) (Complex.I * (δ 7 : ℂ) * u s)) s := fun s => by
      rw [hch_eq]
      have hd := (hder.1 s).const_add c0
      have hring : cross2 ((⟨δ 5, δ 6⟩ : ℂ) + Complex.I * ((0 : ℝ) : ℂ) * (unitVec ((0 : ℝ) + s * 0) * 0))
            (0 + (s : ℂ) * 0 + unitVec (c.phi7 + s * δ 7) * w) +
          cross2 (c.t7 + (s : ℂ) * ⟨δ 5, δ 6⟩ + unitVec ((0 : ℝ) + s * 0) * 0)
            (0 + Complex.I * (δ 7 : ℂ) * (unitVec (c.phi7 + s * δ 7) * w)) =
          cross2 ⟨δ 5, δ 6⟩ (u s) + cross2 (t7s s) (Complex.I * (δ 7 : ℂ) * u s) := by simp [t7s, u]
      rw [hring] at hd; exact hd
    have hf2_ch : ∀ s, HasDerivAt (fun s : ℝ => cross2 ⟨δ 5, δ 6⟩ (u s) + cross2 (t7s s) (Complex.I * (δ 7 : ℂ) * u s))
        ((-cross2 (t7s s) (u s)) * (δ 7) ^ 2 + 2 * ((u s).re * (δ 5 * δ 7) + (u s).im * (δ 6 * δ 7))) s := fun s => by
      have hd := hder.2 s
      have heq_fn : (fun s : ℝ => cross2 ⟨δ 5, δ 6⟩ (u s) + cross2 (t7s s) (Complex.I * (δ 7 : ℂ) * u s)) =
          fun s : ℝ => cross2 ((⟨δ 5, δ 6⟩ : ℂ) + Complex.I * ((0 : ℝ) : ℂ) * (unitVec ((0 : ℝ) + s * 0) * 0))
            (0 + (s : ℂ) * 0 + unitVec (c.phi7 + s * δ 7) * w) +
          cross2 (c.t7 + (s : ℂ) * ⟨δ 5, δ 6⟩ + unitVec ((0 : ℝ) + s * 0) * 0)
            (0 + Complex.I * (δ 7 : ℂ) * (unitVec (c.phi7 + s * δ 7) * w)) := by ext t; simp [t7s, u]
      rw [heq_fn]
      have hring : cross2 (-((((0 : ℝ) ^ 2 : ℝ) : ℂ)) * (unitVec ((0 : ℝ) + s * 0) * 0))
            (0 + (s : ℂ) * 0 + unitVec (c.phi7 + s * δ 7) * w) +
          2 * cross2 ((⟨δ 5, δ 6⟩ : ℂ) + Complex.I * ((0 : ℝ) : ℂ) * (unitVec ((0 : ℝ) + s * 0) * 0))
            (0 + Complex.I * (δ 7 : ℂ) * (unitVec (c.phi7 + s * δ 7) * w)) +
          cross2 (c.t7 + (s : ℂ) * ⟨δ 5, δ 6⟩ + unitVec ((0 : ℝ) + s * 0) * 0)
            (-((((δ 7) ^ 2 : ℝ) : ℂ)) * (unitVec (c.phi7 + s * δ 7) * w)) =
          (-cross2 (t7s s) (u s)) * (δ 7) ^ 2 + 2 * ((u s).re * (δ 5 * δ 7) + (u s).im * (δ 6 * δ 7)) := by
        simp only [t7s, u, Complex.ofReal_zero, zero_mul, add_zero, zero_add, mul_zero,
                   cross2, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
                   Complex.I_re, Complex.I_im,
                   Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
                   Complex.zero_re, Complex.zero_im, neg_zero]
        ring
      rw [hring] at hd; exact hd
    have hg5_ex : |(u 0).im - ((rwy.toInt * (W_INT : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤
        ((Nat.mul EPS_ROT W_INT : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
      have h1 : ((rwy.toInt * (W_INT : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 = rwApp.im := by
        simp only [rwApp, SInt.toReal]; push_cast; field_simp [ne_of_gt hW_pos]
      have h2 : ((Nat.mul EPS_ROT W_INT : Nat) : ℝ) / (W_INT : ℝ) ^ 2 = (EPS_ROT : ℝ) / (W_INT : ℝ) := by
        rw [natMul_eq, Nat.cast_mul]; field_simp [ne_of_gt hW_pos]
      rw [h1, h2]
      have : (u 0).im - rwApp.im = (unitVec c.phi7 * w - rwApp).im := by simp [u]
      rw [this]; exact le_trans (Complex.abs_im_le_norm _) hrot0_err
    have hg6_ex : |(-(u 0).re) - (-(((rwx.toInt * (W_INT : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2))| ≤
        ((Nat.mul EPS_ROT W_INT : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
      have h1 : ((rwx.toInt * (W_INT : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 = rwApp.re := by
        simp only [rwApp, SInt.toReal]; push_cast; field_simp [ne_of_gt hW_pos]
      have h2 : ((Nat.mul EPS_ROT W_INT : Nat) : ℝ) / (W_INT : ℝ) ^ 2 = (EPS_ROT : ℝ) / (W_INT : ℝ) := by
        rw [natMul_eq, Nat.cast_mul]; field_simp [ne_of_gt hW_pos]
      rw [h1, h2]
      have : -(u 0).re - -rwApp.re = -(unitVec c.phi7 * w - rwApp).re := by simp [u]; ring
      rw [this, abs_neg]; exact le_trans (Complex.abs_re_le_norm _) hrot0_err
    have hg7_ex : |cross2 c.t7 (Complex.I * u 0) - (tdot.toInt : ℝ) / (W_INT : ℝ) ^ 2| ≤
        ((Nat.mul P.tn3 EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
      rw [htdot_eq]
      have hdiff : cross2 c.t7 (Complex.I * u 0) - cross2 c.t7 (Complex.I * rwApp) =
          cross2 c.t7 (Complex.I * (unitVec c.phi7 * w - rwApp)) := by
        simp only [u, zero_mul, add_zero, cross2, Complex.mul_re, Complex.mul_im,
                   Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im]; ring
      rw [hdiff]
      calc |cross2 c.t7 (Complex.I * (unitVec c.phi7 * w - rwApp))|
          ≤ ‖c.t7‖ * ‖Complex.I * (unitVec c.phi7 * w - rwApp)‖ := cross2_le_norm_mul _ _
        _ = ‖c.t7‖ * ‖unitVec c.phi7 * w - rwApp‖ := by rw [norm_mul, Complex.norm_I, one_mul]
        _ ≤ ((P.tn3 : ℝ) / (W_INT : ℝ)) * ((EPS_ROT : ℝ) / (W_INT : ℝ)) :=
            mul_le_mul hP.tn3_ge hrot0_err (norm_nonneg _) (by positivity)
        _ = ((Nat.mul P.tn3 EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
            rw [natMul_eq, Nat.cast_mul]; ring
    refine ⟨
      { f' := fun s => htb.f' s + (cross2 ⟨δ 5, δ 6⟩ (u s) + cross2 (t7s s) (Complex.I * (δ 7 : ℂ) * u s)),
        f'' := fun s => htb.f'' s + ((-cross2 (t7s s) (u s)) * (δ 7) ^ 2 +
          2 * ((u s).re * (δ 5 * δ 7) + (u s).im * (δ 6 * δ 7))),
        hf1 := fun s hs => (htb.hf1 s hs).add (hf1_ch s),
        hf2 := fun s hs => (htb.hf2 s hs).add (hf2_ch s),
        G := fun k => htb.G k + (match k.1 with
          | 5 => (u 0).im | 6 => -(u 0).re | 7 => cross2 c.t7 (Complex.I * u 0) | _ => 0),
        hf'0 := by
          simp_rw [add_mul]; rw [Finset.sum_add_distrib, htb.hf'0]; congr 1
          simp [Fin.sum_univ_eight, t7s, cross2]; ring,
        H44 := htb.H44, H24 := htb.H24, H34 := htb.H34,
        H03 := htb.H03, H12 := htb.H12, H04 := htb.H04, H14 := htb.H14,
        H77 := fun s => htb.H77 s + (-cross2 (t7s s) (u s)),
        H57 := fun s => htb.H57 s + (u s).re,
        H67 := fun s => htb.H67 s + (u s).im,
        H06 := htb.H06, H15 := htb.H15, H07 := htb.H07, H17 := htb.H17,
        H26 := htb.H26, H35 := htb.H35, H27 := htb.H27, H37 := htb.H37,
        H45 := htb.H45, H46 := htb.H46, H47 := htb.H47,
        hf'' := fun s hs => by
          rw [htb.hf'' s hs]; cases lk with | l2 => ring | _ => exact False.elim (by cases hlk_eq),
        hval := by
          dsimp only [addSameBodyChord, bodyT, bodyDT, bodyPhi, bodyDPhi]
          have h1 : (((Nat.sub (bAddS acc.valLb addVal) (Nat.mul P.tn3 EPS_ROT) : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 =
              (((acc.valLb : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 +
              addVal.toReal / (W_INT : ℝ) ^ 2 - ((Nat.mul P.tn3 EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
            rw [hval.1]; simp only [SInt.toReal]; push_cast; ring
          rw [h1, haddVal_eq]; dsimp only [bodyT]
          have h0err : |cross2 c.t7 (u 0) - cross2 c.t7 rwApp| ≤ ((Nat.mul P.tn3 EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
            have hdiff : cross2 c.t7 (u 0) - cross2 c.t7 rwApp = cross2 c.t7 (unitVec c.phi7 * w - rwApp) := by
              simp only [u, zero_mul, add_zero, cross2, Complex.sub_re, Complex.sub_im]; ring
            rw [hdiff]
            calc |cross2 c.t7 (unitVec c.phi7 * w - rwApp)|
                ≤ ‖c.t7‖ * ‖unitVec c.phi7 * w - rwApp‖ := cross2_le_norm_mul _ _
              _ ≤ ((P.tn3 : ℝ) / (W_INT : ℝ)) * ((EPS_ROT : ℝ) / (W_INT : ℝ)) :=
                  mul_le_mul hP.tn3_ge hrot0_err (norm_nonneg _) (by positivity)
              _ = ((Nat.mul P.tn3 EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
                  rw [natMul_eq, Nat.cast_mul]; ring
          have hlow := (abs_le.mp h0err).1
          have hv := htb.hval
          simp only [u, Complex.ofReal_zero, zero_mul, add_zero] at hlow ⊢
          linarith,
        hg0 := by dsimp only [addSameBodyChord]; change |htb.G 0 + 0 - _| ≤ _; simpa using htb.hg0,
        hg1 := by dsimp only [addSameBodyChord]; change |htb.G 1 + 0 - _| ≤ _; simpa using htb.hg1,
        hg2 := by dsimp only [addSameBodyChord]; change lk = .l0 ∧ htb.G 2 + 0 = 0 ∨ _; simpa using htb.hg2,
        hg3 := by dsimp only [addSameBodyChord]; change lk = .l0 ∧ htb.G 3 + 0 = 0 ∨ _; simpa using htb.hg3,
        hg4 := by dsimp only [addSameBodyChord]; change lk = .l0 ∧ htb.G 4 + 0 = 0 ∨ _; simpa using htb.hg4,
        hg5 := by
          right; refine ⟨hlk_eq, ?_⟩
          rcases htb.hg5 with ⟨hne, _⟩ | ⟨_, hprev⟩
          · exact absurd hlk_eq hne
          · dsimp only [addSameBodyChord]
            rw [int_to_div_W2_add hg5.1, natAdd_eq, Nat.cast_add, add_div]
            exact abs_add_err hprev hg5_ex,
        hg6 := by
          right; refine ⟨hlk_eq, ?_⟩
          rcases htb.hg6 with ⟨hne, _⟩ | ⟨_, hprev⟩
          · exact absurd hlk_eq hne
          · dsimp only [addSameBodyChord]
            rw [int_to_div_W2_sub hg6.1, natAdd_eq, Nat.cast_add, add_div]
            have h := abs_add_err hprev hg6_ex
            change |(htb.G 6 + -(u 0).re) - _| ≤ _
            simpa [sub_eq_add_neg] using h,
        hg7 := by
          right; refine ⟨hlk_eq, ?_⟩
          rcases htb.hg7 with ⟨hne, _⟩ | ⟨_, hprev⟩
          · exact absurd hlk_eq hne
          · dsimp only [addSameBodyChord]
            rw [int_to_div_W2_add hg7.1, natAdd_eq, Nat.cast_add, add_div]
            exact abs_add_err hprev hg7_ex,
        hH44 := htb.hH44, hH24 := htb.hH24, hH34 := htb.hH34,
        hH03 := htb.hH03, hH12 := htb.hH12, hH04 := htb.hH04, hH14 := htb.hH14,
        hH77 := fun hlk s hs => by
          dsimp only [addSameBodyChord]
          rw [int_to_div_W2_sub hh77.1, natAdd_eq, Nat.cast_add, add_div]
          have h1 := htb.hH77 hlk s hs
          have h2 : |(-cross2 (t7s s) (u s)) - (-(tcr.toInt : ℝ) / (W_INT : ℝ) ^ 2)| ≤
              (sameBodyCrad P .b7 wx wy : ℝ) / (W_INT : ℝ) ^ 2 := by
            rw [neg_div, htcr_eq, show -cross2 (t7s s) (u s) - -cross2 c.t7 rwApp =
                -(cross2 (t7s s) (u s) - cross2 c.t7 rwApp) by ring, abs_neg]
            exact hcrad_core s hs
          have h := abs_add_err h1 h2
          simpa [sub_eq_add_neg, neg_div] using h,
        hH57 := fun hlk s hs => by
          dsimp only [addSameBodyChord]
          rw [int_to_div_W2_add hh57.1, natAdd_eq, Nat.cast_add, add_div]
          have h2 : |(u s).re - ((rwx.toInt * (W_INT : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤
              (hrwW : ℝ) / (W_INT : ℝ) ^ 2 := by
            have hA : ((rwx.toInt * (W_INT : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 = rwApp.re := by
              simp only [rwApp, SInt.toReal]; push_cast; field_simp [ne_of_gt hW_pos]
            have hB : (hrwW : ℝ) / (W_INT : ℝ) ^ 2 = (hrwE : ℝ) / (W_INT : ℝ) := by
              dsimp only [hrwW]; rw [natMul_eq, Nat.cast_mul]; field_simp [ne_of_gt hW_pos]
            rw [hA, hB, show (u s).re - rwApp.re = (u s - rwApp).re by simp]
            exact le_trans (Complex.abs_re_le_norm _) (hrw_seg s hs)
          exact abs_add_err (htb.hH57 hlk s hs) h2,
        hH67 := fun hlk s hs => by
          dsimp only [addSameBodyChord]
          rw [int_to_div_W2_add hh67.1, natAdd_eq, Nat.cast_add, add_div]
          have h2 : |(u s).im - ((rwy.toInt * (W_INT : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤
              (hrwW : ℝ) / (W_INT : ℝ) ^ 2 := by
            have hA : ((rwy.toInt * (W_INT : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 = rwApp.im := by
              simp only [rwApp, SInt.toReal]; push_cast; field_simp [ne_of_gt hW_pos]
            have hB : (hrwW : ℝ) / (W_INT : ℝ) ^ 2 = (hrwE : ℝ) / (W_INT : ℝ) := by
              dsimp only [hrwW]; rw [natMul_eq, Nat.cast_mul]; field_simp [ne_of_gt hW_pos]
            rw [hA, hB, show (u s).im - rwApp.im = (u s - rwApp).im by simp]
            exact le_trans (Complex.abs_im_le_norm _) (hrw_seg s hs)
          exact abs_add_err (htb.hH67 hlk s hs) h2,
        hH06 := htb.hH06, hH15 := htb.hH15, hH07 := htb.hH07, hH17 := htb.hH17,
        hH26 := htb.hH26, hH35 := htb.hH35, hH27 := htb.hH27, hH37 := htb.hH37,
        hH45 := htb.hH45, hH46 := htb.hH46, hH47 := htb.hH47 },
      ⟨{ valLb := hval.2,
         g0 := hcap_acc.g0.mono (Nat.le_succ _), g1 := hcap_acc.g1.mono (Nat.le_succ _),
         g2 := hcap_acc.g2.mono (Nat.le_succ _), g3 := hcap_acc.g3.mono (Nat.le_succ _), g4 := hcap_acc.g4.mono (Nat.le_succ _),
         g5 := hg5.2, g6 := hg6.2, g7 := hg7.2,
         h44 := hcap_acc.h44.mono (Nat.le_succ _), h24 := hcap_acc.h24.mono (Nat.le_succ _), h34 := hcap_acc.h34.mono (Nat.le_succ _),
         h03 := hcap_acc.h03.mono (Nat.le_succ _), h12 := hcap_acc.h12.mono (Nat.le_succ _),
         h04 := hcap_acc.h04.mono (Nat.le_succ _), h14 := hcap_acc.h14.mono (Nat.le_succ _),
         h77 := hh77.2, h57 := hh57.2, h67 := hh67.2,
         h06 := hcap_acc.h06.mono (Nat.le_succ _), h15 := hcap_acc.h15.mono (Nat.le_succ _),
         h07 := hcap_acc.h07.mono (Nat.le_succ _), h17 := hcap_acc.h17.mono (Nat.le_succ _),
         h26 := hcap_acc.h26.mono (Nat.le_succ _), h35 := hcap_acc.h35.mono (Nat.le_succ _),
         h27 := hcap_acc.h27.mono (Nat.le_succ _), h37 := hcap_acc.h37.mono (Nat.le_succ _),
         h45 := hcap_acc.h45.mono (Nat.le_succ _), h46 := hcap_acc.h46.mono (Nat.le_succ _), h47 := hcap_acc.h47.mono (Nat.le_succ _) }⟩,
      ⟨fun s hs => by rw [haddVal_eq]; dsimp only [bodyT, bodyDT, bodyPhi, bodyDPhi]; rw [add_sub_add_left_eq_sub]; exact hcrad_core s hs⟩⟩

-- ============================================================================
-- Section 3B: Cross-Body Bridge Soundness (`crossBridge_sound`)
-- ============================================================================

private lemma bodyAllowed_b5_ne_l0 {lk : LeafK} (h : bodyAllowed lk .b5 = true) : lk ≠ .l0 := by
  intro heq; subst heq; simp [bodyAllowed] at h

private lemma bodyAllowed_b7_eq_l2 {lk : LeafK} (h : bodyAllowed lk .b7 = true) : lk = .l2 := by
  cases lk <;> simp [bodyAllowed] at h ⊢

/-- Helper: shifted real difference for `bAddSMul` with `W_INT`. -/
private lemma mul_W_div_W2 (s : SInt) :
    ((s.toInt * (W_INT : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 = s.toReal / (W_INT : ℝ) := by
  have hW : (W_INT : ℝ) ≠ 0 := by unfold W_INT; norm_num
  simp only [SInt.toReal]; push_cast; field_simp [hW]

private lemma W_mul_nat_div_W2 (e : Nat) :
    ((Nat.mul W_INT e : Nat) : ℝ) / (W_INT : ℝ) ^ 2 = (e : ℝ) / (W_INT : ℝ) := by
  have hW : (W_INT : ℝ) ≠ 0 := by unfold W_INT; norm_num
  rw [natMul_eq, Nat.cast_mul]; field_simp [hW]

private lemma cross_sNeg_left_eq (rx ry Yx Yy : SInt) :
    ((sCross (sNeg rx) (sNeg ry) Yx Yy).toInt : ℝ) / (W_INT : ℝ) ^ 2 =
      cross2 (-(⟨rx.toReal / (W_INT : ℝ), ry.toReal / (W_INT : ℝ)⟩ : ℂ))
             (⟨Yx.toReal / (W_INT : ℝ), Yy.toReal / (W_INT : ℝ)⟩ : ℂ) := by
  have h : ((sCross (sNeg rx) (sNeg ry) Yx Yy).toInt : ℝ) = (sCross (sNeg rx) (sNeg ry) Yx Yy).toReal := rfl
  rw [h, SInt.toReal_sCross]
  simp only [SInt.toReal, SInt.toInt_sNeg, Int.cast_neg, cross2, Complex.neg_re, Complex.neg_im]; ring

private lemma cross_sNeg_right_eq (Xx Xy rx ry : SInt) :
    ((sCross Xx Xy (sNeg rx) (sNeg ry)).toInt : ℝ) / (W_INT : ℝ) ^ 2 =
      cross2 (⟨Xx.toReal / (W_INT : ℝ), Xy.toReal / (W_INT : ℝ)⟩ : ℂ)
             (-(⟨rx.toReal / (W_INT : ℝ), ry.toReal / (W_INT : ℝ)⟩ : ℂ)) := by
  have h : ((sCross Xx Xy (sNeg rx) (sNeg ry)).toInt : ℝ) = (sCross Xx Xy (sNeg rx) (sNeg ry)).toReal := rfl
  rw [h, SInt.toReal_sCross]
  simp only [SInt.toReal, SInt.toInt_sNeg, Int.cast_neg, cross2, Complex.neg_re, Complex.neg_im]; ring

private lemma cross_I_mul_eq (r1x r1y r2x r2y : SInt) :
    ((sCross (sNeg r1y) r1x (sNeg r2y) r2x).toInt : ℝ) / (W_INT : ℝ) ^ 2 =
      cross2 (Complex.I * (⟨r1x.toReal / (W_INT : ℝ), r1y.toReal / (W_INT : ℝ)⟩ : ℂ))
             (Complex.I * (⟨r2x.toReal / (W_INT : ℝ), r2y.toReal / (W_INT : ℝ)⟩ : ℂ)) := by
  have h : ((sCross (sNeg r1y) r1x (sNeg r2y) r2x).toInt : ℝ) = (sCross (sNeg r1y) r1x (sNeg r2y) r2x).toReal := rfl
  rw [h, SInt.toReal_sCross]
  simp only [SInt.toReal, SInt.toInt_sNeg, Int.cast_neg, cross2,
             Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring

private lemma cross_I_left_dot_eq (rx ry Yx Yy : SInt) :
    -(((sMul ry Yy).toInt : ℝ) / (W_INT : ℝ) ^ 2) - (((sMul rx Yx).toInt : ℝ) / (W_INT : ℝ) ^ 2) =
      cross2 (Complex.I * (⟨rx.toReal / (W_INT : ℝ), ry.toReal / (W_INT : ℝ)⟩ : ℂ))
             (⟨Yx.toReal / (W_INT : ℝ), Yy.toReal / (W_INT : ℝ)⟩ : ℂ) := by
  have h1 : ((sMul ry Yy).toInt : ℝ) = (sMul ry Yy).toReal := rfl
  have h2 : ((sMul rx Yx).toInt : ℝ) = (sMul rx Yx).toReal := rfl
  rw [h1, h2, SInt.toReal_sMul, SInt.toReal_sMul]
  simp only [cross2, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring

private lemma cross_I_right_dot_eq (Xx Xy rx ry : SInt) :
    (((sMul Xx rx).toInt : ℝ) / (W_INT : ℝ) ^ 2) + (((sMul Xy ry).toInt : ℝ) / (W_INT : ℝ) ^ 2) =
      cross2 (⟨Xx.toReal / (W_INT : ℝ), Xy.toReal / (W_INT : ℝ)⟩ : ℂ)
             (Complex.I * (⟨rx.toReal / (W_INT : ℝ), ry.toReal / (W_INT : ℝ)⟩ : ℂ)) := by
  have h1 : ((sMul Xx rx).toInt : ℝ) = (sMul Xx rx).toReal := rfl
  have h2 : ((sMul Xy ry).toInt : ℝ) = (sMul Xy ry).toReal := rfl
  rw [h1, h2, SInt.toReal_sMul, SInt.toReal_sMul]
  simp only [cross2, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring

private lemma normUb_3W_le {x y : Nat} (hx : x ≤ 3 * W_INT) (hy : y ≤ 3 * W_INT) :
    normUb x y ≤ 6 * W_INT := by
  unfold normUb; simp only [natBle_true, natAdd_eq, natMul_eq, natDiv_eq]; split <;> omega

private lemma W2_div_W2 : ((W2_INT : Nat) : ℝ) / (W_INT : ℝ) ^ 2 = 1 := by
  have hW2 : (W2_INT : ℝ) = (W_INT : ℝ) ^ 2 := by unfold W2_INT W_INT; norm_num
  have hpos : (W_INT : ℝ) ^ 2 ≠ 0 := by unfold W_INT; norm_num
  rw [hW2, div_self hpos]

private def cbVal (P : Pose8) (b1 b2 : BodyId) (idx1 idx2 valLb : Nat) : Nat :=
  let p1 := bodyGet b1 idx1; let p2 := bodyGet b2 idx2
  let (rq1x, rq1y) := rotVec P b1 p1.qx p1.qy
  let (rq2x, rq2y) := rotVec P b2 p2.qx p2.qy
  let (Xx, Xy) := addTrans P b1 rq1x rq1y
  let (Yx, Yy) := addTrans P b2 rq2x rq2y
  let Xn := normUb Xx.mag Xy.mag; let Yn := normUb Yx.mag Yy.mag
  let eps1 := bodyEps b1; let eps2 := bodyEps b2
  let cv := sCross Xx Xy Yx Yy
  let valErr := Nat.add (Nat.add (Nat.mul Xn eps2) (Nat.mul Yn eps1)) (Nat.mul eps1 eps2)
  Nat.sub (Nat.add valLb cv.mag) valErr

private def cbGb3 (P : Pose8) (b1 b2 : BodyId) (idx1 idx2 : Nat) (g : GradB3) : GradB3 :=
  let p1 := bodyGet b1 idx1; let p2 := bodyGet b2 idx2
  let (rq1x, rq1y) := rotVec P b1 p1.qx p1.qy
  let (rq2x, rq2y) := rotVec P b2 p2.qx p2.qy
  let (Xx, Xy) := addTrans P b1 rq1x rq1y
  let (Yx, Yy) := addTrans P b2 rq2x rq2y
  let eps1 := bodyEps b1; let eps2 := bodyEps b2
  match b1, b2 with
  | .b3, _ => ⟨bAddSMul g.g0 Yy W_INT, bSubSMul g.g1 Yx W_INT,
               Nat.add g.ge0 (Nat.mul W_INT eps2), Nat.add g.ge1 (Nat.mul W_INT eps2)⟩
  | _, .b3 => ⟨bSubSMul g.g0 Xy W_INT, bAddSMul g.g1 Xx W_INT,
               Nat.add g.ge0 (Nat.mul W_INT eps1), Nat.add g.ge1 (Nat.mul W_INT eps1)⟩
  | _, _ => g

private def cbGb5 (P : Pose8) (b1 b2 : BodyId) (idx1 idx2 : Nat) (g : GradB5) : GradB5 :=
  let p1 := bodyGet b1 idx1; let p2 := bodyGet b2 idx2
  let (rq1x, rq1y) := rotVec P b1 p1.qx p1.qy
  let (rq2x, rq2y) := rotVec P b2 p2.qx p2.qy
  let (Xx, Xy) := addTrans P b1 rq1x rq1y
  let (Yx, Yy) := addTrans P b2 rq2x rq2y
  let Xn := normUb Xx.mag Xy.mag; let Yn := normUb Yx.mag Yy.mag
  let eps1 := bodyEps b1; let eps2 := bodyEps b2
  let q1n := bodyQn b1 p1.qr; let q2n := bodyQn b2 p2.qr
  match b1, b2 with
  | .b5, _ =>
    let q1e := Nat.add q1n EPS_ROT
    let ePhi := Nat.add (Nat.add (Nat.mul q1e eps2) (Nat.mul Yn EPS_ROT)) (Nat.mul EPS_ROT eps2)
    ⟨bAddSMul g.g2 Yy W_INT, bSubSMul g.g3 Yx W_INT,
     bSubS (bSubS g.g4 (sMul rq1y Yy)) (sMul rq1x Yx),
     Nat.add g.ge2 (Nat.mul W_INT eps2), Nat.add g.ge3 (Nat.mul W_INT eps2), Nat.add g.ge4 ePhi⟩
  | _, .b5 =>
    let q2e := Nat.add q2n EPS_ROT
    let ePhi := Nat.add (Nat.add (Nat.mul Xn EPS_ROT) (Nat.mul q2e eps1)) (Nat.mul eps1 EPS_ROT)
    ⟨bSubSMul g.g2 Xy W_INT, bAddSMul g.g3 Xx W_INT,
     bAddS (bAddS g.g4 (sMul Xx rq2x)) (sMul Xy rq2y),
     Nat.add g.ge2 (Nat.mul W_INT eps1), Nat.add g.ge3 (Nat.mul W_INT eps1), Nat.add g.ge4 ePhi⟩
  | _, _ => g

private def cbGb7 (P : Pose8) (b1 b2 : BodyId) (idx1 idx2 : Nat) (g : GradB7) : GradB7 :=
  let p1 := bodyGet b1 idx1; let p2 := bodyGet b2 idx2
  let (rq1x, rq1y) := rotVec P b1 p1.qx p1.qy
  let (rq2x, rq2y) := rotVec P b2 p2.qx p2.qy
  let (Xx, Xy) := addTrans P b1 rq1x rq1y
  let (Yx, Yy) := addTrans P b2 rq2x rq2y
  let Xn := normUb Xx.mag Xy.mag; let Yn := normUb Yx.mag Yy.mag
  let eps1 := bodyEps b1; let eps2 := bodyEps b2
  let q1n := bodyQn b1 p1.qr; let q2n := bodyQn b2 p2.qr
  match b1, b2 with
  | .b7, _ =>
    let q1e := Nat.add q1n EPS_ROT
    let ePhi := Nat.add (Nat.add (Nat.mul q1e eps2) (Nat.mul Yn EPS_ROT)) (Nat.mul EPS_ROT eps2)
    ⟨bAddSMul g.g5 Yy W_INT, bSubSMul g.g6 Yx W_INT,
     bSubS (bSubS g.g7 (sMul rq1y Yy)) (sMul rq1x Yx),
     Nat.add g.ge5 (Nat.mul W_INT eps2), Nat.add g.ge6 (Nat.mul W_INT eps2), Nat.add g.ge7 ePhi⟩
  | _, .b7 =>
    let q2e := Nat.add q2n EPS_ROT
    let ePhi := Nat.add (Nat.add (Nat.mul Xn EPS_ROT) (Nat.mul q2e eps1)) (Nat.mul eps1 EPS_ROT)
    ⟨bSubSMul g.g5 Xy W_INT, bAddSMul g.g6 Xx W_INT,
     bAddS (bAddS g.g7 (sMul Xx rq2x)) (sMul Xy rq2y),
     Nat.add g.ge5 (Nat.mul W_INT eps1), Nat.add g.ge6 (Nat.mul W_INT eps1), Nat.add g.ge7 ePhi⟩
  | _, _ => g

private def cbHl1 (P : Pose8) (b1 b2 : BodyId) (idx1 idx2 : Nat) (h : HessL1) : HessL1 :=
  let p1 := bodyGet b1 idx1; let p2 := bodyGet b2 idx2
  let (rq1x, rq1y) := rotVec P b1 p1.qx p1.qy
  let (rq2x, rq2y) := rotVec P b2 p2.qx p2.qy
  let (Xx, Xy) := addTrans P b1 rq1x rq1y
  let (Yx, Yy) := addTrans P b2 rq2x rq2y
  let Xn := normUb Xx.mag Xy.mag; let Yn := normUb Yx.mag Yy.mag
  let q1n := bodyQn b1 p1.qr; let q2n := bodyQn b2 p2.qr
  let rd1 := bodyRd P b1 p1.qr; let rd2 := bodyRd P b2 p2.qr
  let rX := bodyRX P b1 p1.qr; let rY := bodyRX P b2 p2.qr
  match b1, b2 with
  | .b5, .d | .b5, .b7 =>
    let q1e := Nat.add q1n EPS_ROT
    let rD := Nat.add (Nat.add (Nat.mul q1e rY) (Nat.mul Yn rd1)) (Nat.mul rd1 rY)
    ⟨bAddS h.h44 (sCross (sNeg rq1x) (sNeg rq1y) Yx Yy), Nat.add h.r44 rD,
     h.h24, h.h34, h.r24, h.r34, h.h03, h.h12, h.h04, h.h14, h.r04, h.r14⟩
  | .d, .b5 | .b7, .b5 =>
    let q2e := Nat.add q2n EPS_ROT
    let rD := Nat.add (Nat.add (Nat.mul Xn rd2) (Nat.mul q2e rX)) (Nat.mul rX rd2)
    ⟨bAddS h.h44 (sCross Xx Xy (sNeg rq2x) (sNeg rq2y)), Nat.add h.r44 rD,
     h.h24, h.h34, h.r24, h.r34, h.h03, h.h12, h.h04, h.h14, h.r04, h.r14⟩
  | .b3, .b5 =>
    let q2e := Nat.add q2n EPS_ROT
    let rD := Nat.add (Nat.add (Nat.mul Xn rd2) (Nat.mul q2e rX)) (Nat.mul rX rd2)
    let rW := Nat.mul W_INT rd2
    ⟨bAddS h.h44 (sCross Xx Xy (sNeg rq2x) (sNeg rq2y)), Nat.add h.r44 rD,
     h.h24, h.h34, h.r24, h.r34,
     Nat.add h.h03 W2_INT, Nat.sub h.h12 W2_INT,
     bAddSMul h.h04 rq2x W_INT, bAddSMul h.h14 rq2y W_INT,
     Nat.add h.r04 rW, Nat.add h.r14 rW⟩
  | .b5, .b3 =>
    let q1e := Nat.add q1n EPS_ROT
    let rD := Nat.add (Nat.add (Nat.mul q1e rY) (Nat.mul Yn rd1)) (Nat.mul rd1 rY)
    let rW := Nat.mul W_INT rd1
    ⟨bAddS h.h44 (sCross (sNeg rq1x) (sNeg rq1y) Yx Yy), Nat.add h.r44 rD,
     h.h24, h.h34, h.r24, h.r34,
     Nat.sub h.h03 W2_INT, Nat.add h.h12 W2_INT,
     bSubSMul h.h04 rq1x W_INT, bSubSMul h.h14 rq1y W_INT,
     Nat.add h.r04 rW, Nat.add h.r14 rW⟩
  | _, _ => h

private def cbHl2 (P : Pose8) (b1 b2 : BodyId) (idx1 idx2 : Nat) (h : HessL2) : HessL2 :=
  let p1 := bodyGet b1 idx1; let p2 := bodyGet b2 idx2
  let (rq1x, rq1y) := rotVec P b1 p1.qx p1.qy
  let (rq2x, rq2y) := rotVec P b2 p2.qx p2.qy
  let (Xx, Xy) := addTrans P b1 rq1x rq1y
  let (Yx, Yy) := addTrans P b2 rq2x rq2y
  let Xn := normUb Xx.mag Xy.mag; let Yn := normUb Yx.mag Yy.mag
  let q1n := bodyQn b1 p1.qr; let q2n := bodyQn b2 p2.qr
  let rd1 := bodyRd P b1 p1.qr; let rd2 := bodyRd P b2 p2.qr
  let rX := bodyRX P b1 p1.qr; let rY := bodyRX P b2 p2.qr
  match b1, b2 with
  | .b7, .d =>
    let q1e := Nat.add q1n EPS_ROT
    let rD := Nat.add (Nat.add (Nat.mul q1e rY) (Nat.mul Yn rd1)) (Nat.mul rd1 rY)
    ⟨bAddS h.h77 (sCross (sNeg rq1x) (sNeg rq1y) Yx Yy), Nat.add h.r77 rD,
     h.h57, h.h67, h.r57, h.r67, h.h06, h.h15, h.h07, h.h17, h.r07, h.r17,
     h.h26, h.h35, h.h27, h.h37, h.r27, h.r37, h.h45, h.h46, h.h47, h.r45, h.r46, h.r47⟩
  | .d, .b7 =>
    let q2e := Nat.add q2n EPS_ROT
    let rD := Nat.add (Nat.add (Nat.mul Xn rd2) (Nat.mul q2e rX)) (Nat.mul rX rd2)
    ⟨bAddS h.h77 (sCross Xx Xy (sNeg rq2x) (sNeg rq2y)), Nat.add h.r77 rD,
     h.h57, h.h67, h.r57, h.r67, h.h06, h.h15, h.h07, h.h17, h.r07, h.r17,
     h.h26, h.h35, h.h27, h.h37, h.r27, h.r37, h.h45, h.h46, h.h47, h.r45, h.r46, h.r47⟩
  | .b3, .b7 =>
    let q2e := Nat.add q2n EPS_ROT
    let rD := Nat.add (Nat.add (Nat.mul Xn rd2) (Nat.mul q2e rX)) (Nat.mul rX rd2)
    let rW := Nat.mul W_INT rd2
    ⟨bAddS h.h77 (sCross Xx Xy (sNeg rq2x) (sNeg rq2y)), Nat.add h.r77 rD,
     h.h57, h.h67, h.r57, h.r67,
     Nat.add h.h06 W2_INT, Nat.sub h.h15 W2_INT,
     bAddSMul h.h07 rq2x W_INT, bAddSMul h.h17 rq2y W_INT,
     Nat.add h.r07 rW, Nat.add h.r17 rW,
     h.h26, h.h35, h.h27, h.h37, h.r27, h.r37, h.h45, h.h46, h.h47, h.r45, h.r46, h.r47⟩
  | .b7, .b3 =>
    let q1e := Nat.add q1n EPS_ROT
    let rD := Nat.add (Nat.add (Nat.mul q1e rY) (Nat.mul Yn rd1)) (Nat.mul rd1 rY)
    let rW := Nat.mul W_INT rd1
    ⟨bAddS h.h77 (sCross (sNeg rq1x) (sNeg rq1y) Yx Yy), Nat.add h.r77 rD,
     h.h57, h.h67, h.r57, h.r67,
     Nat.sub h.h06 W2_INT, Nat.add h.h15 W2_INT,
     bSubSMul h.h07 rq1x W_INT, bSubSMul h.h17 rq1y W_INT,
     Nat.add h.r07 rW, Nat.add h.r17 rW,
     h.h26, h.h35, h.h27, h.h37, h.r27, h.r37, h.h45, h.h46, h.h47, h.r45, h.r46, h.r47⟩
  | .b5, .b7 =>
    let q1e := Nat.add q1n EPS_ROT; let q2e := Nat.add q2n EPS_ROT
    let rD := Nat.add (Nat.add (Nat.mul Xn rd2) (Nat.mul q2e rX)) (Nat.mul rX rd2)
    let rW2 := Nat.mul W_INT rd2; let rW1 := Nat.mul W_INT rd1
    let r47 := Nat.add (Nat.add (Nat.mul q1e rd2) (Nat.mul q2e rd1)) (Nat.mul rd1 rd2)
    ⟨bAddS h.h77 (sCross Xx Xy (sNeg rq2x) (sNeg rq2y)), Nat.add h.r77 rD,
     h.h57, h.h67, h.r57, h.r67, h.h06, h.h15, h.h07, h.h17, h.r07, h.r17,
     Nat.add h.h26 W2_INT, Nat.sub h.h35 W2_INT,
     bAddSMul h.h27 rq2x W_INT, bAddSMul h.h37 rq2y W_INT,
     Nat.add h.r27 rW2, Nat.add h.r37 rW2,
     bSubSMul h.h45 rq1x W_INT, bSubSMul h.h46 rq1y W_INT,
     bAddS h.h47 (sCross (sNeg rq1y) rq1x (sNeg rq2y) rq2x),
     Nat.add h.r45 rW1, Nat.add h.r46 rW1, Nat.add h.r47 r47⟩
  | .b7, .b5 =>
    let q1e := Nat.add q1n EPS_ROT; let q2e := Nat.add q2n EPS_ROT
    let rD := Nat.add (Nat.add (Nat.mul q1e rY) (Nat.mul Yn rd1)) (Nat.mul rd1 rY)
    let rW1 := Nat.mul W_INT rd1; let rW2 := Nat.mul W_INT rd2
    let r47 := Nat.add (Nat.add (Nat.mul q1e rd2) (Nat.mul q2e rd1)) (Nat.mul rd1 rd2)
    ⟨bAddS h.h77 (sCross (sNeg rq1x) (sNeg rq1y) Yx Yy), Nat.add h.r77 rD,
     h.h57, h.h67, h.r57, h.r67, h.h06, h.h15, h.h07, h.h17, h.r07, h.r17,
     Nat.sub h.h26 W2_INT, Nat.add h.h35 W2_INT,
     bSubSMul h.h27 rq1x W_INT, bSubSMul h.h37 rq1y W_INT,
     Nat.add h.r27 rW1, Nat.add h.r37 rW1,
     bAddSMul h.h45 rq2x W_INT, bAddSMul h.h46 rq2y W_INT,
     bAddS h.h47 (sCross (sNeg rq1y) rq1x (sNeg rq2y) rq2x),
     Nat.add h.r45 rW2, Nat.add h.r46 rW2, Nat.add h.r47 r47⟩
  | _, _ => h

private def crossBridgeAcc (P : Pose8) (b1 b2 : BodyId) (idx1 idx2 cr2 : Nat) (acc1 : TayAcc) : TayAcc :=
  ⟨true, cr2,
   cbVal P b1 b2 idx1 idx2 acc1.valLb,
   cbGb3 P b1 b2 idx1 idx2 acc1.gb3,
   cbGb5 P b1 b2 idx1 idx2 acc1.gb5,
   cbGb7 P b1 b2 idx1 idx2 acc1.gb7,
   cbHl1 P b1 b2 idx1 idx2 acc1.hl1,
   cbHl2 P b1 b2 idx1 idx2 acc1.hl2⟩

private def isSameNonDisk (b1 b2 : BodyId) : Bool :=
  match b1, b2 with | .b3, .b3 | .b5, .b5 | .b7, .b7 => true | _, _ => false

private def bEq (a b : BodyId) : Bool :=
  match a, b with | .d, .d | .b3, .b3 | .b5, .b5 | .b7, .b7 => true | _, _ => false

private def onBody {α : Type} (b1 b2 tgt : BodyId) (v1 v2 d : α) : α :=
  match bEq b1 tgt, bEq b2 tgt with
  | true, _ => v1
  | false, true => v2
  | false, false => d

private def onPair {α : Type} (b1 b2 a b : BodyId) (vab vba d : α) : α :=
  match bEq b1 a, bEq b2 b, bEq b1 b, bEq b2 a with
  | true, true, _, _ => vab
  | _, _, true, true => vba
  | _, _, _, _ => d

private def bodyTCross (P : Pose8) (b : BodyId) (rwx rwy : SInt) : SInt :=
  match b with
  | .b3 => sCross P.tx1 P.ty1 rwx rwy
  | .b5 => sCross P.tx2 P.ty2 rwx rwy
  | .b7 => sCross P.tx3 P.ty3 rwx rwy
  | .d  => sZero

private lemma crossBridgeAcc_valLb (P : Pose8) (b1 b2 : BodyId) (idx1 idx2 cr2 : Nat) (acc1 : TayAcc) :
    (crossBridgeAcc P b1 b2 idx1 idx2 cr2 acc1).valLb =
      let p1 := bodyGet b1 idx1; let p2 := bodyGet b2 idx2
      let (rq1x, rq1y) := rotVec P b1 p1.qx p1.qy
      let (rq2x, rq2y) := rotVec P b2 p2.qx p2.qy
      let (Xx, Xy) := addTrans P b1 rq1x rq1y
      let (Yx, Yy) := addTrans P b2 rq2x rq2y
      let Xn := normUb Xx.mag Xy.mag; let Yn := normUb Yx.mag Yy.mag
      let eps1 := bodyEps b1; let eps2 := bodyEps b2
      let cv := sCross Xx Xy Yx Yy
      let valErr := Nat.add (Nat.add (Nat.mul Xn eps2) (Nat.mul Yn eps1)) (Nat.mul eps1 eps2)
      Nat.sub (Nat.add acc1.valLb cv.mag) valErr := by
  cases b1 <;> cases b2 <;> rfl

set_option maxHeartbeats 800000 in
private def crossBridge_sound {P : Pose8} {c : Param8D} {δ : Fin 8 → ℝ} {lk : LeafK}
    {b1 b2 : BodyId} {idx1 idx2 cr2 cap : Nat} {acc1 : TayAcc} {f : ℝ → ℝ}
    (hP : PoseBounds P c δ)
    (ha1 : bodyAllowed lk b1 = true) (ha2 : bodyAllowed lk b2 = true)
    (hidx1 : idx1 < bodyLen b1) (hidx2 : idx2 < bodyLen b2)
    (hdiff : isSameNonDisk b1 b2 = false)
    (htb : TayBound lk δ f acc1) (hcap_acc : TayCaps cap acc1) (hcap : cap ≤ 200000)
    (hpos :
      let p1 := bodyGet b1 idx1; let p2 := bodyGet b2 idx2
      let (rq1x, rq1y) := rotVec P b1 p1.qx p1.qy
      let (rq2x, rq2y) := rotVec P b2 p2.qx p2.qy
      let (Xx, Xy) := addTrans P b1 rq1x rq1y
      let (Yx, Yy) := addTrans P b2 rq2x rq2y
      let Xn := normUb Xx.mag Xy.mag
      let Yn := normUb Yx.mag Yy.mag
      let rX := bodyRX P b1 p1.qr
      let rY := bodyRX P b2 p2.qr
      let cv := sCross Xx Xy Yx Yy
      let crad := Nat.add (Nat.add (Nat.mul Xn rY) (Nat.mul Yn rX)) (Nat.mul rX rY)
      sPosGt cv crad = true) :
    let acc2 := crossBridgeAcc P b1 b2 idx1 idx2 cr2 acc1
    TayBound lk δ (fun s => f s + cross2 (posePt8 c δ s b1 idx1) (posePt8 c δ s b2 idx2)) acc2 ×'
    PLift (TayCaps (cap + 1) acc2) ×'
    PLift (∀ s ∈ Icc (0 : ℝ) 1, 0 < cross2 (posePt8 c δ s b1 idx1) (posePt8 c δ s b2 idx2)) := by
  have hW_pos : (0 : ℝ) < (W_INT : ℝ) := by unfold W_INT; norm_num
  have hW2_pos : (0 : ℝ) < (W_INT : ℝ) ^ 2 := sq_pos_of_pos hW_pos
  have hW_val : W_INT = 67108864 := rfl
  have hW2_val : W2_INT = 4503599627370496 := rfl
  have hU_val : CAP_UNIT = 100000000000000000 := rfl
  have hE_val : EPS_ROT = 5 := rfl
  have hp1 := mkPointApprox hP b1 hidx1
  have hp2 := mkPointApprox hP b2 hidx2
  set p1 := bodyGet b1 idx1
  set p2 := bodyGet b2 idx2
  set rq1x := (rotVec P b1 p1.qx p1.qy).1
  set rq1y := (rotVec P b1 p1.qx p1.qy).2
  set rq2x := (rotVec P b2 p2.qx p2.qy).1
  set rq2y := (rotVec P b2 p2.qx p2.qy).2
  set Xx := (addTrans P b1 rq1x rq1y).1
  set Xy := (addTrans P b1 rq1x rq1y).2
  set Yx := (addTrans P b2 rq2x rq2y).1
  set Yy := (addTrans P b2 rq2x rq2y).2
  set Xn := normUb Xx.mag Xy.mag
  set Yn := normUb Yx.mag Yy.mag
  set eps1 := bodyEps b1
  set eps2 := bodyEps b2
  set q1n := bodyQn b1 p1.qr
  set q2n := bodyQn b2 p2.qr
  set rd1 := bodyRd P b1 p1.qr
  set rd2 := bodyRd P b2 p2.qr
  set rX := bodyRX P b1 p1.qr
  set rY := bodyRX P b2 p2.qr
  set cv := sCross Xx Xy Yx Yy
  set crad := Nat.add (Nat.add (Nat.mul Xn rY) (Nat.mul Yn rX)) (Nat.mul rX rY)
  set valErr := Nat.add (Nat.add (Nat.mul Xn eps2) (Nat.mul Yn eps1)) (Nat.mul eps1 eps2)
  set Xapp : ℂ := ⟨Xx.toReal / (W_INT : ℝ), Xy.toReal / (W_INT : ℝ)⟩
  set Yapp : ℂ := ⟨Yx.toReal / (W_INT : ℝ), Yy.toReal / (W_INT : ℝ)⟩
  set rq1App : ℂ := ⟨rq1x.toReal / (W_INT : ℝ), rq1y.toReal / (W_INT : ℝ)⟩
  set rq2App : ℂ := ⟨rq2x.toReal / (W_INT : ℝ), rq2y.toReal / (W_INT : ℝ)⟩
  set X : ℝ → ℂ := fun s => posePt8 c δ s b1 idx1
  set Y : ℝ → ℂ := fun s => posePt8 c δ s b2 idx2
  set u1 : ℝ → ℂ := fun s => unitVec (bodyPhi c b1 + s * bodyDPhi δ b1) * bodyPt b1 idx1
  set u2 : ℝ → ℂ := fun s => unitVec (bodyPhi c b2 + s * bodyDPhi δ b2) * bodyPt b2 idx2
  have hXn_le : Xn ≤ 6 * W_INT := normUb_3W_le hp1.X_mag_x hp1.X_mag_y
  have hYn_le : Yn ≤ 6 * W_INT := normUb_3W_le hp2.X_mag_x hp2.X_mag_y
  have hcv_eq : cv.toReal / (W_INT : ℝ) ^ 2 = cross2 Xapp Yapp := by
    dsimp only [cv]; rw [SInt.toReal_sCross]; simp only [cross2, Xapp, Yapp]; ring
  have hpos' : sPosGt cv crad = true := by
    cases b1 <;> cases b2 <;> exact hpos
  have hcv_mag_eq : (cv.mag : ℝ) / (W_INT : ℝ) ^ 2 = cross2 Xapp Yapp := by
    have h1 : cv.toInt = (cv.mag : ℤ) := (SInt.sPosGt_mag hpos').1
    have h2 : (cv.mag : ℝ) = cv.toReal := by simp only [SInt.toReal, h1, Int.cast_natCast]
    rw [h2, hcv_eq]
  have hcv_mag_le : cv.mag ≤ 90000000000000000 := by
    have h1 : cv.mag ≤ 2 * ((3 * W_INT) * (3 * W_INT)) :=
      sCross_mag_le hp1.X_mag_x hp1.X_mag_y hp2.X_mag_x hp2.X_mag_y
    rw [hW_val] at h1; omega
  have hvalErr_le : valErr ≤ 10000000000 := by
    have he1 : eps1 ≤ 5 := by cases b1 <;> simp [eps1, bodyEps, hE_val]
    have he2 : eps2 ≤ 5 := by cases b2 <;> simp [eps2, bodyEps, hE_val]
    have h1 : Xn ≤ 6 * 67108864 := by rw [hW_val] at hXn_le; exact hXn_le
    have h2 : Yn ≤ 6 * 67108864 := by rw [hW_val] at hYn_le; exact hYn_le
    have hm1 : Xn * eps2 ≤ (6 * 67108864) * 5 := Nat.mul_le_mul h1 he2
    have hm2 : Yn * eps1 ≤ (6 * 67108864) * 5 := Nat.mul_le_mul h2 he1
    have hm3 : eps1 * eps2 ≤ 5 * 5 := Nat.mul_le_mul he1 he2
    dsimp only [valErr]; rw [natAdd_eq, natAdd_eq, natMul_eq, natMul_eq, natMul_eq]; omega
  have hpos_seg : ∀ s ∈ Icc (0 : ℝ) 1, 0 < cross2 (X s) (Y s) := fun s hs => by
    have herr := cross2_approx_err hp1.X_norm hp2.X_norm (hp1.seg_err s hs) (hp2.seg_err s hs)
    have hcrad_eq : (Xn : ℝ) / (W_INT : ℝ) * ((rY : ℝ) / (W_INT : ℝ)) +
        (Yn : ℝ) / (W_INT : ℝ) * ((rX : ℝ) / (W_INT : ℝ)) +
        (rX : ℝ) / (W_INT : ℝ) * ((rY : ℝ) / (W_INT : ℝ)) = (crad : ℝ) / (W_INT : ℝ) ^ 2 := by
      dsimp only [crad]; simp only [natAdd_eq, natMul_eq, Nat.cast_add, Nat.cast_mul]; ring
    change |cross2 (X s) (Y s) - cross2 Xapp Yapp| ≤
      (Xn : ℝ) / (W_INT : ℝ) * ((rY : ℝ) / (W_INT : ℝ)) +
      (Yn : ℝ) / (W_INT : ℝ) * ((rX : ℝ) / (W_INT : ℝ)) +
      (rX : ℝ) / (W_INT : ℝ) * ((rY : ℝ) / (W_INT : ℝ)) at herr
    rw [hcrad_eq] at herr
    have hgt : (crad : ℝ) / (W_INT : ℝ) ^ 2 < cross2 Xapp Yapp := by
      rw [← hcv_eq]; exact div_lt_div_of_pos_right (SInt.sPosGt_real hpos') hW2_pos
    have hlow := (abs_le.mp herr).1
    linarith
  have hval0_err : |cross2 (X 0) (Y 0) - cross2 Xapp Yapp| ≤ (valErr : ℝ) / (W_INT : ℝ) ^ 2 := by
    have herr := cross2_approx_err hp1.X_norm hp2.X_norm hp1.pt0_err hp2.pt0_err
    have hveq : (Xn : ℝ) / (W_INT : ℝ) * ((eps2 : ℝ) / (W_INT : ℝ)) +
        (Yn : ℝ) / (W_INT : ℝ) * ((eps1 : ℝ) / (W_INT : ℝ)) +
        (eps1 : ℝ) / (W_INT : ℝ) * ((eps2 : ℝ) / (W_INT : ℝ)) = (valErr : ℝ) / (W_INT : ℝ) ^ 2 := by
      dsimp only [valErr]; simp only [natAdd_eq, natMul_eq, Nat.cast_add, Nat.cast_mul]; ring
    change |cross2 (X 0) (Y 0) - cross2 Xapp Yapp| ≤
      (Xn : ℝ) / (W_INT : ℝ) * ((eps2 : ℝ) / (W_INT : ℝ)) +
      (Yn : ℝ) / (W_INT : ℝ) * ((eps1 : ℝ) / (W_INT : ℝ)) +
      (eps1 : ℝ) / (W_INT : ℝ) * ((eps2 : ℝ) / (W_INT : ℝ)) at herr
    rw [hveq] at herr; exact herr
  have hval_cap := hcap_acc.valLb.addNat_subNat (m := cv.mag) (n := valErr) hcap (by rw [hU_val]; omega)
  -- Exact derivatives via `cross2_bilinear_derivs`
  let dt1 : ℂ := bodyDT δ b1
  let dt2 : ℂ := bodyDT δ b2
  let dφ1 : ℝ := bodyDPhi δ b1
  let dφ2 : ℝ := bodyDPhi δ b2
  let X' : ℝ → ℂ := fun s => dt1 + Complex.I * (dφ1 : ℂ) * u1 s
  let Y' : ℝ → ℂ := fun s => dt2 + Complex.I * (dφ2 : ℂ) * u2 s
  let X'' : ℝ → ℂ := fun s => -(((dφ1 ^ 2 : ℝ) : ℂ)) * u1 s
  let Y'' : ℝ → ℂ := fun s => -(((dφ2 ^ 2 : ℝ) : ℂ)) * u2 s
  have hder := cross2_bilinear_derivs
    (bodyT c b1) dt1 (bodyPt b1 idx1)
    (bodyT c b2) dt2 (bodyPt b2 idx2)
    (bodyPhi c b1) dφ1 (bodyPhi c b2) dφ2
  have hX_eq_aff : X = fun s : ℝ => bodyT c b1 + (s : ℂ) * dt1 + u1 s :=
    funext fun s => posePt8_affine c δ b1 idx1 s
  have hY_eq_aff : Y = fun s : ℝ => bodyT c b2 + (s : ℂ) * dt2 + u2 s :=
    funext fun s => posePt8_affine c δ b2 idx2 s
  have hf1_b : ∀ s, HasDerivAt (fun s => cross2 (X s) (Y s)) (cross2 (X' s) (Y s) + cross2 (X s) (Y' s)) s := by
    rw [hX_eq_aff, hY_eq_aff]; exact hder.1
  have hf2_b : ∀ s, HasDerivAt (fun s => cross2 (X' s) (Y s) + cross2 (X s) (Y' s))
      (cross2 (X'' s) (Y s) + 2 * cross2 (X' s) (Y' s) + cross2 (X s) (Y'' s)) s := by
    rw [hX_eq_aff, hY_eq_aff]; exact hder.2
  -- Delta gradient vector `dG`
  let dG : Fin 8 → ℝ := fun k => match k.1 with
    | 0 => onBody b1 b2 .b3 (Y 0).im (-(X 0).im) 0
    | 1 => onBody b1 b2 .b3 (-(Y 0).re) (X 0).re 0
    | 2 => onBody b1 b2 .b5 (Y 0).im (-(X 0).im) 0
    | 3 => onBody b1 b2 .b5 (-(Y 0).re) (X 0).re 0
    | 4 => onBody b1 b2 .b5 (cross2 (Complex.I * u1 0) (Y 0)) (cross2 (X 0) (Complex.I * u2 0)) 0
    | 5 => onBody b1 b2 .b7 (Y 0).im (-(X 0).im) 0
    | 6 => onBody b1 b2 .b7 (-(Y 0).re) (X 0).re 0
    | 7 => onBody b1 b2 .b7 (cross2 (Complex.I * u1 0) (Y 0)) (cross2 (X 0) (Complex.I * u2 0)) 0
    | _ => 0
  have hdG_sum : cross2 (X' 0) (Y 0) + cross2 (X 0) (Y' 0) = ∑ k : Fin 8, dG k * δ k := by
    cases b1 <;> cases b2
    all_goals first
      | (exact absurd hdiff (by decide))
      | (simp [Fin.sum_univ_eight, dG, onBody, bEq, X', Y', dt1, dt2, dφ1, dφ2, bodyDT, bodyDPhi, cross2]; done)
      | (simp [Fin.sum_univ_eight, dG, onBody, bEq, X', Y', dt1, dt2, dφ1, dφ2, bodyDT, bodyDPhi, cross2]; ring)
  -- Delta Hessian functions
  let dH44 : ℝ → ℝ := fun s => onBody b1 b2 .b5 (cross2 (-u1 s) (Y s)) (cross2 (X s) (-u2 s)) 0
  let dH03 : ℝ → ℝ := fun _ => onPair b1 b2 .b3 .b5 1 (-1) 0
  let dH12 : ℝ → ℝ := fun _ => onPair b1 b2 .b3 .b5 (-1) 1 0
  let dH04 : ℝ → ℝ := fun s => onPair b1 b2 .b3 .b5 (u2 s).re (-(u1 s).re) 0
  let dH14 : ℝ → ℝ := fun s => onPair b1 b2 .b3 .b5 (u2 s).im (-(u1 s).im) 0
  let dH77 : ℝ → ℝ := fun s => onBody b1 b2 .b7 (cross2 (-u1 s) (Y s)) (cross2 (X s) (-u2 s)) 0
  let dH06 : ℝ → ℝ := fun _ => onPair b1 b2 .b3 .b7 1 (-1) 0
  let dH15 : ℝ → ℝ := fun _ => onPair b1 b2 .b3 .b7 (-1) 1 0
  let dH07 : ℝ → ℝ := fun s => onPair b1 b2 .b3 .b7 (u2 s).re (-(u1 s).re) 0
  let dH17 : ℝ → ℝ := fun s => onPair b1 b2 .b3 .b7 (u2 s).im (-(u1 s).im) 0
  let dH26 : ℝ → ℝ := fun _ => onPair b1 b2 .b5 .b7 1 (-1) 0
  let dH35 : ℝ → ℝ := fun _ => onPair b1 b2 .b5 .b7 (-1) 1 0
  let dH27 : ℝ → ℝ := fun s => onPair b1 b2 .b5 .b7 (u2 s).re (-(u1 s).re) 0
  let dH37 : ℝ → ℝ := fun s => onPair b1 b2 .b5 .b7 (u2 s).im (-(u1 s).im) 0
  let dH45 : ℝ → ℝ := fun s => onPair b1 b2 .b5 .b7 (-(u1 s).re) (u2 s).re 0
  let dH46 : ℝ → ℝ := fun s => onPair b1 b2 .b5 .b7 (-(u1 s).im) (u2 s).im 0
  let dH47 : ℝ → ℝ := fun s => onPair b1 b2 .b5 .b7 (cross2 (Complex.I * u1 s) (Complex.I * u2 s))
    (cross2 (Complex.I * u1 s) (Complex.I * u2 s)) 0
  have hdH_eq : ∀ s, cross2 (X'' s) (Y s) + 2 * cross2 (X' s) (Y' s) + cross2 (X s) (Y'' s) =
      (match lk with
        | .l0 => 0
        | _ => dH44 s * (δ 4) ^ 2 + 2 * (dH03 s * (δ 0 * δ 3) + dH12 s * (δ 1 * δ 2) +
                dH04 s * (δ 0 * δ 4) + dH14 s * (δ 1 * δ 4))) +
      (match lk with
        | .l2 => dH77 s * (δ 7) ^ 2 + 2 * (dH06 s * (δ 0 * δ 6) + dH15 s * (δ 1 * δ 5) +
                dH07 s * (δ 0 * δ 7) + dH17 s * (δ 1 * δ 7) + dH26 s * (δ 2 * δ 6) + dH35 s * (δ 3 * δ 5) +
                dH27 s * (δ 2 * δ 7) + dH37 s * (δ 3 * δ 7) + dH45 s * (δ 4 * δ 5) + dH46 s * (δ 4 * δ 6) +
                dH47 s * (δ 4 * δ 7))
        | _ => 0) := fun s => by
    cases b1 <;> cases b2
    all_goals first
      | (exact absurd hdiff (by decide))
      | (cases lk <;> simp [bodyAllowed] at ha1 ha2 ⊢ <;>
         dsimp only [X', Y', X'', Y'', dt1, dt2, dφ1, dφ2, bodyDT, bodyDPhi,
                    dH44, dH03, dH12, dH04, dH14, dH77, dH06, dH15, dH07, dH17, dH26, dH35, dH27, dH37, dH45, dH46, dH47,
                    onBody, onPair, bEq] <;>
         simp only [cross2, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
                    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
                    Complex.ofReal_re, Complex.ofReal_im, zero_pow two_ne_zero,
                    zero_mul, mul_zero, add_zero, zero_add, neg_zero] <;> ring)
  -- Common magnitude bounds for `CAP_UNIT`
  have hX_mul_W : Xx.mag * W_INT ≤ CAP_UNIT ∧ Xy.mag * W_INT ≤ CAP_UNIT := by
    have h1 : Xx.mag ≤ 3 * W_INT := hp1.X_mag_x; have h2 : Xy.mag ≤ 3 * W_INT := hp1.X_mag_y
    rw [hW_val] at h1 h2 ⊢; rw [hU_val]; constructor <;> omega
  have hY_mul_W : Yx.mag * W_INT ≤ CAP_UNIT ∧ Yy.mag * W_INT ≤ CAP_UNIT := by
    have h1 : Yx.mag ≤ 3 * W_INT := hp2.X_mag_x; have h2 : Yy.mag ≤ 3 * W_INT := hp2.X_mag_y
    rw [hW_val] at h1 h2 ⊢; rw [hU_val]; constructor <;> omega
  have hrq1_mul_W : rq1x.mag * W_INT ≤ CAP_UNIT ∧ rq1y.mag * W_INT ≤ CAP_UNIT := by
    have h1 : rq1x.mag ≤ 2 * W_INT := hp1.rq_mag_x; have h2 : rq1y.mag ≤ 2 * W_INT := hp1.rq_mag_y
    rw [hW_val] at h1 h2 ⊢; rw [hU_val]; constructor <;> omega
  have hrq2_mul_W : rq2x.mag * W_INT ≤ CAP_UNIT ∧ rq2y.mag * W_INT ≤ CAP_UNIT := by
    have h1 : rq2x.mag ≤ 2 * W_INT := hp2.rq_mag_x; have h2 : rq2y.mag ≤ 2 * W_INT := hp2.rq_mag_y
    rw [hW_val] at h1 h2 ⊢; rw [hU_val]; constructor <;> omega
  have hdot1_cap : (sMul rq1y Yy).mag + (sMul rq1x Yx).mag ≤ CAP_UNIT := by
    have h1 : (sMul rq1y Yy).mag ≤ (2 * W_INT) * (3 * W_INT) := sMul_mag_le hp1.rq_mag_y hp2.X_mag_y
    have h2 : (sMul rq1x Yx).mag ≤ (2 * W_INT) * (3 * W_INT) := sMul_mag_le hp1.rq_mag_x hp2.X_mag_x
    rw [hW_val] at h1 h2; rw [hU_val]; omega
  have hdot2_cap : (sMul Xx rq2x).mag + (sMul Xy rq2y).mag ≤ CAP_UNIT := by
    have h1 : (sMul Xx rq2x).mag ≤ (3 * W_INT) * (2 * W_INT) := sMul_mag_le hp1.X_mag_x hp2.rq_mag_x
    have h2 : (sMul Xy rq2y).mag ≤ (3 * W_INT) * (2 * W_INT) := sMul_mag_le hp1.X_mag_y hp2.rq_mag_y
    rw [hW_val] at h1 h2; rw [hU_val]; omega
  have hcr1_cap : (sCross (sNeg rq1x) (sNeg rq1y) Yx Yy).mag ≤ CAP_UNIT := by
    have h1 : (sCross (sNeg rq1x) (sNeg rq1y) Yx Yy).mag ≤ 2 * ((2 * W_INT) * (3 * W_INT)) :=
      sCross_mag_le (by rw [sNeg_mag rq1x]; exact hp1.rq_mag_x) (by rw [sNeg_mag rq1y]; exact hp1.rq_mag_y) hp2.X_mag_x hp2.X_mag_y
    rw [hW_val] at h1; rw [hU_val]; omega
  have hcr2_cap : (sCross Xx Xy (sNeg rq2x) (sNeg rq2y)).mag ≤ CAP_UNIT := by
    have h1 : (sCross Xx Xy (sNeg rq2x) (sNeg rq2y)).mag ≤ 2 * ((3 * W_INT) * (2 * W_INT)) :=
      sCross_mag_le hp1.X_mag_x hp1.X_mag_y (by rw [sNeg_mag rq2x]; exact hp2.rq_mag_x) (by rw [sNeg_mag rq2y]; exact hp2.rq_mag_y)
    rw [hW_val] at h1; rw [hU_val]; omega
  have hcr47_cap : (sCross (sNeg rq1y) rq1x (sNeg rq2y) rq2x).mag ≤ CAP_UNIT := by
    have h1 : (sCross (sNeg rq1y) rq1x (sNeg rq2y) rq2x).mag ≤ 2 * ((2 * W_INT) * (2 * W_INT)) :=
      sCross_mag_le (by rw [sNeg_mag rq1y]; exact hp1.rq_mag_y) hp1.rq_mag_x (by rw [sNeg_mag rq2y]; exact hp2.rq_mag_y) hp2.rq_mag_x
    rw [hW_val] at h1; rw [hU_val]; omega
  have hW2_cap : W2_INT ≤ CAP_UNIT := by rw [hW2_val, hU_val]; omega
  -- Reusable coordinate/cross-product error helpers
  have hX_re_err : |((X 0).re) - Xx.toReal / (W_INT : ℝ)| ≤ (eps1 : ℝ) / (W_INT : ℝ) := by
    rw [abs_sub_comm]; exact hp1.re_err
  have hX_im_err : |((X 0).im) - Xy.toReal / (W_INT : ℝ)| ≤ (eps1 : ℝ) / (W_INT : ℝ) := by
    rw [abs_sub_comm]; exact hp1.im_err
  have hY_re_err : |((Y 0).re) - Yx.toReal / (W_INT : ℝ)| ≤ (eps2 : ℝ) / (W_INT : ℝ) := by
    rw [abs_sub_comm]; exact hp2.re_err
  have hY_im_err : |((Y 0).im) - Yy.toReal / (W_INT : ℝ)| ≤ (eps2 : ℝ) / (W_INT : ℝ) := by
    rw [abs_sub_comm]; exact hp2.im_err
  have hI_u1_err : b1 ≠ .d →
      |cross2 (Complex.I * u1 0) (Y 0) - cross2 (Complex.I * rq1App) Yapp| ≤
        ((Nat.add (Nat.add (Nat.mul (Nat.add q1n EPS_ROT) eps2) (Nat.mul Yn EPS_ROT)) (Nat.mul EPS_ROT eps2) : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
    intro hb1
    have hna : ‖Complex.I * rq1App‖ ≤ ((Nat.add q1n EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have h := hp1.rq_norm hb1
      cases b1 with | d => exact absurd rfl hb1 | b3 | b5 | b7 => exact h
    have hea : ‖Complex.I * u1 0 - Complex.I * rq1App‖ ≤ (EPS_ROT : ℝ) / (W_INT : ℝ) := by
      rw [← mul_sub, norm_mul, Complex.norm_I, one_mul]
      have h := hp1.rq0_err
      cases b1 with
      | d => exact absurd rfl hb1
      | b3 =>
        have h0 : ‖u1 0 - rq1App‖ ≤ 0 := by simpa [u1, bodyEps] using h
        exact le_trans h0 (by positivity)
      | b5 | b7 => simpa [u1, bodyEps] using h
    have h := cross2_approx_err hna hp2.X_norm hea hp2.pt0_err
    have hrhs : ((Nat.add q1n EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) * ((eps2 : ℝ) / (W_INT : ℝ)) +
        (Yn : ℝ) / (W_INT : ℝ) * ((EPS_ROT : ℝ) / (W_INT : ℝ)) +
        (EPS_ROT : ℝ) / (W_INT : ℝ) * ((eps2 : ℝ) / (W_INT : ℝ)) =
        ((Nat.add (Nat.add (Nat.mul (Nat.add q1n EPS_ROT) eps2) (Nat.mul Yn EPS_ROT)) (Nat.mul EPS_ROT eps2) : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
      simp only [natAdd_eq, natMul_eq, Nat.cast_add, Nat.cast_mul]; ring
    rw [← hrhs]; exact h
  have hI_u2_err : b2 ≠ .d →
      |cross2 (X 0) (Complex.I * u2 0) - cross2 Xapp (Complex.I * rq2App)| ≤
        ((Nat.add (Nat.add (Nat.mul Xn EPS_ROT) (Nat.mul (Nat.add q2n EPS_ROT) eps1)) (Nat.mul eps1 EPS_ROT) : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
    intro hb2
    have hnb : ‖Complex.I * rq2App‖ ≤ ((Nat.add q2n EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have h := hp2.rq_norm hb2
      cases b2 with | d => exact absurd rfl hb2 | b3 | b5 | b7 => exact h
    have heb : ‖Complex.I * u2 0 - Complex.I * rq2App‖ ≤ (EPS_ROT : ℝ) / (W_INT : ℝ) := by
      rw [← mul_sub, norm_mul, Complex.norm_I, one_mul]
      have h := hp2.rq0_err
      cases b2 with
      | d => exact absurd rfl hb2
      | b3 =>
        have h0 : ‖u2 0 - rq2App‖ ≤ 0 := by simpa [u2, bodyEps] using h
        exact le_trans h0 (by positivity)
      | b5 | b7 => simpa [u2, bodyEps] using h
    have h := cross2_approx_err hp1.X_norm hnb hp1.pt0_err heb
    have hrhs : (Xn : ℝ) / (W_INT : ℝ) * ((EPS_ROT : ℝ) / (W_INT : ℝ)) +
        ((Nat.add q2n EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) * ((eps1 : ℝ) / (W_INT : ℝ)) +
        (eps1 : ℝ) / (W_INT : ℝ) * ((EPS_ROT : ℝ) / (W_INT : ℝ)) =
        ((Nat.add (Nat.add (Nat.mul Xn EPS_ROT) (Nat.mul (Nat.add q2n EPS_ROT) eps1)) (Nat.mul eps1 EPS_ROT) : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
      simp only [natAdd_eq, natMul_eq, Nat.cast_add, Nat.cast_mul]; ring
    rw [← hrhs]; exact h
  have hrD1_err : b1 ≠ .d → ∀ s ∈ Icc (0 : ℝ) 1,
      |cross2 (-u1 s) (Y s) - cross2 (-rq1App) Yapp| ≤
        ((Nat.add (Nat.add (Nat.mul (Nat.add q1n EPS_ROT) rY) (Nat.mul Yn rd1)) (Nat.mul rd1 rY) : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
    intro hb1 s hs
    have hna : ‖-rq1App‖ ≤ ((Nat.add q1n EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) := by
      rw [norm_neg]; have h := hp1.rq_norm hb1; cases b1 with | d => exact absurd rfl hb1 | _ => exact h
    have hea : ‖-u1 s - -rq1App‖ ≤ (rd1 : ℝ) / (W_INT : ℝ) := by
      rw [show -u1 s - -rq1App = -(u1 s - rq1App) by ring, norm_neg]
      exact hp1.rot_seg_err s hs
    have h := cross2_approx_err hna hp2.X_norm hea (hp2.seg_err s hs)
    have hrhs : ((Nat.add q1n EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) * ((rY : ℝ) / (W_INT : ℝ)) +
        (Yn : ℝ) / (W_INT : ℝ) * ((rd1 : ℝ) / (W_INT : ℝ)) +
        (rd1 : ℝ) / (W_INT : ℝ) * ((rY : ℝ) / (W_INT : ℝ)) =
        ((Nat.add (Nat.add (Nat.mul (Nat.add q1n EPS_ROT) rY) (Nat.mul Yn rd1)) (Nat.mul rd1 rY) : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
      simp only [natAdd_eq, natMul_eq, Nat.cast_add, Nat.cast_mul]; ring
    rw [← hrhs]; exact h
  have hrD2_err : b2 ≠ .d → ∀ s ∈ Icc (0 : ℝ) 1,
      |cross2 (X s) (-u2 s) - cross2 Xapp (-rq2App)| ≤
        ((Nat.add (Nat.add (Nat.mul Xn rd2) (Nat.mul (Nat.add q2n EPS_ROT) rX)) (Nat.mul rX rd2) : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
    intro hb2 s hs
    have hnb : ‖-rq2App‖ ≤ ((Nat.add q2n EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) := by
      rw [norm_neg]; have h := hp2.rq_norm hb2; cases b2 with | d => exact absurd rfl hb2 | _ => exact h
    have heb : ‖-u2 s - -rq2App‖ ≤ (rd2 : ℝ) / (W_INT : ℝ) := by
      rw [show -u2 s - -rq2App = -(u2 s - rq2App) by ring, norm_neg]
      exact hp2.rot_seg_err s hs
    have h := cross2_approx_err hp1.X_norm hnb (hp1.seg_err s hs) heb
    have hrhs : (Xn : ℝ) / (W_INT : ℝ) * ((rd2 : ℝ) / (W_INT : ℝ)) +
        ((Nat.add q2n EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) * ((rX : ℝ) / (W_INT : ℝ)) +
        (rX : ℝ) / (W_INT : ℝ) * ((rd2 : ℝ) / (W_INT : ℝ)) =
        ((Nat.add (Nat.add (Nat.mul Xn rd2) (Nat.mul (Nat.add q2n EPS_ROT) rX)) (Nat.mul rX rd2) : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
      simp only [natAdd_eq, natMul_eq, Nat.cast_add, Nat.cast_mul]; ring
    rw [← hrhs]; exact h
  have hr47_err : b1 ≠ .d → b2 ≠ .d → ∀ s ∈ Icc (0 : ℝ) 1,
      |cross2 (Complex.I * u1 s) (Complex.I * u2 s) - cross2 (Complex.I * rq1App) (Complex.I * rq2App)| ≤
        ((Nat.add (Nat.add (Nat.mul (Nat.add q1n EPS_ROT) rd2) (Nat.mul (Nat.add q2n EPS_ROT) rd1)) (Nat.mul rd1 rd2) : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
    intro hb1 hb2 s hs
    have hna : ‖Complex.I * rq1App‖ ≤ ((Nat.add q1n EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) := by
      rw [norm_mul, Complex.norm_I, one_mul]; have h := hp1.rq_norm hb1; cases b1 with | d => exact absurd rfl hb1 | _ => exact h
    have hnb : ‖Complex.I * rq2App‖ ≤ ((Nat.add q2n EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) := by
      rw [norm_mul, Complex.norm_I, one_mul]; have h := hp2.rq_norm hb2; cases b2 with | d => exact absurd rfl hb2 | _ => exact h
    have hea : ‖Complex.I * u1 s - Complex.I * rq1App‖ ≤ (rd1 : ℝ) / (W_INT : ℝ) := by
      rw [← mul_sub, norm_mul, Complex.norm_I, one_mul]; exact hp1.rot_seg_err s hs
    have heb : ‖Complex.I * u2 s - Complex.I * rq2App‖ ≤ (rd2 : ℝ) / (W_INT : ℝ) := by
      rw [← mul_sub, norm_mul, Complex.norm_I, one_mul]; exact hp2.rot_seg_err s hs
    have h := cross2_approx_err hna hnb hea heb
    have hrhs : ((Nat.add q1n EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) * ((rd2 : ℝ) / (W_INT : ℝ)) +
        ((Nat.add q2n EPS_ROT : Nat) : ℝ) / (W_INT : ℝ) * ((rd1 : ℝ) / (W_INT : ℝ)) +
        (rd1 : ℝ) / (W_INT : ℝ) * ((rd2 : ℝ) / (W_INT : ℝ)) =
        ((Nat.add (Nat.add (Nat.mul (Nat.add q1n EPS_ROT) rd2) (Nat.mul (Nat.add q2n EPS_ROT) rd1)) (Nat.mul rd1 rd2) : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
      simp only [natAdd_eq, natMul_eq, Nat.cast_add, Nat.cast_mul]; ring
    rw [← hrhs]; exact h
  -- Micro-helpers for 1-line component updates
  have haddSMul_err : ∀ {a ge e : Nat} {s : SInt} {g0 dg : ℝ},
      BiasedCap cap a → s.mag * W_INT ≤ CAP_UNIT →
      |g0 - (((a : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (ge : ℝ) / (W_INT : ℝ) ^ 2 →
      |dg - s.toReal / (W_INT : ℝ)| ≤ (e : ℝ) / (W_INT : ℝ) →
      |(g0 + dg) - (((bAddSMul a s W_INT : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤
        ((Nat.add ge (Nat.mul W_INT e) : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
    intro a ge e s g0 dg ha hs hprev hdg
    have hcap1 := ha.addSMul hcap hs
    rw [int_to_div_W2_add hcap1.1, mul_W_div_W2, natAdd_eq, Nat.cast_add, add_div, W_mul_nat_div_W2]
    exact abs_add_err hprev hdg
  have hsubSMul_err : ∀ {a ge e : Nat} {s : SInt} {g0 dg : ℝ},
      BiasedCap cap a → s.mag * W_INT ≤ CAP_UNIT →
      |g0 - (((a : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤ (ge : ℝ) / (W_INT : ℝ) ^ 2 →
      |dg - s.toReal / (W_INT : ℝ)| ≤ (e : ℝ) / (W_INT : ℝ) →
      |(g0 + -dg) - (((bSubSMul a s W_INT : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2| ≤
        ((Nat.add ge (Nat.mul W_INT e) : Nat) : ℝ) / (W_INT : ℝ) ^ 2 := by
    intro a ge e s g0 dg ha hs hprev hdg
    have hcap1 := ha.subSMul hcap hs
    rw [int_to_div_W2_sub hcap1.1, mul_W_div_W2, natAdd_eq, Nat.cast_add, add_div, W_mul_nat_div_W2]
    have hdg' : |-dg - -(s.toReal / (W_INT : ℝ))| ≤ (e : ℝ) / (W_INT : ℝ) := by
      rw [show -dg - -(s.toReal / (W_INT : ℝ)) = -(dg - s.toReal / (W_INT : ℝ)) by ring, abs_neg]; exact hdg
    simpa [sub_eq_add_neg] using abs_add_err hprev hdg'
  have hval_rew : (crossBridgeAcc P b1 b2 idx1 idx2 cr2 acc1).valLb =
      Nat.sub (Nat.add acc1.valLb cv.mag) valErr :=
    crossBridgeAcc_valLb P b1 b2 idx1 idx2 cr2 acc1
  -- Assemble `TayBound` + `TayCaps` + `hpos_seg`
  refine ⟨
    { f' := fun s => htb.f' s + (cross2 (X' s) (Y s) + cross2 (X s) (Y' s)),
      f'' := fun s => htb.f'' s + (cross2 (X'' s) (Y s) + 2 * cross2 (X' s) (Y' s) + cross2 (X s) (Y'' s)),
      hf1 := fun s hs => (htb.hf1 s hs).add (hf1_b s),
      hf2 := fun s hs => (htb.hf2 s hs).add (hf2_b s),
      G := fun k => htb.G k + dG k,
      hf'0 := by simp_rw [add_mul]; rw [Finset.sum_add_distrib, htb.hf'0, hdG_sum],
      H44 := fun s => htb.H44 s + dH44 s,
      H24 := htb.H24, H34 := htb.H34,
      H03 := fun s => htb.H03 s + dH03 s,
      H12 := fun s => htb.H12 s + dH12 s,
      H04 := fun s => htb.H04 s + dH04 s,
      H14 := fun s => htb.H14 s + dH14 s,
      H77 := fun s => htb.H77 s + dH77 s,
      H57 := htb.H57, H67 := htb.H67,
      H06 := fun s => htb.H06 s + dH06 s,
      H15 := fun s => htb.H15 s + dH15 s,
      H07 := fun s => htb.H07 s + dH07 s,
      H17 := fun s => htb.H17 s + dH17 s,
      H26 := fun s => htb.H26 s + dH26 s,
      H35 := fun s => htb.H35 s + dH35 s,
      H27 := fun s => htb.H27 s + dH27 s,
      H37 := fun s => htb.H37 s + dH37 s,
      H45 := fun s => htb.H45 s + dH45 s,
      H46 := fun s => htb.H46 s + dH46 s,
      H47 := fun s => htb.H47 s + dH47 s,
      hf'' := fun s hs => by
        rw [htb.hf'' s hs, hdH_eq s]
        cases lk <;> simp only [add_mul, mul_add] <;> abel,
      hval := by
        have h1 : (((Nat.sub (Nat.add acc1.valLb cv.mag) valErr : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 =
            (((acc1.valLb : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 +
            (cv.mag : ℝ) / (W_INT : ℝ) ^ 2 - (valErr : ℝ) / (W_INT : ℝ) ^ 2 := by
          rw [hval_cap.1]; push_cast; ring
        change (((((crossBridgeAcc P b1 b2 idx1 idx2 cr2 acc1).valLb : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2) ≤
          f 0 + cross2 (X 0) (Y 0)
        rw [hval_rew, h1, hcv_mag_eq]
        have hlow := (abs_le.mp hval0_err).1
        have hv := htb.hval
        linarith,
      hg0 := by
        cases b1 with
        | b3 =>
          cases b2 with
          | b3 => exact absurd hdiff (by decide)
          | _ => dsimp only [crossBridgeAcc, cbGb3, dG, onBody, bEq]; exact haddSMul_err hcap_acc.g0 hY_mul_W.2 htb.hg0 hY_im_err
        | _ =>
          cases b2 with
          | b3 => dsimp only [crossBridgeAcc, cbGb3, dG, onBody, bEq]; exact hsubSMul_err hcap_acc.g0 hX_mul_W.2 htb.hg0 hX_im_err
          | _ => simpa [crossBridgeAcc, cbGb3, dG, onBody, bEq] using htb.hg0,
      hg1 := by
        cases b1 with
        | b3 =>
          cases b2 with
          | b3 => exact absurd hdiff (by decide)
          | _ => dsimp only [crossBridgeAcc, cbGb3, dG, onBody, bEq]; exact hsubSMul_err hcap_acc.g1 hY_mul_W.1 htb.hg1 hY_re_err
        | _ =>
          cases b2 with
          | b3 => dsimp only [crossBridgeAcc, cbGb3, dG, onBody, bEq]; exact haddSMul_err hcap_acc.g1 hX_mul_W.1 htb.hg1 hX_re_err
          | _ => simpa [crossBridgeAcc, cbGb3, dG, onBody, bEq] using htb.hg1,
      hg2 := by
        cases b1 with
        | b5 =>
          cases b2 with
          | b5 => exact absurd hdiff (by decide)
          | _ =>
            have hne := bodyAllowed_b5_ne_l0 ha1
            right; refine ⟨hne, ?_⟩
            rcases htb.hg2 with ⟨hlk, _⟩ | ⟨_, hprev⟩
            · exact absurd hlk hne
            · dsimp only [crossBridgeAcc, cbGb5, dG, onBody, bEq]; exact haddSMul_err hcap_acc.g2 hY_mul_W.2 hprev hY_im_err
        | _ =>
          cases b2 with
          | b5 =>
            have hne := bodyAllowed_b5_ne_l0 ha2
            right; refine ⟨hne, ?_⟩
            rcases htb.hg2 with ⟨hlk, _⟩ | ⟨_, hprev⟩
            · exact absurd hlk hne
            · dsimp only [crossBridgeAcc, cbGb5, dG, onBody, bEq]; exact hsubSMul_err hcap_acc.g2 hX_mul_W.2 hprev hX_im_err
          | _ => simpa [crossBridgeAcc, cbGb5, dG, onBody, bEq] using htb.hg2,
      hg3 := by
        cases b1 with
        | b5 =>
          cases b2 with
          | b5 => exact absurd hdiff (by decide)
          | _ =>
            have hne := bodyAllowed_b5_ne_l0 ha1
            right; refine ⟨hne, ?_⟩
            rcases htb.hg3 with ⟨hlk, _⟩ | ⟨_, hprev⟩
            · exact absurd hlk hne
            · dsimp only [crossBridgeAcc, cbGb5, dG, onBody, bEq]; exact hsubSMul_err hcap_acc.g3 hY_mul_W.1 hprev hY_re_err
        | _ =>
          cases b2 with
          | b5 =>
            have hne := bodyAllowed_b5_ne_l0 ha2
            right; refine ⟨hne, ?_⟩
            rcases htb.hg3 with ⟨hlk, _⟩ | ⟨_, hprev⟩
            · exact absurd hlk hne
            · dsimp only [crossBridgeAcc, cbGb5, dG, onBody, bEq]; exact haddSMul_err hcap_acc.g3 hX_mul_W.1 hprev hX_re_err
          | _ => simpa [crossBridgeAcc, cbGb5, dG, onBody, bEq] using htb.hg3,
      hg4 := by
        cases b1 with
        | b5 =>
          cases b2 with
          | b5 => exact absurd hdiff (by decide)
          | _ =>
            have hne := bodyAllowed_b5_ne_l0 ha1
            right; refine ⟨hne, ?_⟩
            rcases htb.hg4 with ⟨hlk, _⟩ | ⟨_, hprev⟩
            · exact absurd hlk hne
            · have hc := hcap_acc.g4.subS_subS hcap hdot1_cap
              have hrew : (((bSubS (bSubS acc1.gb5.g4 (sMul rq1y Yy)) (sMul rq1x Yx) : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 =
                  (((acc1.gb5.g4 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 + cross2 (Complex.I * rq1App) Yapp := by
                rw [hc.1, ← cross_I_left_dot_eq]; push_cast; ring
              dsimp only [crossBridgeAcc, cbGb5, dG, onBody, bEq]; rw [hrew, natAdd_eq, Nat.cast_add, add_div]
              exact abs_add_err hprev (hI_u1_err (by intro h; cases h))
        | _ =>
          cases b2 with
          | b5 =>
            have hne := bodyAllowed_b5_ne_l0 ha2
            right; refine ⟨hne, ?_⟩
            rcases htb.hg4 with ⟨hlk, _⟩ | ⟨_, hprev⟩
            · exact absurd hlk hne
            · have hc := hcap_acc.g4.addS_addS hcap hdot2_cap
              have hrew : (((bAddS (bAddS acc1.gb5.g4 (sMul Xx rq2x)) (sMul Xy rq2y) : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 =
                  (((acc1.gb5.g4 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 + cross2 Xapp (Complex.I * rq2App) := by
                rw [hc.1, ← cross_I_right_dot_eq]; push_cast; ring
              dsimp only [crossBridgeAcc, cbGb5, dG, onBody, bEq]; rw [hrew, natAdd_eq, Nat.cast_add, add_div]
              exact abs_add_err hprev (hI_u2_err (by intro h; cases h))
          | _ => simpa [crossBridgeAcc, cbGb5, dG, onBody, bEq] using htb.hg4,
      hg5 := by
        cases b1 with
        | b7 =>
          cases b2 with
          | b7 => exact absurd hdiff (by decide)
          | _ =>
            have heq := bodyAllowed_b7_eq_l2 ha1
            right; refine ⟨heq, ?_⟩
            rcases htb.hg5 with ⟨hne, _⟩ | ⟨_, hprev⟩
            · exact absurd heq hne
            · dsimp only [crossBridgeAcc, cbGb7, dG, onBody, bEq]; exact haddSMul_err hcap_acc.g5 hY_mul_W.2 hprev hY_im_err
        | _ =>
          cases b2 with
          | b7 =>
            have heq := bodyAllowed_b7_eq_l2 ha2
            right; refine ⟨heq, ?_⟩
            rcases htb.hg5 with ⟨hne, _⟩ | ⟨_, hprev⟩
            · exact absurd heq hne
            · dsimp only [crossBridgeAcc, cbGb7, dG, onBody, bEq]; exact hsubSMul_err hcap_acc.g5 hX_mul_W.2 hprev hX_im_err
          | _ => simpa [crossBridgeAcc, cbGb7, dG, onBody, bEq] using htb.hg5,
      hg6 := by
        cases b1 with
        | b7 =>
          cases b2 with
          | b7 => exact absurd hdiff (by decide)
          | _ =>
            have heq := bodyAllowed_b7_eq_l2 ha1
            right; refine ⟨heq, ?_⟩
            rcases htb.hg6 with ⟨hne, _⟩ | ⟨_, hprev⟩
            · exact absurd heq hne
            · dsimp only [crossBridgeAcc, cbGb7, dG, onBody, bEq]; exact hsubSMul_err hcap_acc.g6 hY_mul_W.1 hprev hY_re_err
        | _ =>
          cases b2 with
          | b7 =>
            have heq := bodyAllowed_b7_eq_l2 ha2
            right; refine ⟨heq, ?_⟩
            rcases htb.hg6 with ⟨hne, _⟩ | ⟨_, hprev⟩
            · exact absurd heq hne
            · dsimp only [crossBridgeAcc, cbGb7, dG, onBody, bEq]; exact haddSMul_err hcap_acc.g6 hX_mul_W.1 hprev hX_re_err
          | _ => simpa [crossBridgeAcc, cbGb7, dG, onBody, bEq] using htb.hg6,
      hg7 := by
        cases b1 with
        | b7 =>
          cases b2 with
          | b7 => exact absurd hdiff (by decide)
          | _ =>
            have heq := bodyAllowed_b7_eq_l2 ha1
            right; refine ⟨heq, ?_⟩
            rcases htb.hg7 with ⟨hne, _⟩ | ⟨_, hprev⟩
            · exact absurd heq hne
            · have hc := hcap_acc.g7.subS_subS hcap hdot1_cap
              have hrew : (((bSubS (bSubS acc1.gb7.g7 (sMul rq1y Yy)) (sMul rq1x Yx) : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 =
                  (((acc1.gb7.g7 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 + cross2 (Complex.I * rq1App) Yapp := by
                rw [hc.1, ← cross_I_left_dot_eq]; push_cast; ring
              dsimp only [crossBridgeAcc, cbGb7, dG, onBody, bEq]; rw [hrew, natAdd_eq, Nat.cast_add, add_div]
              exact abs_add_err hprev (hI_u1_err (by intro h; cases h))
        | _ =>
          cases b2 with
          | b7 =>
            have heq := bodyAllowed_b7_eq_l2 ha2
            right; refine ⟨heq, ?_⟩
            rcases htb.hg7 with ⟨hne, _⟩ | ⟨_, hprev⟩
            · exact absurd heq hne
            · have hc := hcap_acc.g7.addS_addS hcap hdot2_cap
              have hrew : (((bAddS (bAddS acc1.gb7.g7 (sMul Xx rq2x)) (sMul Xy rq2y) : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 =
                  (((acc1.gb7.g7 : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (W_INT : ℝ) ^ 2 + cross2 Xapp (Complex.I * rq2App) := by
                rw [hc.1, ← cross_I_right_dot_eq]; push_cast; ring
              dsimp only [crossBridgeAcc, cbGb7, dG, onBody, bEq]; rw [hrew, natAdd_eq, Nat.cast_add, add_div]
              exact abs_add_err hprev (hI_u2_err (by intro h; cases h))
          | _ => simpa [crossBridgeAcc, cbGb7, dG, onBody, bEq] using htb.hg7,
      hH44 := fun hne s hs => by
        cases b1 with
        | b5 =>
          cases b2 with
          | b5 => exact absurd hdiff (by decide)
          | _ =>
            have hc := hcap_acc.h44.addS hcap hcr1_cap
            dsimp only [crossBridgeAcc, cbHl1, dH44, onBody, bEq]
            rw [int_to_div_W2_add hc.1, cross_sNeg_left_eq, natAdd_eq, Nat.cast_add, add_div]
            exact abs_add_err (htb.hH44 hne s hs) (hrD1_err (by intro h; cases h) s hs)
        | _ =>
          cases b2 with
          | b5 =>
            have hc := hcap_acc.h44.addS hcap hcr2_cap
            dsimp only [crossBridgeAcc, cbHl1, dH44, onBody, bEq]
            rw [int_to_div_W2_add hc.1, cross_sNeg_right_eq, natAdd_eq, Nat.cast_add, add_div]
            exact abs_add_err (htb.hH44 hne s hs) (hrD2_err (by intro h; cases h) s hs)
          | _ => simpa [crossBridgeAcc, cbHl1, dH44, onBody, bEq] using htb.hH44 hne s hs,
      hH24 := fun hne s hs => by cases b1 <;> cases b2 <;> dsimp only [crossBridgeAcc, cbHl1] <;> exact htb.hH24 hne s hs,
      hH34 := fun hne s hs => by cases b1 <;> cases b2 <;> dsimp only [crossBridgeAcc, cbHl1] <;> exact htb.hH34 hne s hs,
      hH03 := fun hne s hs => by
        cases b1 with
        | b3 => cases b2 with
          | b5 => have hc := hcap_acc.h03.addNat hW2_cap; dsimp only [crossBridgeAcc, cbHl1, dH03, onPair, bEq]; rw [int_to_div_W2_add hc.1, Int.cast_natCast, W2_div_W2, htb.hH03 hne s hs]
          | _ => simpa [crossBridgeAcc, cbHl1, dH03, onPair, bEq] using htb.hH03 hne s hs
        | b5 => cases b2 with
          | b3 => have hc := hcap_acc.h03.subNat hcap hW2_cap; dsimp only [crossBridgeAcc, cbHl1, dH03, onPair, bEq]; rw [int_to_div_W2_sub hc.1, Int.cast_natCast, W2_div_W2, htb.hH03 hne s hs]; ring
          | _ => simpa [crossBridgeAcc, cbHl1, dH03, onPair, bEq] using htb.hH03 hne s hs
        | _ => cases b2 <;> simpa [crossBridgeAcc, cbHl1, dH03, onPair, bEq] using htb.hH03 hne s hs,
      hH12 := fun hne s hs => by
        cases b1 with
        | b3 => cases b2 with
          | b5 => have hc := hcap_acc.h12.subNat hcap hW2_cap; dsimp only [crossBridgeAcc, cbHl1, dH12, onPair, bEq]; rw [int_to_div_W2_sub hc.1, Int.cast_natCast, W2_div_W2, htb.hH12 hne s hs]; ring
          | _ => simpa [crossBridgeAcc, cbHl1, dH12, onPair, bEq] using htb.hH12 hne s hs
        | b5 => cases b2 with
          | b3 => have hc := hcap_acc.h12.addNat hW2_cap; dsimp only [crossBridgeAcc, cbHl1, dH12, onPair, bEq]; rw [int_to_div_W2_add hc.1, Int.cast_natCast, W2_div_W2, htb.hH12 hne s hs]
          | _ => simpa [crossBridgeAcc, cbHl1, dH12, onPair, bEq] using htb.hH12 hne s hs
        | _ => cases b2 <;> simpa [crossBridgeAcc, cbHl1, dH12, onPair, bEq] using htb.hH12 hne s hs,
      hH04 := fun hne s hs => by
        cases b1 with
        | b3 => cases b2 with
          | b5 => dsimp only [crossBridgeAcc, cbHl1, dH04, onPair, bEq]; exact haddSMul_err hcap_acc.h04 hrq2_mul_W.1 (htb.hH04 hne s hs)
                    (by rw [show (u2 s).re - rq2x.toReal / (W_INT : ℝ) = (u2 s - rq2App).re by simp [rq2App]]; exact le_trans (Complex.abs_re_le_norm _) (hp2.rot_seg_err s hs))
          | _ => simpa [crossBridgeAcc, cbHl1, dH04, onPair, bEq] using htb.hH04 hne s hs
        | b5 => cases b2 with
          | b3 => dsimp only [crossBridgeAcc, cbHl1, dH04, onPair, bEq]; exact hsubSMul_err hcap_acc.h04 hrq1_mul_W.1 (htb.hH04 hne s hs)
                    (by rw [show (u1 s).re - rq1x.toReal / (W_INT : ℝ) = (u1 s - rq1App).re by simp [rq1App]]; exact le_trans (Complex.abs_re_le_norm _) (hp1.rot_seg_err s hs))
          | _ => simpa [crossBridgeAcc, cbHl1, dH04, onPair, bEq] using htb.hH04 hne s hs
        | _ => cases b2 <;> simpa [crossBridgeAcc, cbHl1, dH04, onPair, bEq] using htb.hH04 hne s hs,
      hH14 := fun hne s hs => by
        cases b1 with
        | b3 => cases b2 with
          | b5 => dsimp only [crossBridgeAcc, cbHl1, dH14, onPair, bEq]; exact haddSMul_err hcap_acc.h14 hrq2_mul_W.2 (htb.hH14 hne s hs)
                    (by rw [show (u2 s).im - rq2y.toReal / (W_INT : ℝ) = (u2 s - rq2App).im by simp [rq2App]]; exact le_trans (Complex.abs_im_le_norm _) (hp2.rot_seg_err s hs))
          | _ => simpa [crossBridgeAcc, cbHl1, dH14, onPair, bEq] using htb.hH14 hne s hs
        | b5 => cases b2 with
          | b3 => dsimp only [crossBridgeAcc, cbHl1, dH14, onPair, bEq]; exact hsubSMul_err hcap_acc.h14 hrq1_mul_W.2 (htb.hH14 hne s hs)
                    (by rw [show (u1 s).im - rq1y.toReal / (W_INT : ℝ) = (u1 s - rq1App).im by simp [rq1App]]; exact le_trans (Complex.abs_im_le_norm _) (hp1.rot_seg_err s hs))
          | _ => simpa [crossBridgeAcc, cbHl1, dH14, onPair, bEq] using htb.hH14 hne s hs
        | _ => cases b2 <;> simpa [crossBridgeAcc, cbHl1, dH14, onPair, bEq] using htb.hH14 hne s hs,
      hH77 := fun hlk s hs => by
        cases b1 with
        | b7 =>
          cases b2 with
          | b7 => exact absurd hdiff (by decide)
          | _ =>
            have hc := hcap_acc.h77.addS hcap hcr1_cap
            dsimp only [crossBridgeAcc, cbHl2, dH77, onBody, bEq]
            rw [int_to_div_W2_add hc.1, cross_sNeg_left_eq, natAdd_eq, Nat.cast_add, add_div]
            exact abs_add_err (htb.hH77 hlk s hs) (hrD1_err (by intro h; cases h) s hs)
        | _ =>
          cases b2 with
          | b7 =>
            have hc := hcap_acc.h77.addS hcap hcr2_cap
            dsimp only [crossBridgeAcc, cbHl2, dH77, onBody, bEq]
            rw [int_to_div_W2_add hc.1, cross_sNeg_right_eq, natAdd_eq, Nat.cast_add, add_div]
            exact abs_add_err (htb.hH77 hlk s hs) (hrD2_err (by intro h; cases h) s hs)
          | _ => simpa [crossBridgeAcc, cbHl2, dH77, onBody, bEq] using htb.hH77 hlk s hs,
      hH57 := fun hlk s hs => by cases b1 <;> cases b2 <;> dsimp only [crossBridgeAcc, cbHl2] <;> exact htb.hH57 hlk s hs,
      hH67 := fun hlk s hs => by cases b1 <;> cases b2 <;> dsimp only [crossBridgeAcc, cbHl2] <;> exact htb.hH67 hlk s hs,
      hH06 := fun hlk s hs => by
        cases b1 with
        | b3 => cases b2 with
          | b7 => have hc := hcap_acc.h06.addNat hW2_cap; dsimp only [crossBridgeAcc, cbHl2, dH06, onPair, bEq]; rw [int_to_div_W2_add hc.1, Int.cast_natCast, W2_div_W2, htb.hH06 hlk s hs]
          | _ => simpa [crossBridgeAcc, cbHl2, dH06, onPair, bEq] using htb.hH06 hlk s hs
        | b7 => cases b2 with
          | b3 => have hc := hcap_acc.h06.subNat hcap hW2_cap; dsimp only [crossBridgeAcc, cbHl2, dH06, onPair, bEq]; rw [int_to_div_W2_sub hc.1, Int.cast_natCast, W2_div_W2, htb.hH06 hlk s hs]; ring
          | _ => simpa [crossBridgeAcc, cbHl2, dH06, onPair, bEq] using htb.hH06 hlk s hs
        | _ => cases b2 <;> simpa [crossBridgeAcc, cbHl2, dH06, onPair, bEq] using htb.hH06 hlk s hs,
      hH15 := fun hlk s hs => by
        cases b1 with
        | b3 => cases b2 with
          | b7 => have hc := hcap_acc.h15.subNat hcap hW2_cap; dsimp only [crossBridgeAcc, cbHl2, dH15, onPair, bEq]; rw [int_to_div_W2_sub hc.1, Int.cast_natCast, W2_div_W2, htb.hH15 hlk s hs]; ring
          | _ => simpa [crossBridgeAcc, cbHl2, dH15, onPair, bEq] using htb.hH15 hlk s hs
        | b7 => cases b2 with
          | b3 => have hc := hcap_acc.h15.addNat hW2_cap; dsimp only [crossBridgeAcc, cbHl2, dH15, onPair, bEq]; rw [int_to_div_W2_add hc.1, Int.cast_natCast, W2_div_W2, htb.hH15 hlk s hs]
          | _ => simpa [crossBridgeAcc, cbHl2, dH15, onPair, bEq] using htb.hH15 hlk s hs
        | _ => cases b2 <;> simpa [crossBridgeAcc, cbHl2, dH15, onPair, bEq] using htb.hH15 hlk s hs,
      hH07 := fun hlk s hs => by
        cases b1 with
        | b3 => cases b2 with
          | b7 => dsimp only [crossBridgeAcc, cbHl2, dH07, onPair, bEq]; exact haddSMul_err hcap_acc.h07 hrq2_mul_W.1 (htb.hH07 hlk s hs)
                    (by rw [show (u2 s).re - rq2x.toReal / (W_INT : ℝ) = (u2 s - rq2App).re by simp [rq2App]]; exact le_trans (Complex.abs_re_le_norm _) (hp2.rot_seg_err s hs))
          | _ => simpa [crossBridgeAcc, cbHl2, dH07, onPair, bEq] using htb.hH07 hlk s hs
        | b7 => cases b2 with
          | b3 => dsimp only [crossBridgeAcc, cbHl2, dH07, onPair, bEq]; exact hsubSMul_err hcap_acc.h07 hrq1_mul_W.1 (htb.hH07 hlk s hs)
                    (by rw [show (u1 s).re - rq1x.toReal / (W_INT : ℝ) = (u1 s - rq1App).re by simp [rq1App]]; exact le_trans (Complex.abs_re_le_norm _) (hp1.rot_seg_err s hs))
          | _ => simpa [crossBridgeAcc, cbHl2, dH07, onPair, bEq] using htb.hH07 hlk s hs
        | _ => cases b2 <;> simpa [crossBridgeAcc, cbHl2, dH07, onPair, bEq] using htb.hH07 hlk s hs,
      hH17 := fun hlk s hs => by
        cases b1 with
        | b3 => cases b2 with
          | b7 => dsimp only [crossBridgeAcc, cbHl2, dH17, onPair, bEq]; exact haddSMul_err hcap_acc.h17 hrq2_mul_W.2 (htb.hH17 hlk s hs)
                    (by rw [show (u2 s).im - rq2y.toReal / (W_INT : ℝ) = (u2 s - rq2App).im by simp [rq2App]]; exact le_trans (Complex.abs_im_le_norm _) (hp2.rot_seg_err s hs))
          | _ => simpa [crossBridgeAcc, cbHl2, dH17, onPair, bEq] using htb.hH17 hlk s hs
        | b7 => cases b2 with
          | b3 => dsimp only [crossBridgeAcc, cbHl2, dH17, onPair, bEq]; exact hsubSMul_err hcap_acc.h17 hrq1_mul_W.2 (htb.hH17 hlk s hs)
                    (by rw [show (u1 s).im - rq1y.toReal / (W_INT : ℝ) = (u1 s - rq1App).im by simp [rq1App]]; exact le_trans (Complex.abs_im_le_norm _) (hp1.rot_seg_err s hs))
          | _ => simpa [crossBridgeAcc, cbHl2, dH17, onPair, bEq] using htb.hH17 hlk s hs
        | _ => cases b2 <;> simpa [crossBridgeAcc, cbHl2, dH17, onPair, bEq] using htb.hH17 hlk s hs,
      hH26 := fun hlk s hs => by
        cases b1 with
        | b5 => cases b2 with
          | b7 => have hc := hcap_acc.h26.addNat hW2_cap; dsimp only [crossBridgeAcc, cbHl2, dH26, onPair, bEq]; rw [int_to_div_W2_add hc.1, Int.cast_natCast, W2_div_W2, htb.hH26 hlk s hs]
          | _ => simpa [crossBridgeAcc, cbHl2, dH26, onPair, bEq] using htb.hH26 hlk s hs
        | b7 => cases b2 with
          | b5 => have hc := hcap_acc.h26.subNat hcap hW2_cap; dsimp only [crossBridgeAcc, cbHl2, dH26, onPair, bEq]; rw [int_to_div_W2_sub hc.1, Int.cast_natCast, W2_div_W2, htb.hH26 hlk s hs]; ring
          | _ => simpa [crossBridgeAcc, cbHl2, dH26, onPair, bEq] using htb.hH26 hlk s hs
        | _ => cases b2 <;> simpa [crossBridgeAcc, cbHl2, dH26, onPair, bEq] using htb.hH26 hlk s hs,
      hH35 := fun hlk s hs => by
        cases b1 with
        | b5 => cases b2 with
          | b7 => have hc := hcap_acc.h35.subNat hcap hW2_cap; dsimp only [crossBridgeAcc, cbHl2, dH35, onPair, bEq]; rw [int_to_div_W2_sub hc.1, Int.cast_natCast, W2_div_W2, htb.hH35 hlk s hs]; ring
          | _ => simpa [crossBridgeAcc, cbHl2, dH35, onPair, bEq] using htb.hH35 hlk s hs
        | b7 => cases b2 with
          | b5 => have hc := hcap_acc.h35.addNat hW2_cap; dsimp only [crossBridgeAcc, cbHl2, dH35, onPair, bEq]; rw [int_to_div_W2_add hc.1, Int.cast_natCast, W2_div_W2, htb.hH35 hlk s hs]
          | _ => simpa [crossBridgeAcc, cbHl2, dH35, onPair, bEq] using htb.hH35 hlk s hs
        | _ => cases b2 <;> simpa [crossBridgeAcc, cbHl2, dH35, onPair, bEq] using htb.hH35 hlk s hs,
      hH27 := fun hlk s hs => by
        cases b1 with
        | b5 => cases b2 with
          | b7 => dsimp only [crossBridgeAcc, cbHl2, dH27, onPair, bEq]; exact haddSMul_err hcap_acc.h27 hrq2_mul_W.1 (htb.hH27 hlk s hs)
                    (by rw [show (u2 s).re - rq2x.toReal / (W_INT : ℝ) = (u2 s - rq2App).re by simp [rq2App]]; exact le_trans (Complex.abs_re_le_norm _) (hp2.rot_seg_err s hs))
          | _ => simpa [crossBridgeAcc, cbHl2, dH27, onPair, bEq] using htb.hH27 hlk s hs
        | b7 => cases b2 with
          | b5 => dsimp only [crossBridgeAcc, cbHl2, dH27, onPair, bEq]; exact hsubSMul_err hcap_acc.h27 hrq1_mul_W.1 (htb.hH27 hlk s hs)
                    (by rw [show (u1 s).re - rq1x.toReal / (W_INT : ℝ) = (u1 s - rq1App).re by simp [rq1App]]; exact le_trans (Complex.abs_re_le_norm _) (hp1.rot_seg_err s hs))
          | _ => simpa [crossBridgeAcc, cbHl2, dH27, onPair, bEq] using htb.hH27 hlk s hs
        | _ => cases b2 <;> simpa [crossBridgeAcc, cbHl2, dH27, onPair, bEq] using htb.hH27 hlk s hs,
      hH37 := fun hlk s hs => by
        cases b1 with
        | b5 => cases b2 with
          | b7 => dsimp only [crossBridgeAcc, cbHl2, dH37, onPair, bEq]; exact haddSMul_err hcap_acc.h37 hrq2_mul_W.2 (htb.hH37 hlk s hs)
                    (by rw [show (u2 s).im - rq2y.toReal / (W_INT : ℝ) = (u2 s - rq2App).im by simp [rq2App]]; exact le_trans (Complex.abs_im_le_norm _) (hp2.rot_seg_err s hs))
          | _ => simpa [crossBridgeAcc, cbHl2, dH37, onPair, bEq] using htb.hH37 hlk s hs
        | b7 => cases b2 with
          | b5 => dsimp only [crossBridgeAcc, cbHl2, dH37, onPair, bEq]; exact hsubSMul_err hcap_acc.h37 hrq1_mul_W.2 (htb.hH37 hlk s hs)
                    (by rw [show (u1 s).im - rq1y.toReal / (W_INT : ℝ) = (u1 s - rq1App).im by simp [rq1App]]; exact le_trans (Complex.abs_im_le_norm _) (hp1.rot_seg_err s hs))
          | _ => simpa [crossBridgeAcc, cbHl2, dH37, onPair, bEq] using htb.hH37 hlk s hs
        | _ => cases b2 <;> simpa [crossBridgeAcc, cbHl2, dH37, onPair, bEq] using htb.hH37 hlk s hs,
      hH45 := fun hlk s hs => by
        cases b1 with
        | b5 => cases b2 with
          | b7 => dsimp only [crossBridgeAcc, cbHl2, dH45, onPair, bEq]; exact hsubSMul_err hcap_acc.h45 hrq1_mul_W.1 (htb.hH45 hlk s hs)
                    (by rw [show (u1 s).re - rq1x.toReal / (W_INT : ℝ) = (u1 s - rq1App).re by simp [rq1App]]; exact le_trans (Complex.abs_re_le_norm _) (hp1.rot_seg_err s hs))
          | _ => simpa [crossBridgeAcc, cbHl2, dH45, onPair, bEq] using htb.hH45 hlk s hs
        | b7 => cases b2 with
          | b5 => dsimp only [crossBridgeAcc, cbHl2, dH45, onPair, bEq]; exact haddSMul_err hcap_acc.h45 hrq2_mul_W.1 (htb.hH45 hlk s hs)
                    (by rw [show (u2 s).re - rq2x.toReal / (W_INT : ℝ) = (u2 s - rq2App).re by simp [rq2App]]; exact le_trans (Complex.abs_re_le_norm _) (hp2.rot_seg_err s hs))
          | _ => simpa [crossBridgeAcc, cbHl2, dH45, onPair, bEq] using htb.hH45 hlk s hs
        | _ => cases b2 <;> simpa [crossBridgeAcc, cbHl2, dH45, onPair, bEq] using htb.hH45 hlk s hs,
      hH46 := fun hlk s hs => by
        cases b1 with
        | b5 => cases b2 with
          | b7 => dsimp only [crossBridgeAcc, cbHl2, dH46, onPair, bEq]; exact hsubSMul_err hcap_acc.h46 hrq1_mul_W.2 (htb.hH46 hlk s hs)
                    (by rw [show (u1 s).im - rq1y.toReal / (W_INT : ℝ) = (u1 s - rq1App).im by simp [rq1App]]; exact le_trans (Complex.abs_im_le_norm _) (hp1.rot_seg_err s hs))
          | _ => simpa [crossBridgeAcc, cbHl2, dH46, onPair, bEq] using htb.hH46 hlk s hs
        | b7 => cases b2 with
          | b5 => dsimp only [crossBridgeAcc, cbHl2, dH46, onPair, bEq]; exact haddSMul_err hcap_acc.h46 hrq2_mul_W.2 (htb.hH46 hlk s hs)
                    (by rw [show (u2 s).im - rq2y.toReal / (W_INT : ℝ) = (u2 s - rq2App).im by simp [rq2App]]; exact le_trans (Complex.abs_im_le_norm _) (hp2.rot_seg_err s hs))
          | _ => simpa [crossBridgeAcc, cbHl2, dH46, onPair, bEq] using htb.hH46 hlk s hs
        | _ => cases b2 <;> simpa [crossBridgeAcc, cbHl2, dH46, onPair, bEq] using htb.hH46 hlk s hs,
      hH47 := fun hlk s hs => by
        cases b1 with
        | b5 => cases b2 with
          | b7 =>
            have hc := hcap_acc.h47.addS hcap hcr47_cap
            dsimp only [crossBridgeAcc, cbHl2, dH47, onPair, bEq]
            rw [int_to_div_W2_add hc.1, cross_I_mul_eq, natAdd_eq, Nat.cast_add, add_div]
            exact abs_add_err (htb.hH47 hlk s hs) (hr47_err (by intro h; cases h) (by intro h; cases h) s hs)
          | _ => simpa [crossBridgeAcc, cbHl2, dH47, onPair, bEq] using htb.hH47 hlk s hs
        | b7 => cases b2 with
          | b5 =>
            have hc := hcap_acc.h47.addS hcap hcr47_cap
            dsimp only [crossBridgeAcc, cbHl2, dH47, onPair, bEq]
            rw [int_to_div_W2_add hc.1, cross_I_mul_eq, natAdd_eq, Nat.cast_add, add_div]
            exact abs_add_err (htb.hH47 hlk s hs) (hr47_err (by intro h; cases h) (by intro h; cases h) s hs)
          | _ => simpa [crossBridgeAcc, cbHl2, dH47, onPair, bEq] using htb.hH47 hlk s hs
        | _ => cases b2 <;> simpa [crossBridgeAcc, cbHl2, dH47, onPair, bEq] using htb.hH47 hlk s hs },
    ⟨{ valLb := by rw [hval_rew]; exact hval_cap.2,
       g0 := by cases b1 with
                | b3 => cases b2 with | b3 => exact absurd hdiff (by decide) | _ => exact (hcap_acc.g0.addSMul hcap hY_mul_W.2).2
                | _ => cases b2 with | b3 => exact (hcap_acc.g0.subSMul hcap hX_mul_W.2).2 | _ => exact hcap_acc.g0.mono (Nat.le_succ _),
       g1 := by cases b1 with
                | b3 => cases b2 with | b3 => exact absurd hdiff (by decide) | _ => exact (hcap_acc.g1.subSMul hcap hY_mul_W.1).2
                | _ => cases b2 with | b3 => exact (hcap_acc.g1.addSMul hcap hX_mul_W.1).2 | _ => exact hcap_acc.g1.mono (Nat.le_succ _),
       g2 := by cases b1 with
                | b5 => cases b2 with | b5 => exact absurd hdiff (by decide) | _ => exact (hcap_acc.g2.addSMul hcap hY_mul_W.2).2
                | _ => cases b2 with | b5 => exact (hcap_acc.g2.subSMul hcap hX_mul_W.2).2 | _ => exact hcap_acc.g2.mono (Nat.le_succ _),
       g3 := by cases b1 with
                | b5 => cases b2 with | b5 => exact absurd hdiff (by decide) | _ => exact (hcap_acc.g3.subSMul hcap hY_mul_W.1).2
                | _ => cases b2 with | b5 => exact (hcap_acc.g3.addSMul hcap hX_mul_W.1).2 | _ => exact hcap_acc.g3.mono (Nat.le_succ _),
       g4 := by cases b1 with
                | b5 => cases b2 with | b5 => exact absurd hdiff (by decide) | _ => exact (hcap_acc.g4.subS_subS hcap hdot1_cap).2
                | _ => cases b2 with | b5 => exact (hcap_acc.g4.addS_addS hcap hdot2_cap).2 | _ => exact hcap_acc.g4.mono (Nat.le_succ _),
       g5 := by cases b1 with
                | b7 => cases b2 with | b7 => exact absurd hdiff (by decide) | _ => exact (hcap_acc.g5.addSMul hcap hY_mul_W.2).2
                | _ => cases b2 with | b7 => exact (hcap_acc.g5.subSMul hcap hX_mul_W.2).2 | _ => exact hcap_acc.g5.mono (Nat.le_succ _),
       g6 := by cases b1 with
                | b7 => cases b2 with | b7 => exact absurd hdiff (by decide) | _ => exact (hcap_acc.g6.subSMul hcap hY_mul_W.1).2
                | _ => cases b2 with | b7 => exact (hcap_acc.g6.addSMul hcap hX_mul_W.1).2 | _ => exact hcap_acc.g6.mono (Nat.le_succ _),
       g7 := by cases b1 with
                | b7 => cases b2 with | b7 => exact absurd hdiff (by decide) | _ => exact (hcap_acc.g7.subS_subS hcap hdot1_cap).2
                | _ => cases b2 with | b7 => exact (hcap_acc.g7.addS_addS hcap hdot2_cap).2 | _ => exact hcap_acc.g7.mono (Nat.le_succ _),
       h44 := by cases b1 with
                 | b5 => cases b2 with | b5 => exact absurd hdiff (by decide) | _ => exact (hcap_acc.h44.addS hcap hcr1_cap).2
                 | _ => cases b2 with | b5 => exact (hcap_acc.h44.addS hcap hcr2_cap).2 | _ => exact hcap_acc.h44.mono (Nat.le_succ _),
       h24 := by cases b1 <;> cases b2 <;> dsimp only [crossBridgeAcc, cbHl1] <;> exact hcap_acc.h24.mono (Nat.le_succ _),
       h34 := by cases b1 <;> cases b2 <;> dsimp only [crossBridgeAcc, cbHl1] <;> exact hcap_acc.h34.mono (Nat.le_succ _),
       h03 := by cases b1 with
                 | b3 => cases b2 with | b5 => exact (hcap_acc.h03.addNat hW2_cap).2 | _ => exact hcap_acc.h03.mono (Nat.le_succ _)
                 | b5 => cases b2 with | b3 => dsimp only [crossBridgeAcc, cbHl1]; exact (hcap_acc.h03.subNat hcap hW2_cap).2 | _ => exact hcap_acc.h03.mono (Nat.le_succ _)
                 | _ => cases b2 <;> exact hcap_acc.h03.mono (Nat.le_succ _),
       h12 := by cases b1 with
                 | b3 => cases b2 with | b5 => dsimp only [crossBridgeAcc, cbHl1]; exact (hcap_acc.h12.subNat hcap hW2_cap).2 | _ => exact hcap_acc.h12.mono (Nat.le_succ _)
                 | b5 => cases b2 with | b3 => exact (hcap_acc.h12.addNat hW2_cap).2 | _ => exact hcap_acc.h12.mono (Nat.le_succ _)
                 | _ => cases b2 <;> exact hcap_acc.h12.mono (Nat.le_succ _),
       h04 := by cases b1 with
                 | b3 => cases b2 with | b5 => exact (hcap_acc.h04.addSMul hcap hrq2_mul_W.1).2 | _ => exact hcap_acc.h04.mono (Nat.le_succ _)
                 | b5 => cases b2 with | b3 => exact (hcap_acc.h04.subSMul hcap hrq1_mul_W.1).2 | _ => exact hcap_acc.h04.mono (Nat.le_succ _)
                 | _ => cases b2 <;> exact hcap_acc.h04.mono (Nat.le_succ _),
       h14 := by cases b1 with
                 | b3 => cases b2 with | b5 => exact (hcap_acc.h14.addSMul hcap hrq2_mul_W.2).2 | _ => exact hcap_acc.h14.mono (Nat.le_succ _)
                 | b5 => cases b2 with | b3 => exact (hcap_acc.h14.subSMul hcap hrq1_mul_W.2).2 | _ => exact hcap_acc.h14.mono (Nat.le_succ _)
                 | _ => cases b2 <;> exact hcap_acc.h14.mono (Nat.le_succ _),
       h77 := by cases b1 with
                 | b7 => cases b2 with | b7 => exact absurd hdiff (by decide) | _ => exact (hcap_acc.h77.addS hcap hcr1_cap).2
                 | _ => cases b2 with | b7 => exact (hcap_acc.h77.addS hcap hcr2_cap).2 | _ => exact hcap_acc.h77.mono (Nat.le_succ _),
       h57 := by cases b1 <;> cases b2 <;> dsimp only [crossBridgeAcc, cbHl2] <;> exact hcap_acc.h57.mono (Nat.le_succ _),
       h67 := by cases b1 <;> cases b2 <;> dsimp only [crossBridgeAcc, cbHl2] <;> exact hcap_acc.h67.mono (Nat.le_succ _),
       h06 := by cases b1 with
                 | b3 => cases b2 with | b7 => exact (hcap_acc.h06.addNat hW2_cap).2 | _ => exact hcap_acc.h06.mono (Nat.le_succ _)
                 | b7 => cases b2 with | b3 => dsimp only [crossBridgeAcc, cbHl2]; exact (hcap_acc.h06.subNat hcap hW2_cap).2 | _ => exact hcap_acc.h06.mono (Nat.le_succ _)
                 | _ => cases b2 <;> exact hcap_acc.h06.mono (Nat.le_succ _),
       h15 := by cases b1 with
                 | b3 => cases b2 with | b7 => dsimp only [crossBridgeAcc, cbHl2]; exact (hcap_acc.h15.subNat hcap hW2_cap).2 | _ => exact hcap_acc.h15.mono (Nat.le_succ _)
                 | b7 => cases b2 with | b3 => exact (hcap_acc.h15.addNat hW2_cap).2 | _ => exact hcap_acc.h15.mono (Nat.le_succ _)
                 | _ => cases b2 <;> exact hcap_acc.h15.mono (Nat.le_succ _),
       h07 := by cases b1 with
                 | b3 => cases b2 with | b7 => exact (hcap_acc.h07.addSMul hcap hrq2_mul_W.1).2 | _ => exact hcap_acc.h07.mono (Nat.le_succ _)
                 | b7 => cases b2 with | b3 => exact (hcap_acc.h07.subSMul hcap hrq1_mul_W.1).2 | _ => exact hcap_acc.h07.mono (Nat.le_succ _)
                 | _ => cases b2 <;> exact hcap_acc.h07.mono (Nat.le_succ _),
       h17 := by cases b1 with
                 | b3 => cases b2 with | b7 => exact (hcap_acc.h17.addSMul hcap hrq2_mul_W.2).2 | _ => exact hcap_acc.h17.mono (Nat.le_succ _)
                 | b7 => cases b2 with | b3 => exact (hcap_acc.h17.subSMul hcap hrq1_mul_W.2).2 | _ => exact hcap_acc.h17.mono (Nat.le_succ _)
                 | _ => cases b2 <;> exact hcap_acc.h17.mono (Nat.le_succ _),
       h26 := by cases b1 with
                 | b5 => cases b2 with | b7 => exact (hcap_acc.h26.addNat hW2_cap).2 | _ => exact hcap_acc.h26.mono (Nat.le_succ _)
                 | b7 => cases b2 with | b5 => dsimp only [crossBridgeAcc, cbHl2]; exact (hcap_acc.h26.subNat hcap hW2_cap).2 | _ => exact hcap_acc.h26.mono (Nat.le_succ _)
                 | _ => cases b2 <;> exact hcap_acc.h26.mono (Nat.le_succ _),
       h35 := by cases b1 with
                 | b5 => cases b2 with | b7 => dsimp only [crossBridgeAcc, cbHl2]; exact (hcap_acc.h35.subNat hcap hW2_cap).2 | _ => exact hcap_acc.h35.mono (Nat.le_succ _)
                 | b7 => cases b2 with | b5 => exact (hcap_acc.h35.addNat hW2_cap).2 | _ => exact hcap_acc.h35.mono (Nat.le_succ _)
                 | _ => cases b2 <;> exact hcap_acc.h35.mono (Nat.le_succ _),
       h27 := by cases b1 with
                 | b5 => cases b2 with | b7 => exact (hcap_acc.h27.addSMul hcap hrq2_mul_W.1).2 | _ => exact hcap_acc.h27.mono (Nat.le_succ _)
                 | b7 => cases b2 with | b5 => exact (hcap_acc.h27.subSMul hcap hrq1_mul_W.1).2 | _ => exact hcap_acc.h27.mono (Nat.le_succ _)
                 | _ => cases b2 <;> exact hcap_acc.h27.mono (Nat.le_succ _),
       h37 := by cases b1 with
                 | b5 => cases b2 with | b7 => exact (hcap_acc.h37.addSMul hcap hrq2_mul_W.2).2 | _ => exact hcap_acc.h37.mono (Nat.le_succ _)
                 | b7 => cases b2 with | b5 => exact (hcap_acc.h37.subSMul hcap hrq1_mul_W.2).2 | _ => exact hcap_acc.h37.mono (Nat.le_succ _)
                 | _ => cases b2 <;> exact hcap_acc.h37.mono (Nat.le_succ _),
       h45 := by cases b1 with
                 | b5 => cases b2 with | b7 => exact (hcap_acc.h45.subSMul hcap hrq1_mul_W.1).2 | _ => exact hcap_acc.h45.mono (Nat.le_succ _)
                 | b7 => cases b2 with | b5 => exact (hcap_acc.h45.addSMul hcap hrq2_mul_W.1).2 | _ => exact hcap_acc.h45.mono (Nat.le_succ _)
                 | _ => cases b2 <;> exact hcap_acc.h45.mono (Nat.le_succ _),
       h46 := by cases b1 with
                 | b5 => cases b2 with | b7 => exact (hcap_acc.h46.subSMul hcap hrq1_mul_W.2).2 | _ => exact hcap_acc.h46.mono (Nat.le_succ _)
                 | b7 => cases b2 with | b5 => exact (hcap_acc.h46.addSMul hcap hrq2_mul_W.2).2 | _ => exact hcap_acc.h46.mono (Nat.le_succ _)
                 | _ => cases b2 <;> exact hcap_acc.h46.mono (Nat.le_succ _),
       h47 := by cases b1 with
                 | b5 => cases b2 with | b7 => exact (hcap_acc.h47.addS hcap hcr47_cap).2 | _ => exact hcap_acc.h47.mono (Nat.le_succ _)
                 | b7 => cases b2 with | b5 => exact (hcap_acc.h47.addS hcap hcr47_cap).2 | _ => exact hcap_acc.h47.mono (Nat.le_succ _)
                 | _ => cases b2 <;> exact hcap_acc.h47.mono (Nat.le_succ _) }⟩,
    ⟨hpos_seg⟩⟩

-- ============================================================================
-- Section 4: `evalEdge8_sound`, `evalWitLoop_sound`, `evalComboLoop_sound`,
--            `checkTaylorLeaf_sound`, and `checkTree_sound`
-- ============================================================================

private lemma cross2_same_body_decomp (t : ℂ) (φ : ℝ) (q1 q2 : ℂ) :
    cross2 (t + unitVec φ * q1) (t + unitVec φ * q2) =
      cross2 q1 q2 + cross2 t (unitVec φ * (q2 - q1)) := by
  have h1 : cross2 (unitVec φ * q1) (unitVec φ * q2) = cross2 q1 q2 := by
    have hcs : (Real.cos φ) ^ 2 + (Real.sin φ) ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    simp only [cross2, Complex.mul_re, Complex.mul_im, unitVec_re, unitVec_im]
    linear_combination (q1.re * q2.im - q1.im * q2.re) * hcs
  have h2 : cross2 (t + unitVec φ * q1) (t + unitVec φ * q2) =
      cross2 (unitVec φ * q1) (unitVec φ * q2) + cross2 t (unitVec φ * (q2 - q1)) := by
    simp only [cross2, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
               Complex.sub_re, Complex.sub_im]; ring
  rw [h2, h1]

private lemma posePt8_mem_of_coversCore {K : Set Plane} {c p : Param8D} (hK : CoversCore K p)
    (b : BodyId) {idx : Nat} (hidx : idx < bodyLen b) :
    posePt8 c (disp8 c p) 1 b idx ∈ K := by
  rw [posePt8_one]
  cases b with
  | d => exact hK.2.1 (bodyPt_mem_disk hidx)
  | b3 => exact hK.2.2.1 ⟨bodyPt .b3 idx, bodyPt_mem_reuleaux3 hidx, rfl⟩
  | b5 => exact hK.2.2.2.1 ⟨bodyPt .b5 idx, bodyPt_mem_reuleaux5 hidx, rfl⟩
  | b7 => exact hK.2.2.2.2.1 ⟨bodyPt .b7 idx, bodyPt_mem_reuleaux7 hidx, rfl⟩

private def edgeRunStep (P : Pose8) (b1 : BodyId) (a1 m1 : Nat) (acc : TayAcc) : TayAcc :=
  let n1 := bodyLen b1
  let idx1 := Nat.mod (Nat.add a1 m1) n1
  let p1 := bodyGet b1 idx1
  let (rq1x, rq1y) := rotVec P b1 p1.qx p1.qy
  let (Xx, Xy) := addTrans P b1 rq1x rq1y
  let Xn := normUb Xx.mag Xy.mag
  if Nat.beq m1 0 then acc
  else
    let ps := Nat.mul (prefDiff b1 a1 m1) LIFT2
    match b1 with
    | .d =>
      let cr := if Nat.ble n1 (Nat.add a1 m1) then Nat.add acc.crossings 1 else acc.crossings
      ⟨true, cr, Nat.add acc.valLb ps, acc.gb3, acc.gb5, acc.gb7, acc.hl1, acc.hl2⟩
    | _ =>
      let pS := bodyGet b1 a1
      let (rsx, rsy) := rotVec P b1 pS.qx pS.qy
      let (xs, ys) := addTrans P b1 rsx rsy
      let eps1 := bodyEps b1
      let runRad := Nat.mul (Nat.add (Nat.add (normUb xs.mag ys.mag) Xn) eps1) eps1
      if !(sPosGt (sCross xs ys Xx Xy) runRad) then failTayAcc
      else if !(Nat.beq eps1 0) && (Nat.ble ys.mag eps1 || Nat.ble Xy.mag eps1) then failTayAcc
      else
        let cr := if !(hpInt xs ys) && hpInt Xx Xy then Nat.add acc.crossings 1 else acc.crossings
        let wx := sSub p1.qx pS.qx
        let wy := sSub p1.qy pS.qy
        let (rwx, rwy) := rotVec P b1 wx wy
        let tcr := bodyTCross P b1 rwx rwy
        let crad := sameBodyCrad P b1 wx wy
        addSameBodyChord P b1 wx wy cr acc (sAdd (sPos ps) tcr) crad

private lemma edgeRunStep_nonDisk_eq (P : Pose8) (b1 : BodyId) (hb1 : b1 ≠ .d) (a1 m1 : Nat) (acc : TayAcc)
    (hm : Nat.beq m1 0 = false) :
    edgeRunStep P b1 a1 m1 acc =
      let n1 := bodyLen b1; let idx1 := Nat.mod (Nat.add a1 m1) n1
      let p1 := bodyGet b1 idx1; let (rq1x, rq1y) := rotVec P b1 p1.qx p1.qy
      let (Xx, Xy) := addTrans P b1 rq1x rq1y; let Xn := normUb Xx.mag Xy.mag
      let ps := Nat.mul (prefDiff b1 a1 m1) LIFT2
      let pS := bodyGet b1 a1; let (rsx, rsy) := rotVec P b1 pS.qx pS.qy
      let (xs, ys) := addTrans P b1 rsx rsy; let eps1 := bodyEps b1
      let runRad := Nat.mul (Nat.add (Nat.add (normUb xs.mag ys.mag) Xn) eps1) eps1
      if !(sPosGt (sCross xs ys Xx Xy) runRad) then failTayAcc
      else if !(Nat.beq eps1 0) && (Nat.ble ys.mag eps1 || Nat.ble Xy.mag eps1) then failTayAcc
      else
        let cr := if !(hpInt xs ys) && hpInt Xx Xy then Nat.add acc.crossings 1 else acc.crossings
        let wx := sSub p1.qx pS.qx; let wy := sSub p1.qy pS.qy
        let (rwx, rwy) := rotVec P b1 wx wy
        let tcr := bodyTCross P b1 rwx rwy
        addSameBodyChord P b1 wx wy cr acc (sAdd (sPos ps) tcr) (sameBodyCrad P b1 wx wy) := by
  cases b1 with
  | d => exact absurd rfl hb1
  | b3 | b5 | b7 => unfold edgeRunStep; dsimp only; rw [hm]; rfl

private def edgeBridgeStep (P : Pose8) (b1 b2 : BodyId) (idx1 a2 : Nat) (acc1 : TayAcc) : TayAcc :=
  let p1 := bodyGet b1 idx1
  let (rq1x, rq1y) := rotVec P b1 p1.qx p1.qy
  let (Xx, Xy) := addTrans P b1 rq1x rq1y
  let Xn := normUb Xx.mag Xy.mag
  let p2 := bodyGet b2 a2
  let (rq2x, rq2y) := rotVec P b2 p2.qx p2.qy
  let (Yx, Yy) := addTrans P b2 rq2x rq2y
  let eps1 := bodyEps b1
  let eps2 := bodyEps b2
  if (!(Nat.beq eps1 0) && Nat.ble Xy.mag eps1) || (!(Nat.beq eps2 0) && Nat.ble Yy.mag eps2) then
    failTayAcc
  else
  let cr2 := if !(hpInt Xx Xy) && hpInt Yx Yy then Nat.add acc1.crossings 1 else acc1.crossings
  let sameNonDisk := isSameNonDisk b1 b2
  if sameNonDisk then
    let axb := sMulNat (sCross p1.qx p1.qy p2.qx p2.qy) LIFT2
    let wx := sSub p2.qx p1.qx
    let wy := sSub p2.qy p1.qy
    let (rwx, rwy) := rotVec P b1 wx wy
    let tcr := bodyTCross P b1 rwx rwy
    let cv := sAdd axb tcr
    let crad := sameBodyCrad P b1 wx wy
    if !(sPosGt cv crad) then failTayAcc
    else addSameBodyChord P b1 wx wy cr2 acc1 cv crad
  else
    let rX := bodyRX P b1 p1.qr
    let rY := bodyRX P b2 p2.qr
    let Yn := normUb Yx.mag Yy.mag
    let cv := sCross Xx Xy Yx Yy
    let crad := Nat.add (Nat.add (Nat.mul Xn rY) (Nat.mul Yn rX)) (Nat.mul rX rY)
    if !(sPosGt cv crad) then failTayAcc
    else crossBridgeAcc P b1 b2 idx1 a2 cr2 acc1

private lemma edgeBridgeStep_eq_fail_hp (P : Pose8) (b1 b2 : BodyId) (idx1 a2 : Nat) (acc1 : TayAcc)
    (h : let p1 := bodyGet b1 idx1; let (rq1x, rq1y) := rotVec P b1 p1.qx p1.qy
         let (_, Xy) := addTrans P b1 rq1x rq1y
         let p2 := bodyGet b2 a2; let (rq2x, rq2y) := rotVec P b2 p2.qx p2.qy
         let (_, Yy) := addTrans P b2 rq2x rq2y
         let eps1 := bodyEps b1; let eps2 := bodyEps b2
         ((!(Nat.beq eps1 0) && Nat.ble Xy.mag eps1) || (!(Nat.beq eps2 0) && Nat.ble Yy.mag eps2)) = true) :
    edgeBridgeStep P b1 b2 idx1 a2 acc1 = failTayAcc := by
  unfold edgeBridgeStep; dsimp only at h ⊢; rw [h]; rfl

private lemma edgeBridgeStep_eq_same (P : Pose8) (b1 : BodyId) (idx1 a2 : Nat) (acc1 : TayAcc)
    (hbr : let p1 := bodyGet b1 idx1; let (rq1x, rq1y) := rotVec P b1 p1.qx p1.qy
           let (_, Xy) := addTrans P b1 rq1x rq1y
           let p2 := bodyGet b1 a2; let (rq2x, rq2y) := rotVec P b1 p2.qx p2.qy
           let (_, Yy) := addTrans P b1 rq2x rq2y
           let eps1 := bodyEps b1
           ((!(Nat.beq eps1 0) && Nat.ble Xy.mag eps1) || (!(Nat.beq eps1 0) && Nat.ble Yy.mag eps1)) = false)
    (hsame : isSameNonDisk b1 b1 = true) :
    edgeBridgeStep P b1 b1 idx1 a2 acc1 =
      let p1 := bodyGet b1 idx1; let (rq1x, rq1y) := rotVec P b1 p1.qx p1.qy
      let (Xx, Xy) := addTrans P b1 rq1x rq1y
      let p2 := bodyGet b1 a2; let (rq2x, rq2y) := rotVec P b1 p2.qx p2.qy
      let (Yx, Yy) := addTrans P b1 rq2x rq2y
      let cr2 := if !(hpInt Xx Xy) && hpInt Yx Yy then Nat.add acc1.crossings 1 else acc1.crossings
      let axb := sMulNat (sCross p1.qx p1.qy p2.qx p2.qy) LIFT2
      let wx := sSub p2.qx p1.qx; let wy := sSub p2.qy p1.qy
      let (rwx, rwy) := rotVec P b1 wx wy
      let tcr := bodyTCross P b1 rwx rwy
      let cv := sAdd axb tcr; let crad := sameBodyCrad P b1 wx wy
      if !(sPosGt cv crad) then failTayAcc else addSameBodyChord P b1 wx wy cr2 acc1 cv crad := by
  unfold edgeBridgeStep; dsimp only at hbr ⊢; simp only [hbr, hsame, Bool.false_eq_true, ↓reduceIte]

private lemma edgeBridgeStep_eq_cross (P : Pose8) (b1 b2 : BodyId) (idx1 a2 : Nat) (acc1 : TayAcc)
    (hbr : let p1 := bodyGet b1 idx1; let (rq1x, rq1y) := rotVec P b1 p1.qx p1.qy
           let (_, Xy) := addTrans P b1 rq1x rq1y
           let p2 := bodyGet b2 a2; let (rq2x, rq2y) := rotVec P b2 p2.qx p2.qy
           let (_, Yy) := addTrans P b2 rq2x rq2y
           let eps1 := bodyEps b1; let eps2 := bodyEps b2
           ((!(Nat.beq eps1 0) && Nat.ble Xy.mag eps1) || (!(Nat.beq eps2 0) && Nat.ble Yy.mag eps2)) = false)
    (hdiff : isSameNonDisk b1 b2 = false) :
    edgeBridgeStep P b1 b2 idx1 a2 acc1 =
      let p1 := bodyGet b1 idx1; let (rq1x, rq1y) := rotVec P b1 p1.qx p1.qy
      let (Xx, Xy) := addTrans P b1 rq1x rq1y; let Xn := normUb Xx.mag Xy.mag
      let p2 := bodyGet b2 a2; let (rq2x, rq2y) := rotVec P b2 p2.qx p2.qy
      let (Yx, Yy) := addTrans P b2 rq2x rq2y; let Yn := normUb Yx.mag Yy.mag
      let cr2 := if !(hpInt Xx Xy) && hpInt Yx Yy then Nat.add acc1.crossings 1 else acc1.crossings
      let rX := bodyRX P b1 p1.qr; let rY := bodyRX P b2 p2.qr
      let cv := sCross Xx Xy Yx Yy
      let crad := Nat.add (Nat.add (Nat.mul Xn rY) (Nat.mul Yn rX)) (Nat.mul rX rY)
      if !(sPosGt cv crad) then failTayAcc else crossBridgeAcc P b1 b2 idx1 a2 cr2 acc1 := by
  unfold edgeBridgeStep; dsimp only at hbr ⊢; simp only [hbr, hdiff, Bool.false_eq_true, ↓reduceIte]

private lemma evalEdge8_eq_steps (P : Pose8) (lk : LeafK) (it1 it2 : Nat) (acc : TayAcc)
    (hok : acc.ok = true) :
    let (b1, a1, m1) := unpackItem it1
    let (b2, a2, _) := unpackItem it2
    evalEdge8 P lk it1 it2 acc =
      if !(bodyAllowed lk b1) || !(bodyAllowed lk b2) || Nat.ble (bodyLen b1) a1 ||
         Nat.ble (bodyLen b1) m1 || Nat.ble (bodyLen b2) a2 then
        failTayAcc
      else
        let acc1 := edgeRunStep P b1 a1 m1 acc
        if !acc1.ok then failTayAcc
        else edgeBridgeStep P b1 b2 (Nat.mod (Nat.add a1 m1) (bodyLen b1)) a2 acc1 := by
  unfold evalEdge8
  simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rcases unpackItem it1 with ⟨b1, a1, m1⟩
  rcases unpackItem it2 with ⟨b2, a2, m2⟩
  cases b1 <;> cases b2 <;> rfl

/-- Soundness of a single `evalEdge8` step (run + bridge). -/
private def evalEdge8_sound {P : Pose8} {c : Param8D} {δ : Fin 8 → ℝ} {lk : LeafK}
    {it1 it2 cap : Nat} {acc : TayAcc} {f : ℝ → ℝ}
    (hP : PoseBounds P c δ)
    (htb : TayBound lk δ f acc) (hcap_acc : TayCaps cap acc) (hcap : cap + 2 ≤ 200000)
    (hok_in : acc.ok = true)
    (hok_out : (evalEdge8 P lk it1 it2 acc).ok = true) :
    let acc' := evalEdge8 P lk it1 it2 acc
    let (b1, a1, m1) := unpackItem it1
    let (b2, a2, _) := unpackItem it2
    TayBound lk δ (fun s => f s + itemEdgeSum cross2 (posePt8 c δ s) it1 it2) acc' ×'
    PLift (TayCaps (cap + 2) acc' ∧
      bodyAllowed lk b1 = true ∧ bodyAllowed lk b2 = true ∧
      a1 < bodyLen b1 ∧ m1 < bodyLen b1 ∧ a2 < bodyLen b2 ∧
      acc.crossings ≤ acc'.crossings ∧
      (∀ s ∈ Icc (0 : ℝ) 1, itemEdgeAll (fun u v => 0 < cross2 u v) (posePt8 c δ s) it1 it2) ∧
      itemEdgeSum stepAngle (posePt8 c δ 0) it1 it2 =
        angle02pi (posePt8 c δ 0 b2 a2) - angle02pi (posePt8 c δ 0 b1 a1) +
        ((acc'.crossings - acc.crossings : Nat) : ℝ) * (2 * Real.pi)) := by
  have hW_pos : (0 : ℝ) < (W_INT : ℝ) := by unfold W_INT; norm_num
  have hW2_pos : (0 : ℝ) < (W_INT : ℝ) ^ 2 := sq_pos_of_pos hW_pos
  have hW_val : W_INT = 67108864 := rfl
  have hS_val : S_INT = 1048576 := rfl
  have hL2_val : LIFT2 = 4096 := rfl
  have hW2_eq_L2S2 : (W_INT : ℝ) ^ 2 = (LIFT2 : ℝ) * (S_INT : ℝ) ^ 2 := by
    unfold W_INT LIFT2 S_INT; norm_num
  have hL2_ne : (LIFT2 : ℝ) ≠ 0 := by unfold LIFT2; norm_num
  have hS2_ne : (S_INT : ℝ) ^ 2 ≠ 0 := by unfold S_INT; norm_num
  have hev0 := evalEdge8_eq_steps P lk it1 it2 acc hok_in
  rcases hup1 : unpackItem it1 with ⟨b1, a1, m1⟩
  rcases hup2 : unpackItem it2 with ⟨b2, a2, m2⟩
  rw [hup1, hup2] at hev0
  dsimp only at hev0
  have hguards_f : (!(bodyAllowed lk b1) || !(bodyAllowed lk b2) || Nat.ble (bodyLen b1) a1 ||
      Nat.ble (bodyLen b1) m1 || Nat.ble (bodyLen b2) a2) = false := by
    by_contra hne
    have ht : (!(bodyAllowed lk b1) || !(bodyAllowed lk b2) || Nat.ble (bodyLen b1) a1 ||
        Nat.ble (bodyLen b1) m1 || Nat.ble (bodyLen b2) a2) = true := by
      cases h : (!(bodyAllowed lk b1) || !(bodyAllowed lk b2) || Nat.ble (bodyLen b1) a1 ||
          Nat.ble (bodyLen b1) m1 || Nat.ble (bodyLen b2) a2) <;> simp_all
    rw [hev0, ht] at hok_out; simp [failTayAcc] at hok_out
  rw [hguards_f] at hev0
  simp only [Bool.false_eq_true, ↓reduceIte] at hev0
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hguards_f
  have ha1 : bodyAllowed lk b1 = true := hguards_f.1.1.1.1
  have ha2 : bodyAllowed lk b2 = true := hguards_f.1.1.1.2
  have ha1_lt : a1 < bodyLen b1 := natBle_false.mp hguards_f.1.1.2
  have hm1_lt : m1 < bodyLen b1 := natBle_false.mp hguards_f.1.2
  have ha2_lt : a2 < bodyLen b2 := natBle_false.mp hguards_f.2
  set idx1 := Nat.mod (Nat.add a1 m1) (bodyLen b1)
  have hidx1_lt : idx1 < bodyLen b1 := Nat.mod_lt _ (bodyLen_pos b1)
  set p1 := bodyGet b1 idx1
  set rq1x := (rotVec P b1 p1.qx p1.qy).1
  set rq1y := (rotVec P b1 p1.qx p1.qy).2
  set Xx := (addTrans P b1 rq1x rq1y).1
  set Xy := (addTrans P b1 rq1x rq1y).2
  set Xn := normUb Xx.mag Xy.mag
  set acc1 : TayAcc := edgeRunStep P b1 a1 m1 acc
  have hacc1_ok : acc1.ok = true := by
    by_contra hne
    have hf : acc1.ok = false := by cases h : acc1.ok <;> simp_all
    rw [hev0] at hok_out
    simp only [show (!acc1.ok) = true by simp [hf], ↓reduceIte, failTayAcc] at hok_out
    cases hok_out
  have hev_br : evalEdge8 P lk it1 it2 acc = edgeBridgeStep P b1 b2 idx1 a2 acc1 := by
    rw [hev0]; simp only [show (!acc1.ok) = false by simp [hacc1_ok], Bool.false_eq_true, ↓reduceIte]
  -- Step 1: Run soundness (`acc → acc1`)
  let f_run : ℝ → ℝ := fun s =>
    ∑ j : Fin m1, cross2 (posePt8 c δ s b1 ((a1 + j.1) % bodyLen b1))
                         (posePt8 c δ s b1 ((a1 + j.1 + 1) % bodyLen b1))
  have hrun : TayBound lk δ (fun s => f s + f_run s) acc1 ×'
      PLift (TayCaps (cap + 1) acc1 ∧
        acc.crossings ≤ acc1.crossings ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ j : Fin m1,
          0 < cross2 (posePt8 c δ s b1 ((a1 + j.1) % bodyLen b1))
                     (posePt8 c δ s b1 ((a1 + j.1 + 1) % bodyLen b1))) ∧
        (∑ j : Fin m1, stepAngle (posePt8 c δ 0 b1 ((a1 + j.1) % bodyLen b1))
                                 (posePt8 c δ 0 b1 ((a1 + j.1 + 1) % bodyLen b1))) =
          angle02pi (posePt8 c δ 0 b1 idx1) - angle02pi (posePt8 c δ 0 b1 a1) +
          ((acc1.crossings - acc.crossings : Nat) : ℝ) * (2 * Real.pi)) := by
    by_cases hm0 : m1 = 0
    · have hacc1_eq : acc1 = acc := by simp [acc1, edgeRunStep, natBeq_true.mpr hm0]
      have hidx_eq : idx1 = a1 := by simp [idx1, hm0, natMod_eq, Nat.mod_eq_of_lt ha1_lt]
      have hfrun0 : (fun s => f s + f_run s) = f := by ext s; simp [f_run, hm0]
      rw [hacc1_eq, hfrun0]
      refine ⟨htb, ⟨hcap_acc.mono (Nat.le_succ _), le_refl _,
        fun _ _ j => Fin.elim0 (hm0 ▸ j), by simp [hm0, hidx_eq]⟩⟩
    · have hm_pos : 0 < m1 := Nat.pos_of_ne_zero hm0
      have hbeq_f : Nat.beq m1 0 = false := natBeq_false.mpr hm0
      have hps_le : Nat.mul (prefDiff b1 a1 m1) LIFT2 ≤ 40000000000000000 :=
        prefDiff_mul_LIFT2_le b1 ha1_lt hm1_lt
      have hps_eq : ((Nat.mul (prefDiff b1 a1 m1) LIFT2 : Nat) : ℝ) / (W_INT : ℝ) ^ 2 =
          (prefDiff b1 a1 m1 : ℝ) / (S_INT : ℝ) ^ 2 := by
        rw [natMul_eq, Nat.cast_mul, hW2_eq_L2S2]; field_simp [hL2_ne, hS2_ne]
      by_cases hb1_d : b1 = .d
      · subst hb1_d
        have hacc1_d : acc1 = ⟨true,
            if Nat.ble lenD (Nat.add a1 m1) then Nat.add acc.crossings 1 else acc.crossings,
            Nat.add acc.valLb (Nat.mul (prefDiff .d a1 m1) LIFT2),
            acc.gb3, acc.gb5, acc.gb7, acc.hl1, acc.hl2⟩ := by
          simp [acc1, edgeRunStep, hbeq_f, bodyLen]
        have hfrun_eq : f_run = fun _ => (prefDiff .d a1 m1 : ℝ) / (S_INT : ℝ) ^ 2 := by
          ext s; dsimp only [f_run]; simp only [posePt8]
          exact (prefDiff_eq_sum_cross2 .d ha1_lt hm1_lt).symm
        have hc := tayBound_add_const (cap := cap) (ps := Nat.mul (prefDiff .d a1 m1) LIFT2)
          (cr := if Nat.ble lenD (Nat.add a1 m1) then Nat.add acc.crossings 1 else acc.crossings)
          (c0 := (prefDiff .d a1 m1 : ℝ) / (S_INT : ℝ) ^ 2) htb hcap_acc
          (by have : CAP_UNIT = 100000000000000000 := rfl; omega) (by rw [hps_eq])
        rw [hacc1_d, hfrun_eq]
        refine ⟨hc.1, ⟨hc.2.down, ?_, ?_, ?_⟩⟩
        · split <;> simp
        · intro s _ j
          simp only [posePt8]
          have hmod : (a1 + j.1 + 1) % lenD = ((a1 + j.1) % lenD + 1) % lenD :=
            (Nat.mod_add_mod (a1 + j.1) lenD 1).symm
          change 0 < cross2 (bodyPt .d ((a1 + j.1) % lenD)) (bodyPt .d ((a1 + j.1 + 1) % lenD))
          rw [hmod]; exact bodyPt_step_cross2_pos .d (Nat.mod_lt _ (bodyLen_pos .d))
        · simp only [posePt8]
          have hd := disk_run_stepAngle ha1_lt hm1_lt
          change ∑ j : Fin m1, stepAngle (bodyPt .d ((a1 + j.1) % lenD)) (bodyPt .d ((a1 + j.1 + 1) % lenD)) = _
          rw [hd]
          have hidx_d : idx1 = (a1 + m1) % lenD := rfl
          rw [hidx_d]
          by_cases hwrap : lenD ≤ a1 + m1
          · simp [natBle_true.mpr hwrap, hwrap]
          · simp [hwrap]
      · have hb1_ne : b1 ≠ BodyId.d := hb1_d
        have hrun_step := edgeRunStep_nonDisk_eq P b1 hb1_ne a1 m1 acc hbeq_f
        set pS := bodyGet b1 a1
        set rsx := (rotVec P b1 pS.qx pS.qy).1
        set rsy := (rotVec P b1 pS.qx pS.qy).2
        set xs := (addTrans P b1 rsx rsy).1
        set ys := (addTrans P b1 rsx rsy).2
        set eps1 := bodyEps b1
        set runRad := Nat.mul (Nat.add (Nat.add (normUb xs.mag ys.mag) Xn) eps1) eps1
        have hrun_pos : sPosGt (sCross xs ys Xx Xy) runRad = true := by
          by_contra hne
          have hf : sPosGt (sCross xs ys Xx Xy) runRad = false := by cases h : sPosGt (sCross xs ys Xx Xy) runRad <;> simp_all
          have hfail : acc1 = failTayAcc := by
            change edgeRunStep P b1 a1 m1 acc = failTayAcc
            rw [hrun_step]
            change (if !(sPosGt (sCross xs ys Xx Xy) runRad) then failTayAcc else _) = failTayAcc
            rw [hf]; rfl
          rw [hfail] at hacc1_ok; simp [failTayAcc] at hacc1_ok
        have hrun_hp : (!(Nat.beq eps1 0) && (Nat.ble ys.mag eps1 || Nat.ble Xy.mag eps1)) = false := by
          by_contra hne
          have ht : (!(Nat.beq eps1 0) && (Nat.ble ys.mag eps1 || Nat.ble Xy.mag eps1)) = true := by
            cases h : (!(Nat.beq eps1 0) && (Nat.ble ys.mag eps1 || Nat.ble Xy.mag eps1)) <;> simp_all
          have hfail : acc1 = failTayAcc := by
            change edgeRunStep P b1 a1 m1 acc = failTayAcc
            rw [hrun_step]
            change (if !(sPosGt (sCross xs ys Xx Xy) runRad) then failTayAcc
                    else if (!(Nat.beq eps1 0) && (Nat.ble ys.mag eps1 || Nat.ble Xy.mag eps1)) then failTayAcc else _) = failTayAcc
            rw [hrun_pos, ht]; rfl
          rw [hfail] at hacc1_ok; simp [failTayAcc] at hacc1_ok
        set cr := if !(hpInt xs ys) && hpInt Xx Xy then Nat.add acc.crossings 1 else acc.crossings
        set wx := sSub p1.qx pS.qx
        set wy := sSub p1.qy pS.qy
        set rwx := (rotVec P b1 wx wy).1
        set rwy := (rotVec P b1 wx wy).2
        set ps := Nat.mul (prefDiff b1 a1 m1) LIFT2
        set tcr := bodyTCross P b1 rwx rwy
        have hacc1_eq : acc1 = addSameBodyChord P b1 wx wy cr acc (sAdd (sPos ps) tcr) (sameBodyCrad P b1 wx wy) := by
          change edgeRunStep P b1 a1 m1 acc = _
          rw [hrun_step]
          change (if !(sPosGt (sCross xs ys Xx Xy) runRad) then failTayAcc
                  else if (!(Nat.beq eps1 0) && (Nat.ble ys.mag eps1 || Nat.ble Xy.mag eps1)) then failTayAcc
                  else addSameBodyChord P b1 wx wy cr acc (sAdd (sPos ps) tcr) (sameBodyCrad P b1 wx wy)) = _
          rw [hrun_pos, hrun_hp]; rfl
        have hw_eq : (⟨wx.toReal / (S_INT : ℝ), wy.toReal / (S_INT : ℝ)⟩ : ℂ) =
            bodyPt b1 idx1 - bodyPt b1 a1 := (bodyPt_sub_eq_sSub b1 idx1 a1).symm
        have hw_le1 : ‖(⟨wx.toReal / (S_INT : ℝ), wy.toReal / (S_INT : ℝ)⟩ : ℂ)‖ ≤ 1 := by
          rw [hw_eq]; exact bodyPt_chord_norm_le_one hb1_ne hidx1_lt ha1_lt
        have hrmag := rotVec_mag_le hP b1 wx wy hw_le1
        have htcr_mag : tcr.mag ≤ 30000000000000000 := by
          have h1 : tcr.mag ≤ 2 * ((W_INT / 4) * (2 * W_INT)) := by
            cases b1 with
            | d => exact absurd rfl hb1_ne
            | b3 => exact sCross_mag_le hP.tx1_mag hP.ty1_mag hrmag.1 hrmag.2
            | b5 => exact sCross_mag_le hP.tx2_mag hP.ty2_mag hrmag.1 hrmag.2
            | b7 => exact sCross_mag_le hP.tx3_mag hP.ty3_mag hrmag.1 hrmag.2
          rw [hW_val] at h1; omega
        have hadd_mag : (sAdd (sPos ps) tcr).mag ≤ 90000000000000000 := by
          have h1 := sAdd_mag_le (a := sPos ps) (b := tcr) (by simpa [sPos] using hps_le) htcr_mag
          omega
        have hadd_eq : (sAdd (sPos ps) tcr).toReal / (W_INT : ℝ) ^ 2 =
            (prefDiff b1 a1 m1 : ℝ) / (S_INT : ℝ) ^ 2 + cross2
              (bodyT c b1)
              (⟨rwx.toReal / (W_INT : ℝ), rwy.toReal / (W_INT : ℝ)⟩ : ℂ) := by
          rw [SInt.toReal_sAdd, add_div]
          have h1 : (sPos ps).toReal / (W_INT : ℝ) ^ 2 = (prefDiff b1 a1 m1 : ℝ) / (S_INT : ℝ) ^ 2 := by
            simpa [SInt.toReal, sPos, ps] using hps_eq
          have h2 : tcr.toReal / (W_INT : ℝ) ^ 2 = cross2
              (bodyT c b1)
              (⟨rwx.toReal / (W_INT : ℝ), rwy.toReal / (W_INT : ℝ)⟩ : ℂ) := by
            cases b1 with
            | d => exact absurd rfl hb1_ne
            | b3 => dsimp only [tcr, bodyTCross, bodyT]; rw [SInt.toReal_sCross]; simp only [cross2, Param8D.t3, ← hP.tx1_eq, ← hP.ty1_eq]; ring
            | b5 => dsimp only [tcr, bodyTCross, bodyT]; rw [SInt.toReal_sCross]; simp only [cross2, Param8D.t5, ← hP.tx2_eq, ← hP.ty2_eq]; ring
            | b7 => dsimp only [tcr, bodyTCross, bodyT]; rw [SInt.toReal_sCross]; simp only [cross2, Param8D.t7, ← hP.tx3_eq, ← hP.ty3_eq]; ring
          rw [h1, h2]
        have hch := addSameBodyChord_sound (cr := cr) hP hb1_ne ha1 hw_le1 htb hcap_acc (by omega) hadd_mag hadd_eq
        have hfrun_eq : f_run = fun (s : ℝ) =>
            (prefDiff b1 a1 m1 : ℝ) / (S_INT : ℝ) ^ 2 + cross2
              (bodyT c b1 + (s : ℂ) * bodyDT δ b1)
              (unitVec (bodyPhi c b1 + s * bodyDPhi δ b1) *
                (⟨wx.toReal / (S_INT : ℝ), wy.toReal / (S_INT : ℝ)⟩ : ℂ)) := by
          ext s
          rw [hw_eq]
          dsimp only [f_run]
          have hsum := bodyPt_run_cross2_sum b1
            (bodyT c b1 + (s : ℂ) * bodyDT δ b1)
            (bodyPhi c b1 + s * bodyDPhi δ b1)
            ha1_lt hm1_lt
          have hpt : ∀ j, posePt8 c δ s b1 j =
              (bodyT c b1 + (s : ℂ) * bodyDT δ b1) + unitVec (bodyPhi c b1 + s * bodyDPhi δ b1) * bodyPt b1 j :=
            fun j => posePt8_affine c δ b1 j s
          simp_rw [hpt]
          simpa [idx1, natAdd_eq, natMod_eq] using hsum
        have ht_seg : ∀ s ∈ Icc (0 : ℝ) 1,
            ‖bodyT c b1 + (s : ℂ) * bodyDT δ b1‖ ≤ 3 / 8 :=
          fun s hs => by
            cases b1 with
            | d => exact absurd rfl hb1_ne
            | b3 => exact hP.t3_seg_norm s hs
            | b5 => exact hP.t5_seg_norm s hs
            | b7 => exact hP.t7_seg_norm s hs
        have hstep_pos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j : Fin m1,
            0 < cross2 (posePt8 c δ s b1 ((a1 + j.1) % bodyLen b1))
                       (posePt8 c δ s b1 ((a1 + j.1 + 1) % bodyLen b1)) := by
          intro s hs j
          have hmod : (a1 + j.1 + 1) % bodyLen b1 = ((a1 + j.1) % bodyLen b1 + 1) % bodyLen b1 :=
            (Nat.mod_add_mod (a1 + j.1) (bodyLen b1) 1).symm
          rw [hmod, posePt8_affine, posePt8_affine]
          exact reuleaux_step_pos_all_t hb1_ne (ht_seg s hs)
            (bodyPhi c b1 + s * bodyDPhi δ b1)
            (Nat.mod_lt (a1 + j.1) (bodyLen_pos b1))
        have hpS := mkPointApprox hP b1 ha1_lt
        have hpE := mkPointApprox hP b1 hidx1_lt
        have hend_pos : 0 < cross2 (posePt8 c δ 0 b1 a1) (posePt8 c δ 0 b1 idx1) := by
          have herr := cross2_approx_err hpS.X_norm hpE.X_norm hpS.pt0_err hpE.pt0_err
          have hrad_eq : (normUb xs.mag ys.mag : ℝ) / (W_INT : ℝ) * ((eps1 : ℝ) / (W_INT : ℝ)) +
              (Xn : ℝ) / (W_INT : ℝ) * ((eps1 : ℝ) / (W_INT : ℝ)) +
              (eps1 : ℝ) / (W_INT : ℝ) * ((eps1 : ℝ) / (W_INT : ℝ)) = (runRad : ℝ) / (W_INT : ℝ) ^ 2 := by
            dsimp only [runRad]; simp only [natAdd_eq, natMul_eq, Nat.cast_add, Nat.cast_mul]; ring
          change |cross2 (posePt8 c δ 0 b1 a1) (posePt8 c δ 0 b1 idx1) -
            cross2 (⟨xs.toReal / (W_INT : ℝ), ys.toReal / (W_INT : ℝ)⟩ : ℂ)
                   (⟨Xx.toReal / (W_INT : ℝ), Xy.toReal / (W_INT : ℝ)⟩ : ℂ)| ≤
            (normUb xs.mag ys.mag : ℝ) / (W_INT : ℝ) * ((eps1 : ℝ) / (W_INT : ℝ)) +
            (Xn : ℝ) / (W_INT : ℝ) * ((eps1 : ℝ) / (W_INT : ℝ)) +
            (eps1 : ℝ) / (W_INT : ℝ) * ((eps1 : ℝ) / (W_INT : ℝ)) at herr
          rw [hrad_eq] at herr
          have hgt : (runRad : ℝ) / (W_INT : ℝ) ^ 2 <
              cross2 (⟨xs.toReal / (W_INT : ℝ), ys.toReal / (W_INT : ℝ)⟩ : ℂ)
                     (⟨Xx.toReal / (W_INT : ℝ), Xy.toReal / (W_INT : ℝ)⟩ : ℂ) := by
            have h1 := div_lt_div_of_pos_right (SInt.sPosGt_real hrun_pos) hW2_pos
            rw [SInt.toReal_sCross] at h1
            have h2 : (xs.toReal * Xy.toReal - ys.toReal * Xx.toReal) / (W_INT : ℝ) ^ 2 =
                cross2 (⟨xs.toReal / (W_INT : ℝ), ys.toReal / (W_INT : ℝ)⟩ : ℂ)
                       (⟨Xx.toReal / (W_INT : ℝ), Xy.toReal / (W_INT : ℝ)⟩ : ℂ) := by
              simp only [cross2]; ring
            linarith
          have hlow := (abs_le.mp herr).1
          linarith
        have hguard_ys : eps1 = 0 ∨ eps1 < ys.mag := by
          by_cases he0 : eps1 = 0
          · exact Or.inl he0
          · right
            have h1 : Nat.ble ys.mag eps1 = false ∧ Nat.ble Xy.mag eps1 = false := by
              simpa [natBeq_false.mpr he0] using hrun_hp
            exact natBle_false.mp h1.1
        have hguard_Xy : eps1 = 0 ∨ eps1 < Xy.mag := by
          by_cases he0 : eps1 = 0
          · exact Or.inl he0
          · right
            have h1 : Nat.ble ys.mag eps1 = false ∧ Nat.ble Xy.mag eps1 = false := by
              simpa [natBeq_false.mpr he0] using hrun_hp
            exact natBle_false.mp h1.2
        have hhpS : hpInt xs ys = true ↔ hpProp (posePt8 c δ 0 b1 a1) :=
          hpInt_eq_hpProp_of_margin hpS.re_err hpS.im_err hguard_ys
        have hhpE : hpInt Xx Xy = true ↔ hpProp (posePt8 c δ 0 b1 idx1) :=
          hpInt_eq_hpProp_of_margin hpE.re_err hpE.im_err hguard_Xy
        have hang_run : (∑ j : Fin m1, stepAngle (posePt8 c δ 0 b1 ((a1 + j.1) % bodyLen b1))
                                                 (posePt8 c δ 0 b1 ((a1 + j.1 + 1) % bodyLen b1))) =
            angle02pi (posePt8 c δ 0 b1 idx1) - angle02pi (posePt8 c δ 0 b1 a1) +
            ((cr - acc.crossings : Nat) : ℝ) * (2 * Real.pi) := by
          have ht0 : ‖bodyT c b1‖ ≤ 3 / 8 := by
            simpa using ht_seg 0 ⟨le_refl 0, zero_le_one⟩
          have hpt0 : ∀ j, posePt8 c δ 0 b1 j = bodyT c b1 + unitVec (bodyPhi c b1) * bodyPt b1 j := fun j => by
            simpa using posePt8_affine c δ b1 j 0
          have hr := reuleaux_run_stepAngle hb1_ne ht0 (bodyPhi c b1) ha1_lt hm_pos hm1_lt
            (by simpa [hpt0, idx1, natAdd_eq, natMod_eq] using hend_pos)
          have hr' : (∑ j : Fin m1, stepAngle (posePt8 c δ 0 b1 ((a1 + j.1) % bodyLen b1))
                                              (posePt8 c δ 0 b1 ((a1 + j.1 + 1) % bodyLen b1))) =
              stepAngle (posePt8 c δ 0 b1 a1) (posePt8 c δ 0 b1 idx1) := by
            simp_rw [hpt0]; simpa [idx1, natAdd_eq, natMod_eq] using hr
          rw [hr', stepAngle_eq_angle02pi_sub hend_pos]
          congr 1
          by_cases hc_bool : (!(hpInt xs ys) && hpInt Xx Xy) = true
          · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc_bool
            have hcond : ¬hpProp (posePt8 c δ 0 b1 a1) ∧ hpProp (posePt8 c δ 0 b1 idx1) :=
              ⟨fun h => by rw [← hhpS] at h; rw [hc_bool.1] at h; exact Bool.false_ne_true h, hhpE.mp hc_bool.2⟩
            simp [cr, hc_bool, hcond]
          · have hc_f : (!(hpInt xs ys) && hpInt Xx Xy) = false := by
              cases h : (!(hpInt xs ys) && hpInt Xx Xy) <;> simp_all
            have hcond : ¬(¬hpProp (posePt8 c δ 0 b1 a1) ∧ hpProp (posePt8 c δ 0 b1 idx1)) := by
              rintro ⟨h1, h2⟩
              have hb1f : hpInt xs ys = false := by cases h : hpInt xs ys; rfl; exact absurd (hhpS.mp h) h1
              have hb2t : hpInt Xx Xy = true := hhpE.mpr h2
              simp [hb1f, hb2t] at hc_f
            simp [cr, hc_f, hcond]
        have hcr_ge : acc.crossings ≤ cr := by dsimp only [cr]; split <;> simp
        have hcr_acc1 : acc1.crossings = cr := by
          rw [hacc1_eq]; cases b1 with | d => exact absurd rfl hb1_ne | b3 | b5 | b7 => rfl
        rw [hacc1_eq, hfrun_eq]
        refine ⟨hch.1, ⟨hch.2.1.down, by rw [← hacc1_eq, hcr_acc1]; exact hcr_ge,
          hstep_pos, by rw [← hacc1_eq, hcr_acc1]; exact hang_run⟩⟩
  -- Step 2: Bridge soundness (`acc1 → acc2`)
  set p2 := bodyGet b2 a2
  set rq2x := (rotVec P b2 p2.qx p2.qy).1
  set rq2y := (rotVec P b2 p2.qx p2.qy).2
  set Yx := (addTrans P b2 rq2x rq2y).1
  set Yy := (addTrans P b2 rq2x rq2y).2
  set eps1 := bodyEps b1
  set eps2 := bodyEps b2
  have hbr_hp : ((!(Nat.beq eps1 0) && Nat.ble Xy.mag eps1) ||
      (!(Nat.beq eps2 0) && Nat.ble Yy.mag eps2)) = false := by
    by_contra hne
    have ht : ((!(Nat.beq eps1 0) && Nat.ble Xy.mag eps1) ||
        (!(Nat.beq eps2 0) && Nat.ble Yy.mag eps2)) = true := by
      cases h : ((!(Nat.beq eps1 0) && Nat.ble Xy.mag eps1) ||
          (!(Nat.beq eps2 0) && Nat.ble Yy.mag eps2)) <;> simp_all
    have hfail : evalEdge8 P lk it1 it2 acc = failTayAcc := by
      rw [hev_br]; exact edgeBridgeStep_eq_fail_hp P b1 b2 idx1 a2 acc1 ht
    rw [hfail] at hok_out; simp [failTayAcc] at hok_out
  have hbr_hp_orig := hbr_hp
  simp only [Bool.or_eq_false_iff] at hbr_hp
  have hpX := mkPointApprox hP b1 hidx1_lt
  have hpY := mkPointApprox hP b2 ha2_lt
  have hguard_X : eps1 = 0 ∨ eps1 < Xy.mag := by
    by_cases he0 : eps1 = 0
    · exact Or.inl he0
    · right; have h := hbr_hp.1; simp [natBeq_false.mpr he0] at h; exact natBle_false.mp h
  have hguard_Y : eps2 = 0 ∨ eps2 < Yy.mag := by
    by_cases he0 : eps2 = 0
    · exact Or.inl he0
    · right; have h := hbr_hp.2; simp [natBeq_false.mpr he0] at h; exact natBle_false.mp h
  have hhpX : hpInt Xx Xy = true ↔ hpProp (posePt8 c δ 0 b1 idx1) :=
    hpInt_eq_hpProp_of_margin hpX.re_err hpX.im_err hguard_X
  have hhpY : hpInt Yx Yy = true ↔ hpProp (posePt8 c δ 0 b2 a2) :=
    hpInt_eq_hpProp_of_margin hpY.re_err hpY.im_err hguard_Y
  set cr2 := if !(hpInt Xx Xy) && hpInt Yx Yy then Nat.add acc1.crossings 1 else acc1.crossings
  have hcr2_ge : acc1.crossings ≤ cr2 := by dsimp only [cr2]; split <;> simp
  have hbridge_ang : 0 < cross2 (posePt8 c δ 0 b1 idx1) (posePt8 c δ 0 b2 a2) →
      stepAngle (posePt8 c δ 0 b1 idx1) (posePt8 c δ 0 b2 a2) =
        angle02pi (posePt8 c δ 0 b2 a2) - angle02pi (posePt8 c δ 0 b1 idx1) +
        ((cr2 - acc1.crossings : Nat) : ℝ) * (2 * Real.pi) := by
    intro hpos0
    rw [stepAngle_eq_angle02pi_sub hpos0]
    congr 1
    by_cases hc_bool : (!(hpInt Xx Xy) && hpInt Yx Yy) = true
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc_bool
      have hcond : ¬hpProp (posePt8 c δ 0 b1 idx1) ∧ hpProp (posePt8 c δ 0 b2 a2) :=
        ⟨fun h => by rw [← hhpX] at h; rw [hc_bool.1] at h; exact Bool.false_ne_true h, hhpY.mp hc_bool.2⟩
      simp [cr2, hc_bool, hcond]
    · have hc_f : (!(hpInt Xx Xy) && hpInt Yx Yy) = false := by
        cases h : (!(hpInt Xx Xy) && hpInt Yx Yy) <;> simp_all
      have hcond : ¬(¬hpProp (posePt8 c δ 0 b1 idx1) ∧ hpProp (posePt8 c δ 0 b2 a2)) := by
        rintro ⟨h1, h2⟩
        have hb1f : hpInt Xx Xy = false := by cases h : hpInt Xx Xy; rfl; exact absurd (hhpX.mp h) h1
        have hb2t : hpInt Yx Yy = true := hhpY.mpr h2
        simp [hb1f, hb2t] at hc_f
      simp [cr2, hc_f, hcond]
  have hitemSum_eq : ∀ (F : ℂ → ℂ → ℝ) (s : ℝ),
      itemEdgeSum F (posePt8 c δ s) it1 it2 =
        (∑ j : Fin m1, F (posePt8 c δ s b1 ((a1 + j.1) % bodyLen b1))
                         (posePt8 c δ s b1 ((a1 + j.1 + 1) % bodyLen b1))) +
        F (posePt8 c δ s b1 idx1) (posePt8 c δ s b2 a2) := by
    intro F s
    unfold itemEdgeSum
    rw [hup1, hup2]
    dsimp only [idx1]
    rw [Nat.mod_eq_of_lt ha2_lt, natAdd_eq, natMod_eq]
  have hitemAll_eq : ∀ s,
      itemEdgeAll (fun u v => 0 < cross2 u v) (posePt8 c δ s) it1 it2 ↔
        (∀ j : Fin m1, 0 < cross2 (posePt8 c δ s b1 ((a1 + j.1) % bodyLen b1))
                                  (posePt8 c δ s b1 ((a1 + j.1 + 1) % bodyLen b1))) ∧
        0 < cross2 (posePt8 c δ s b1 idx1) (posePt8 c δ s b2 a2) := by
    intro s
    unfold itemEdgeAll
    rw [hup1, hup2]
    dsimp only [idx1]
    rw [Nat.mod_eq_of_lt ha2_lt, natAdd_eq, natMod_eq]
  -- Split on `sameNonDisk`
  by_cases hsame : isSameNonDisk b1 b2 = true
  · have hb_eq : b2 = b1 ∧ b1 ≠ .d := by cases b1 <;> cases b2 <;> simp [isSameNonDisk] at hsame ⊢
    rcases hb_eq with ⟨hb2_eq, hb1_ne⟩
    subst b2
    set axb := sMulNat (sCross p1.qx p1.qy p2.qx p2.qy) LIFT2
    set wx := sSub p2.qx p1.qx
    set wy := sSub p2.qy p1.qy
    set rwx := (rotVec P b1 wx wy).1
    set rwy := (rotVec P b1 wx wy).2
    set tcr := bodyTCross P b1 rwx rwy
    set cv := sAdd axb tcr
    set crad := sameBodyCrad P b1 wx wy
    have hstep_same := edgeBridgeStep_eq_same P b1 idx1 a2 acc1 hbr_hp_orig hsame
    have hpos_same : sPosGt cv crad = true := by
      by_contra hne
      have hf : sPosGt cv crad = false := by cases h : sPosGt cv crad <;> simp_all
      have hfail : evalEdge8 P lk it1 it2 acc = failTayAcc := by
        rw [hev_br, hstep_same]; change (if !(sPosGt cv crad) then failTayAcc else _) = failTayAcc
        rw [hf]; rfl
      rw [hfail] at hok_out; simp [failTayAcc] at hok_out
    have hev_same : evalEdge8 P lk it1 it2 acc = addSameBodyChord P b1 wx wy cr2 acc1 cv crad := by
      rw [hev_br, hstep_same]
      change (if !(sPosGt cv crad) then failTayAcc else addSameBodyChord P b1 wx wy cr2 acc1 cv crad) = _
      rw [hpos_same]; rfl
    have hw_eq : (⟨wx.toReal / (S_INT : ℝ), wy.toReal / (S_INT : ℝ)⟩ : ℂ) =
        bodyPt b1 a2 - bodyPt b1 idx1 := (bodyPt_sub_eq_sSub b1 a2 idx1).symm
    have hw_le1 : ‖(⟨wx.toReal / (S_INT : ℝ), wy.toReal / (S_INT : ℝ)⟩ : ℂ)‖ ≤ 1 := by
      rw [hw_eq]; exact bodyPt_chord_norm_le_one hb1_ne ha2_lt hidx1_lt
    have hrmag := rotVec_mag_le hP b1 wx wy hw_le1
    have haxb_mag : axb.mag ≤ 30000000000000000 := by
      have hq1 := bodyPt_coords_le_S b1 hidx1_lt
      have hq2 := bodyPt_coords_le_S b1 ha2_lt
      have h1 : (sCross p1.qx p1.qy p2.qx p2.qy).mag ≤ 2 * (S_INT * S_INT) :=
        sCross_mag_le hq1.1 hq1.2 hq2.1 hq2.2
      have h2 : axb.mag = (sCross p1.qx p1.qy p2.qx p2.qy).mag * LIFT2 := by
        dsimp only [axb, sMulNat]; cases sCross p1.qx p1.qy p2.qx p2.qy ; rfl
      rw [h2, hL2_val]; rw [hS_val] at h1; omega
    have htcr_mag : tcr.mag ≤ 30000000000000000 := by
      have h1 : tcr.mag ≤ 2 * ((W_INT / 4) * (2 * W_INT)) := by
        cases b1 with
        | d => exact absurd rfl hb1_ne
        | b3 => exact sCross_mag_le hP.tx1_mag hP.ty1_mag hrmag.1 hrmag.2
        | b5 => exact sCross_mag_le hP.tx2_mag hP.ty2_mag hrmag.1 hrmag.2
        | b7 => exact sCross_mag_le hP.tx3_mag hP.ty3_mag hrmag.1 hrmag.2
      rw [hW_val] at h1; omega
    have hcv_mag : cv.mag ≤ 90000000000000000 := by
      have h1 : cv.mag ≤ 30000000000000000 + 30000000000000000 := sAdd_mag_le haxb_mag htcr_mag
      omega
    have hcv_eq : cv.toReal / (W_INT : ℝ) ^ 2 =
        cross2 (bodyPt b1 idx1) (bodyPt b1 a2) + cross2
          (bodyT c b1)
          (⟨rwx.toReal / (W_INT : ℝ), rwy.toReal / (W_INT : ℝ)⟩ : ℂ) := by
      dsimp only [cv]; rw [SInt.toReal_sAdd, add_div]
      have h1 : axb.toReal / (W_INT : ℝ) ^ 2 = cross2 (bodyPt b1 idx1) (bodyPt b1 a2) := by
        dsimp only [axb]; rw [SInt.toReal_sMulNat, SInt.toReal_sCross, hW2_eq_L2S2]
        simp only [bodyPt, ptComplex, p1, p2, cross2]; field_simp [hL2_ne, hS2_ne]
      have h2 : tcr.toReal / (W_INT : ℝ) ^ 2 = cross2
          (bodyT c b1)
          (⟨rwx.toReal / (W_INT : ℝ), rwy.toReal / (W_INT : ℝ)⟩ : ℂ) := by
        cases b1 with
        | d => exact absurd rfl hb1_ne
        | b3 => dsimp only [tcr, bodyTCross, bodyT]; rw [SInt.toReal_sCross]; simp only [cross2, Param8D.t3, ← hP.tx1_eq, ← hP.ty1_eq]; ring
        | b5 => dsimp only [tcr, bodyTCross, bodyT]; rw [SInt.toReal_sCross]; simp only [cross2, Param8D.t5, ← hP.tx2_eq, ← hP.ty2_eq]; ring
        | b7 => dsimp only [tcr, bodyTCross, bodyT]; rw [SInt.toReal_sCross]; simp only [cross2, Param8D.t7, ← hP.tx3_eq, ← hP.ty3_eq]; ring
      rw [h1, h2]
    have hch := addSameBodyChord_sound (cr := cr2) hP hb1_ne ha1 hw_le1 hrun.1 hrun.2.down.1 (by omega) hcv_mag hcv_eq
    have hbr_eq : ∀ s, cross2 (posePt8 c δ s b1 idx1) (posePt8 c δ s b1 a2) =
        cross2 (bodyPt b1 idx1) (bodyPt b1 a2) + cross2
          (bodyT c b1 + (s : ℂ) * bodyDT δ b1)
          (unitVec (bodyPhi c b1 + s * bodyDPhi δ b1) *
            (⟨wx.toReal / (S_INT : ℝ), wy.toReal / (S_INT : ℝ)⟩ : ℂ)) := fun s => by
      rw [hw_eq, posePt8_affine, posePt8_affine]
      exact cross2_same_body_decomp _ _ (bodyPt b1 idx1) (bodyPt b1 a2)
    have hbr_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < cross2 (posePt8 c δ s b1 idx1) (posePt8 c δ s b1 a2) := fun s hs => by
      rw [hbr_eq s]
      have herr := (abs_le.mp (hch.2.2.down s hs)).1
      have hgt : (crad : ℝ) / (W_INT : ℝ) ^ 2 < cv.toReal / (W_INT : ℝ) ^ 2 :=
        div_lt_div_of_pos_right (SInt.sPosGt_real hpos_same) hW2_pos
      linarith
    have hfn_eq : (fun s => f s + itemEdgeSum cross2 (posePt8 c δ s) it1 it2) =
        fun s => (f s + f_run s) +
          (cross2 (bodyPt b1 idx1) (bodyPt b1 a2) + cross2
            (bodyT c b1 + (s : ℂ) * bodyDT δ b1)
            (unitVec (bodyPhi c b1 + s * bodyDPhi δ b1) *
              (⟨wx.toReal / (S_INT : ℝ), wy.toReal / (S_INT : ℝ)⟩ : ℂ))) := by
      ext s; rw [hitemSum_eq, hbr_eq s]; dsimp only [f_run]; ring
    have hcr_out : (evalEdge8 P lk it1 it2 acc).crossings = cr2 := by
      rw [hev_same]; cases b1 with | d => exact absurd rfl hb1_ne | b3 | b5 | b7 => rfl
    dsimp only
    refine ⟨by rw [hev_same, hfn_eq]; exact hch.1,
      ⟨by rw [hev_same]; exact hch.2.1.down, ha1, ha2, ha1_lt, hm1_lt, ha2_lt,
       by rw [hcr_out]; exact le_trans hrun.2.down.2.1 hcr2_ge,
       fun s hs => (hitemAll_eq s).mpr ⟨hrun.2.down.2.2.1 s hs, hbr_pos s hs⟩,
       by
         rw [hitemSum_eq, hrun.2.down.2.2.2, hbridge_ang (hbr_pos 0 ⟨le_refl 0, zero_le_one⟩), hcr_out]
         have hc1 := hrun.2.down.2.1
         have hsub : ((cr2 - acc.crossings : Nat) : ℝ) =
             ((acc1.crossings - acc.crossings : Nat) : ℝ) + ((cr2 - acc1.crossings : Nat) : ℝ) := by
           have : cr2 - acc.crossings = (acc1.crossings - acc.crossings) + (cr2 - acc1.crossings) := by omega
           rw [this, Nat.cast_add]
         rw [hsub]; ring⟩⟩
  · have hdiff : isSameNonDisk b1 b2 = false := by
      cases h : isSameNonDisk b1 b2 <;> simp_all
    set rX := bodyRX P b1 p1.qr
    set rY := bodyRX P b2 p2.qr
    set Yn := normUb Yx.mag Yy.mag
    set cv := sCross Xx Xy Yx Yy
    set crad := Nat.add (Nat.add (Nat.mul Xn rY) (Nat.mul Yn rX)) (Nat.mul rX rY)
    have hstep_cross := edgeBridgeStep_eq_cross P b1 b2 idx1 a2 acc1 hbr_hp_orig hdiff
    have hpos_cross : sPosGt cv crad = true := by
      by_contra hne
      have hf : sPosGt cv crad = false := by cases h : sPosGt cv crad <;> simp_all
      have hfail : evalEdge8 P lk it1 it2 acc = failTayAcc := by
        rw [hev_br, hstep_cross]; change (if !(sPosGt cv crad) then failTayAcc else _) = failTayAcc
        rw [hf]; rfl
      rw [hfail] at hok_out; simp [failTayAcc] at hok_out
    have hcb := crossBridge_sound (cr2 := cr2) hP ha1 ha2 hidx1_lt ha2_lt hdiff
      hrun.1 hrun.2.down.1 (by omega) hpos_cross
    have hev_cross : evalEdge8 P lk it1 it2 acc = crossBridgeAcc P b1 b2 idx1 a2 cr2 acc1 := by
      rw [hev_br, hstep_cross]
      change (if !(sPosGt cv crad) then failTayAcc else crossBridgeAcc P b1 b2 idx1 a2 cr2 acc1) = _
      rw [hpos_cross]; rfl
    have hfn_eq : (fun s => f s + itemEdgeSum cross2 (posePt8 c δ s) it1 it2) =
        fun s => (f s + f_run s) + cross2 (posePt8 c δ s b1 idx1) (posePt8 c δ s b2 a2) := by
      ext s; rw [hitemSum_eq]; dsimp only [f_run]; ring
    have hcr_out : (evalEdge8 P lk it1 it2 acc).crossings = cr2 := by rw [hev_cross]; rfl
    dsimp only
    refine ⟨by rw [hev_cross, hfn_eq]; exact hcb.1,
      ⟨by rw [hev_cross]; exact hcb.2.1.down, ha1, ha2, ha1_lt, hm1_lt, ha2_lt,
       by rw [hcr_out]; exact le_trans hrun.2.down.2.1 hcr2_ge,
       fun s hs => (hitemAll_eq s).mpr ⟨hrun.2.down.2.2.1 s hs, hcb.2.2.down s hs⟩,
       by
         rw [hitemSum_eq, hrun.2.down.2.2.2, hbridge_ang (hcb.2.2.down 0 ⟨le_refl 0, zero_le_one⟩), hcr_out]
         have hc1 := hrun.2.down.2.1
         have hsub : ((cr2 - acc.crossings : Nat) : ℝ) =
             ((acc1.crossings - acc.crossings : Nat) : ℝ) + ((cr2 - acc1.crossings : Nat) : ℝ) := by
           have : cr2 - acc.crossings = (acc1.crossings - acc.crossings) + (cr2 - acc1.crossings) := by omega
           rw [this, Nat.cast_add]
         rw [hsub]; ring⟩⟩

/-- Helper: `evalWitLoop` preserves `acc.ok = false`. -/
private lemma evalWitLoop_fail (P : Pose8) (lk : LeafK) (first : Nat) :
    ∀ (items : List Nat) (acc : TayAcc), acc.ok = false → (evalWitLoop P lk first acc items).ok = false
  | [], acc, h => h
  | [last], acc, h => by simp [evalWitLoop, evalEdge8, h]
  | a :: b :: rest, acc, h => by
    apply evalWitLoop_fail P lk first (b :: rest)
    simp [evalEdge8, h]

/-- Soundness of `evalWitLoop` by induction on the item list. -/
private def evalWitLoop_sound {P : Pose8} {c : Param8D} {δ : Fin 8 → ℝ} {lk : LeafK}
    (hP : PoseBounds P c δ) (first : Nat) :
    ∀ (items : List Nat) {cap : Nat} {acc : TayAcc} {f : ℝ → ℝ},
      (hne : items ≠ []) →
      TayBound lk δ f acc → TayCaps cap acc → cap + 2 * items.length ≤ 200000 →
      acc.ok = true → (evalWitLoop P lk first acc items).ok = true →
      let ev := evalWitLoop P lk first acc items
      let (bf, af, _) := unpackItem first
      let (b0, a0, _) := unpackItem (items.head hne)
      TayBound lk δ (fun s => f s + cyclicItemSum cross2 (posePt8 c δ s) first items) ev ×'
      PLift (TayCaps (cap + 2 * items.length) ev ∧
        acc.crossings ≤ ev.crossings ∧
        (∀ it ∈ items, let (b, a, m) := unpackItem it; a < bodyLen b ∧ m < bodyLen b) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, cyclicItemAll (fun u v => 0 < cross2 u v) (posePt8 c δ s) first items) ∧
        cyclicItemSum stepAngle (posePt8 c δ 0) first items =
          angle02pi (posePt8 c δ 0 bf af) - angle02pi (posePt8 c δ 0 b0 a0) +
          ((ev.crossings - acc.crossings : Nat) : ℝ) * (2 * Real.pi))
  | [], _, _, _, hne, _, _, _, _, _ => absurd rfl hne
  | [last], cap, acc, f, _, htb, hcap_acc, hcap, hok_in, hok_out => by
    have hstep := evalEdge8_sound (it1 := last) (it2 := first) hP htb hcap_acc (by simp at hcap; omega) hok_in hok_out
    rcases hup1 : unpackItem last with ⟨b1, a1, m1⟩
    rcases hupf : unpackItem first with ⟨bf, af, mf⟩
    simp only [evalWitLoop, List.length_singleton, List.head_cons, cyclicItemSum, cyclicItemAll, hup1, hupf] at hstep ⊢
    rcases hstep.2.down with ⟨hcaps, _, _, ha1_lt, hm1_lt, _, hcr, hall, hang⟩
    refine ⟨hstep.1, ⟨hcaps, hcr, ?_, hall, hang⟩⟩
    intro it hit
    simp only [List.mem_singleton] at hit; subst hit
    rw [hup1]; exact ⟨ha1_lt, hm1_lt⟩
  | a :: b :: rest, cap, acc, f, _, htb, hcap_acc, hcap, hok_in, hok_out => by
    have hacc1_ok : (evalEdge8 P lk a b acc).ok = true := by
      by_contra hne
      have hf : (evalEdge8 P lk a b acc).ok = false := by cases h : (evalEdge8 P lk a b acc).ok <;> simp_all
      have hfail := evalWitLoop_fail P lk first (b :: rest) _ hf
      simp only [evalWitLoop] at hok_out; rw [hfail] at hok_out; cases hok_out
    have h1 := evalEdge8_sound (it1 := a) (it2 := b) hP htb hcap_acc (by simp at hcap; omega) hok_in hacc1_ok
    have h2 := evalWitLoop_sound hP first (b :: rest) (cap := cap + 2)
      (acc := evalEdge8 P lk a b acc)
      (f := fun s => f s + itemEdgeSum cross2 (posePt8 c δ s) a b)
      (List.cons_ne_nil b rest) h1.1 h1.2.down.1
      (by simp at hcap ⊢; omega) hacc1_ok hok_out
    rcases hupa : unpackItem a with ⟨ba, aa, ma⟩
    rcases hupb : unpackItem b with ⟨bb, ab, mb⟩
    rcases hupf : unpackItem first with ⟨bf, af, mf⟩
    have hfn_eq : (fun s => f s + cyclicItemSum cross2 (posePt8 c δ s) first (a :: b :: rest)) =
        fun s => (f s + itemEdgeSum cross2 (posePt8 c δ s) a b) +
          cyclicItemSum cross2 (posePt8 c δ s) first (b :: rest) := by
      ext s; simp only [cyclicItemSum]; ring
    have hlen_eq : cap + 2 * (a :: b :: rest).length = cap + 2 + 2 * (b :: rest).length := by simp; omega
    simp only [evalWitLoop, List.head_cons, hupa, hupb, hupf] at h1 h2 ⊢
    rcases h1.2.down with ⟨_, _, _, haa_lt, hma_lt, _, hc1, hall1, hang1⟩
    rcases h2.2.down with ⟨hcaps2, hc2, hmem2, hall2, hang2⟩
    refine ⟨by rw [hfn_eq]; exact h2.1,
      ⟨by rw [hlen_eq]; exact hcaps2,
       le_trans hc1 hc2,
       ?_,
       fun s hs => ⟨hall1 s hs, hall2 s hs⟩,
       ?_⟩⟩
    · intro it hit
      rcases List.mem_cons.mp hit with rfl | hmem
      · rw [hupa]; exact ⟨haa_lt, hma_lt⟩
      · exact hmem2 it hmem
    · simp only [cyclicItemSum]
      rw [hang1, hang2]
      have hsub : (((evalWitLoop P lk first (evalEdge8 P lk a b acc) (b :: rest)).crossings - acc.crossings : Nat) : ℝ) =
          (((evalEdge8 P lk a b acc).crossings - acc.crossings : Nat) : ℝ) +
          (((evalWitLoop P lk first (evalEdge8 P lk a b acc) (b :: rest)).crossings - (evalEdge8 P lk a b acc).crossings : Nat) : ℝ) := by
        have : (evalWitLoop P lk first (evalEdge8 P lk a b acc) (b :: rest)).crossings - acc.crossings =
            ((evalEdge8 P lk a b acc).crossings - acc.crossings) +
            ((evalWitLoop P lk first (evalEdge8 P lk a b acc) (b :: rest)).crossings - (evalEdge8 P lk a b acc).crossings) := by omega
        rw [this, Nat.cast_add]
      rw [hsub]; ring

/-- Single witness volume bound from `evalWitLoop` with `ev.ok = true` and `ev.crossings = 1`. -/
private lemma evalWitLoop_volume_ge {P : Pose8} {c p : Param8D} {K : Set Plane} {lk : LeafK}
    {first : Nat} {rest : List Nat}
    (hP : PoseBounds P c (disp8 c p)) (hK : CoversCore K p)
    (hlen : (first :: rest).length ≤ 64)
    (hok : (evalWitLoop P lk first emptyTayAcc (first :: rest)).ok = true)
    (hcr : (evalWitLoop P lk first emptyTayAcc (first :: rest)).crossings = 1) :
    ENNReal.ofReal ((1 / 2) * cyclicItemSum cross2 (posePt8 c (disp8 c p) 1) first (first :: rest)) ≤ volume K := by
  have hwit := evalWitLoop_sound hP first (first :: rest) (cap := 0) (acc := emptyTayAcc) (f := fun _ => 0)
    (List.cons_ne_nil first rest) (tayBound_zero lk (disp8 c p)) TayCaps.empty (by omega) rfl hok
  apply expandItems_volume_ge hK.1 (hK.2.1 zero_mem_disk) (fun s => posePt8 c (disp8 c p) s)
  · intro b idx; exact posePt8_continuousOn c (disp8 c p) b idx
  · intro it hit
    have h1 := hwit.2.down.2.2.1 it hit
    rcases unpackItem it with ⟨b, a, m⟩
    intro j _
    exact posePt8_mem_of_coversCore hK b (Nat.mod_lt _ (bodyLen_pos b))
  · exact hwit.2.down.2.2.2.1
  · have hang := hwit.2.down.2.2.2.2
    rw [hcr] at hang
    simp only [List.head_cons, emptyTayAcc, Nat.sub_zero, Nat.cast_one, one_mul, sub_self, zero_add] at hang
    exact hang

/-- Helper: `evalComboLoop` only increases `wsum`. -/
private lemma evalComboLoop_wsum_ge (P : Pose8) (lk : LeafK) :
    ∀ (ws : List WWit) (wsum : Nat) (acc : TayAcc) (wout : Nat) (aout : TayAcc),
      evalComboLoop P lk wsum acc ws = (true, wout, aout) → wsum ≤ wout
  | [], wsum, acc, wout, aout, h => by
    simp only [evalComboLoop, Prod.mk.injEq] at h; omega
  | ww :: rest, wsum, acc, wout, aout, h => by
    unfold evalComboLoop at h
    by_cases hbad1 : (Nat.beq ww.w 0 || !(Nat.ble ww.items.length 64)) = true
    · rw [hbad1] at h; simp at h
    · have hok1 : (Nat.beq ww.w 0 || !(Nat.ble ww.items.length 64)) = false := by
        cases h' : (Nat.beq ww.w 0 || !(Nat.ble ww.items.length 64)) <;> simp_all
      rw [hok1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hitems : ww.items with
      | nil => rw [hitems] at h; simp at h
      | cons first tail =>
        cases tail with
        | nil => rw [hitems] at h; simp at h
        | cons second tail2 =>
          rw [hitems] at h; dsimp only at h
          set ev := evalWitLoop P lk first emptyTayAcc (first :: second :: tail2)
          by_cases hbad2 : (!ev.ok || !(Nat.beq ev.crossings 1)) = true
          · rw [hbad2] at h; simp at h
          · have hok2 : (!ev.ok || !(Nat.beq ev.crossings 1)) = false := by
              cases h' : (!ev.ok || !(Nat.beq ev.crossings 1)) <;> simp_all
            rw [hok2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            have hrec := evalComboLoop_wsum_ge P lk rest (Nat.add wsum ww.w) _ wout aout h
            rw [natAdd_eq] at hrec; omega

/-- Soundness of `evalComboLoop` when final `wsum ≤ 1024`. -/
private def evalComboLoop_sound {P : Pose8} {c p : Param8D} {K : Set Plane} {lk : LeafK}
    (hP : PoseBounds P c (disp8 c p)) (hK : CoversCore K p) :
    ∀ (ws : List WWit) {wsum cap wout : Nat} {acc aout : TayAcc} {f : ℝ → ℝ},
      TayBound lk (disp8 c p) f acc → TayCaps cap acc →
      cap + 128 * (wout - wsum) ≤ 200000 → wsum ≤ wout →
      evalComboLoop P lk wsum acc ws = (true, wout, aout) →
      PSigma (fun F : ℝ → ℝ =>
        TayBound lk (disp8 c p) F aout ×'
        PLift (TayCaps (cap + 128 * (wout - wsum)) aout ∧
          (volume K ≠ ⊤ → F 1 ≤ f 1 + ((wout - wsum : Nat) : ℝ) * (2 * (volume K).toReal))))
  | [], wsum, cap, wout, acc, aout, f, htb, hcap_acc, _, _, h => by
    simp only [evalComboLoop, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩
    exact ⟨f, htb, ⟨by simpa using hcap_acc, fun _ => by simp⟩⟩
  | ww :: rest, wsum, cap, wout, acc, aout, f, htb, hcap_acc, hcap, hwle, h => by
    unfold evalComboLoop at h
    by_cases hbad1 : (Nat.beq ww.w 0 || !(Nat.ble ww.items.length 64)) = true
    · rw [hbad1] at h; simp at h
    · have hok1 : (Nat.beq ww.w 0 || !(Nat.ble ww.items.length 64)) = false := by
        cases h' : (Nat.beq ww.w 0 || !(Nat.ble ww.items.length 64)) <;> simp_all
      rw [hok1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hok1
      have hlen64 : ww.items.length ≤ 64 := natBle_true.mp hok1.2
      cases hitems : ww.items with
      | nil => rw [hitems] at h; simp at h
      | cons first tail =>
        cases tail with
        | nil => rw [hitems] at h; simp at h
        | cons second tail2 =>
          rw [hitems] at h; dsimp only at h
          set ev := evalWitLoop P lk first emptyTayAcc (first :: second :: tail2)
          by_cases hbad2 : (!ev.ok || !(Nat.beq ev.crossings 1)) = true
          · rw [hbad2] at h; simp at h
          · have hok2 : (!ev.ok || !(Nat.beq ev.crossings 1)) = false := by
              cases h' : (!ev.ok || !(Nat.beq ev.crossings 1)) <;> simp_all
            rw [hok2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hok2
            have hev_ok : ev.ok = true := hok2.1
            have hev_cr : ev.crossings = 1 := natBeq_true.mp hok2.2
            have hwsum_rec : Nat.add wsum ww.w ≤ wout :=
              evalComboLoop_wsum_ge P lk rest (Nat.add wsum ww.w) _ wout aout h
            rw [natAdd_eq] at hwsum_rec
            have hwit := evalWitLoop_sound hP first (first :: second :: tail2) (cap := 0)
              (acc := emptyTayAcc) (f := fun _ => 0) (List.cons_ne_nil _ _)
              (tayBound_zero lk (disp8 c p)) TayCaps.empty (by rw [hitems] at hlen64; omega) rfl hev_ok
            have hcap_ev : TayCaps 128 ev := hwit.2.down.1.mono (by rw [hitems] at hlen64; omega)
            have hstep_cap : cap + ww.w * 128 ≤ 200000 := by omega
            have hacc_w := accumWeighted_sound htb hwit.1 hcap_acc hcap_ev hstep_cap
            have hvol_wit := evalWitLoop_volume_ge hP hK (by rw [hitems] at hlen64; exact hlen64) hev_ok hev_cr
            have hrec := evalComboLoop_sound hP hK rest (wsum := wsum + ww.w) (cap := cap + ww.w * 128)
              (wout := wout) (acc := accumWeighted lk ww.w ev acc) (aout := aout)
              (f := fun s => f s + (ww.w : ℝ) * (0 + cyclicItemSum cross2 (posePt8 c (disp8 c p) s) first (first :: second :: tail2)))
              hacc_w.1 hacc_w.2.down
              (by omega) hwsum_rec h
            rcases hrec with ⟨F, hF_tb, hF_rest⟩
            have hcap_eq : cap + 128 * (wout - wsum) = cap + ww.w * 128 + 128 * (wout - (wsum + ww.w)) := by omega
            refine ⟨F, hF_tb, ⟨by rw [hcap_eq]; exact hF_rest.down.1, fun hne_top => ?_⟩⟩
            have hrec_b := hF_rest.down.2 hne_top
            have hwit_le : cyclicItemSum cross2 (posePt8 c (disp8 c p) 1) first (first :: second :: tail2) ≤
                2 * (volume K).toReal := by
              have h1 : ENNReal.ofReal ((1 / 2) * cyclicItemSum cross2 (posePt8 c (disp8 c p) 1) first (first :: second :: tail2)) ≤
                  ENNReal.ofReal (volume K).toReal := by
                rwa [ENNReal.ofReal_toReal hne_top]
              have h2 : (1 / 2) * cyclicItemSum cross2 (posePt8 c (disp8 c p) 1) first (first :: second :: tail2) ≤
                  (volume K).toReal :=
                (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
              linarith
            have hmul_w : (ww.w : ℝ) * cyclicItemSum cross2 (posePt8 c (disp8 c p) 1) first (first :: second :: tail2) ≤
                (ww.w : ℝ) * (2 * (volume K).toReal) :=
              mul_le_mul_of_nonneg_left hwit_le (Nat.cast_nonneg ww.w)
            have hsub_r : ((wout - wsum : Nat) : ℝ) = (ww.w : ℝ) + ((wout - (wsum + ww.w) : Nat) : ℝ) := by
              have : wout - wsum = ww.w + (wout - (wsum + ww.w)) := by omega
              rw [this, Nat.cast_add]
            rw [hsub_r]
            simp only [zero_add] at hrec_b
            linarith

private lemma target_2A_W2_div_ge :
    (167101 : ℝ) / 200000 ≤ (TARGET_2A_W2 : ℝ) / (2 * (W_INT : ℝ) ^ 2) := by
  have hW : W_INT = 67108864 := rfl
  have hT : TARGET_2A_W2 = 7525560013332373 := by decide
  rw [hW, hT]; norm_num

private lemma volume_ge_of_weighted_lb {K : Set Plane} {wsum : Nat} {F1 : ℝ}
    (hwpos : 0 < wsum)
    (hfin : ((TARGET_2A_W2 * wsum : Nat) : ℝ) / (W_INT : ℝ) ^ 2 ≤ F1)
    (hF_ub : volume K ≠ ⊤ → F1 ≤ (wsum : ℝ) * (2 * (volume K).toReal)) :
    ENNReal.ofReal ((167101 : ℝ) / 200000) ≤ volume K := by
  by_cases htop : volume K = ⊤
  · rw [htop]; exact le_top
  · have hub := hF_ub htop
    have hw_r : (0 : ℝ) < (wsum : ℝ) := by exact_mod_cast hwpos
    have hW2_pos : (0 : ℝ) < (W_INT : ℝ) ^ 2 := by unfold W_INT; norm_num
    have hV_ge : (TARGET_2A_W2 : ℝ) / (2 * (W_INT : ℝ) ^ 2) ≤ (volume K).toReal := by
      rw [Nat.cast_mul] at hfin
      have h1 : (TARGET_2A_W2 : ℝ) * (wsum : ℝ) / (W_INT : ℝ) ^ 2 ≤ (wsum : ℝ) * (2 * (volume K).toReal) :=
        le_trans hfin hub
      have h2 : (TARGET_2A_W2 : ℝ) / (2 * (W_INT : ℝ) ^ 2) * (2 * (wsum : ℝ)) ≤
          (volume K).toReal * (2 * (wsum : ℝ)) := by
        have hL : (TARGET_2A_W2 : ℝ) / (2 * (W_INT : ℝ) ^ 2) * (2 * (wsum : ℝ)) =
            (TARGET_2A_W2 : ℝ) * (wsum : ℝ) / (W_INT : ℝ) ^ 2 := by field_simp [ne_of_gt hW2_pos]
        linarith
      exact le_of_mul_le_mul_right h2 (by positivity)
    rw [← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal (le_trans target_2A_W2_div_ge hV_ge)

/-- Soundness of `checkTaylorLeaf` (both single-witness fast path and multi-witness convex combo). -/
theorem checkTaylorLeaf_sound {P : Pose8} {c p : Param8D} {K : Set Plane} {lk : LeafK} {ws : List WWit}
    (hP : PoseBounds P c (disp8 c p))
    (hok : checkTaylorLeaf P lk ws = true)
    (hK : CoversCore K p) :
    ENNReal.ofReal ((167101 : ℝ) / 200000) ≤ volume K := by
  unfold checkTaylorLeaf at hok
  cases ws with
  | nil => simp at hok
  | cons ww rest =>
    cases rest with
    | nil =>
      dsimp only at hok
      by_cases hbad1 : (Nat.beq ww.w 0 || !(Nat.ble ww.items.length 64)) = true
      · rw [hbad1] at hok; simp at hok
      · have hok1 : (Nat.beq ww.w 0 || !(Nat.ble ww.items.length 64)) = false := by
          cases h' : (Nat.beq ww.w 0 || !(Nat.ble ww.items.length 64)) <;> simp_all
        rw [hok1] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hok1
        have hlen64 : ww.items.length ≤ 64 := natBle_true.mp hok1.2
        cases hitems : ww.items with
        | nil => rw [hitems] at hok; simp at hok
        | cons first tail =>
          cases tail with
          | nil => rw [hitems] at hok; simp at hok
          | cons second tail2 =>
            rw [hitems] at hok; dsimp only at hok
            set ev := evalWitLoop P lk first emptyTayAcc (first :: second :: tail2)
            by_cases hbad2 : (!ev.ok || !(Nat.beq ev.crossings 1)) = true
            · rw [hbad2] at hok; simp at hok
            · have hok2 : (!ev.ok || !(Nat.beq ev.crossings 1)) = false := by
                cases h' : (!ev.ok || !(Nat.beq ev.crossings 1)) <;> simp_all
              rw [hok2] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
              simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hok2
              have hev_ok : ev.ok = true := hok2.1
              have hev_cr : ev.crossings = 1 := natBeq_true.mp hok2.2
              have hwit := evalWitLoop_sound hP first (first :: second :: tail2) (cap := 0)
                (acc := emptyTayAcc) (f := fun _ => 0) (List.cons_ne_nil _ _)
                (tayBound_zero lk (disp8 c p)) TayCaps.empty (by rw [hitems] at hlen64; omega) rfl hev_ok
              have hfin := finishTaylor_sound hP hwit.1
                (fun _ => hwit.2.down.1.h77.le_h77_ub (by rw [hitems] at hlen64; omega)) hok
              have hvol := evalWitLoop_volume_ge hP hK (by rw [hitems] at hlen64; exact hlen64) hev_ok hev_cr
              apply volume_ge_of_weighted_lb (wsum := 1) (F1 := 0 + cyclicItemSum cross2 (posePt8 c (disp8 c p) 1) first (first :: second :: tail2)) (by omega) hfin
              intro hne_top
              have h1 : ENNReal.ofReal ((1 / 2) * cyclicItemSum cross2 (posePt8 c (disp8 c p) 1) first (first :: second :: tail2)) ≤
                  ENNReal.ofReal (volume K).toReal := by rwa [ENNReal.ofReal_toReal hne_top]
              have h2 := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1
              simp only [Nat.cast_one, one_mul, zero_add]; linarith
    | cons ww2 rest2 =>
      dsimp only at hok
      rcases hcl : evalComboLoop P lk 0 emptyTayAcc (ww :: ww2 :: rest2) with ⟨ok, wsum, acc⟩
      rw [hcl] at hok; dsimp only at hok
      by_cases hbad : (!ok || Nat.beq wsum 0 || !(Nat.ble wsum 1024)) = true
      · rw [hbad] at hok; simp at hok
      · have hokc : (!ok || Nat.beq wsum 0 || !(Nat.ble wsum 1024)) = false := by
          cases h' : (!ok || Nat.beq wsum 0 || !(Nat.ble wsum 1024)) <;> simp_all
        rw [hokc] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hokc
        have hok_t : ok = true := hokc.1.1
        have hw_pos : 0 < wsum := Nat.pos_of_ne_zero (natBeq_false.mp hokc.1.2)
        have hw_le : wsum ≤ 1024 := natBle_true.mp hokc.2
        subst hok_t
        have hcombo := evalComboLoop_sound hP hK (ww :: ww2 :: rest2) (wsum := 0) (cap := 0)
          (wout := wsum) (acc := emptyTayAcc) (aout := acc) (f := fun _ => 0)
          (tayBound_zero lk (disp8 c p)) TayCaps.empty (by omega) (Nat.zero_le _) hcl
        rcases hcombo with ⟨F, hF_tb, hF_rest⟩
        have hfin := finishTaylor_sound hP hF_tb
          (fun _ => hF_rest.down.1.h77.le_h77_ub (by omega)) hok
        apply volume_ge_of_weighted_lb hw_pos hfin
        intro hne_top
        have h1 := hF_rest.down.2 hne_top
        simpa using h1

/-- Top-level soundness theorem for `checkTree` (invoked by `C13b/Cert/Chunk00..31.lean`). -/
theorem checkTree_sound {l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 : Nat}
    {t : CertTree} {K : Set Plane} {p : Param8D}
    (hv : ValidBox l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7)
    (hok : checkTree l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 t = true)
    (hK : CoversCore K p)
    (hp : InBox l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 p) :
    ENNReal.ofReal ((167101 : ℝ) / 200000) ≤ volume K := by
  induction t generalizing l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 with
  | leaf lk ws =>
    cases lk with
    | wedge =>
      exact False.elim (checkWedgeBox_sound (l1 := l1) (h0 := h0) hok hK hp.2.1 hp.2.2.1)
    | cut =>
      exact checkCutBox_sound hok hK hp
    | l0 | l1 | l2 =>
      simp only [checkTree, Bool.and_eq_true] at hok
      have he0 : (h0 - l0) % 2 = 0 := natBeq_true.mp hok.1.1.1.1.1.1.1.1
      have he1 : (h1 - l1) % 2 = 0 := natBeq_true.mp hok.1.1.1.1.1.1.1.2
      have he2 : (h2 - l2) % 2 = 0 := natBeq_true.mp hok.1.1.1.1.1.1.2
      have he3 : (h3 - l3) % 2 = 0 := natBeq_true.mp hok.1.1.1.1.1.2
      have he4 : (h4 - l4) % 2 = 0 := natBeq_true.mp hok.1.1.1.1.2
      have he5 : (h5 - l5) % 2 = 0 := natBeq_true.mp hok.1.1.1.2
      have he6 : (h6 - l6) % 2 = 0 := natBeq_true.mp hok.1.1.2
      have he7 : (h7 - l7) % 2 = 0 := natBeq_true.mp hok.1.2
      have hP := mkPose8_bounds hv he0 he1 he2 he3 he4 he5 he6 he7 hp
      exact checkTaylorLeaf_sound hP hok.2 hK
  | split d left right ihL ihR =>
    rcases hv with ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7,
                    hb0l, hb0h, hb1l, hb1h, hb2l, hb2h, hb3l, hb3h,
                    hb4l, hb4h, hb5l, hb5h, hb6l, hb6h, hb7l, hb7h⟩
    cases d with
    | d0 =>
      simp only [checkTree, Bool.and_eq_true, natAdd_eq, natDiv_eq] at hok
      exact inBox_split_d0 hl0 hp
        (fun hL => ihL (by unfold ValidBox; omega) hok.1 hL)
        (fun hR => ihR (by unfold ValidBox; omega) hok.2 hR)
    | d1 =>
      simp only [checkTree, Bool.and_eq_true, natAdd_eq, natDiv_eq] at hok
      exact inBox_split_d1 hl1 hp
        (fun hL => ihL (by unfold ValidBox; omega) hok.1 hL)
        (fun hR => ihR (by unfold ValidBox; omega) hok.2 hR)
    | d2 =>
      simp only [checkTree, Bool.and_eq_true, natAdd_eq, natDiv_eq] at hok
      exact inBox_split_d2 hl2 hp
        (fun hL => ihL (by unfold ValidBox; omega) hok.1 hL)
        (fun hR => ihR (by unfold ValidBox; omega) hok.2 hR)
    | d3 =>
      simp only [checkTree, Bool.and_eq_true, natAdd_eq, natDiv_eq] at hok
      exact inBox_split_d3 hl3 hp
        (fun hL => ihL (by unfold ValidBox; omega) hok.1 hL)
        (fun hR => ihR (by unfold ValidBox; omega) hok.2 hR)
    | d4 =>
      simp only [checkTree, Bool.and_eq_true, natAdd_eq, natDiv_eq] at hok
      exact inBox_split_d4 hl4 hp
        (fun hL => ihL (by unfold ValidBox; omega) hok.1 hL)
        (fun hR => ihR (by unfold ValidBox; omega) hok.2 hR)
    | d5 =>
      simp only [checkTree, Bool.and_eq_true, natAdd_eq, natDiv_eq] at hok
      exact inBox_split_d5 hl5 hp
        (fun hL => ihL (by unfold ValidBox; omega) hok.1 hL)
        (fun hR => ihR (by unfold ValidBox; omega) hok.2 hR)
    | d6 =>
      simp only [checkTree, Bool.and_eq_true, natAdd_eq, natDiv_eq] at hok
      exact inBox_split_d6 hl6 hp
        (fun hL => ihL (by unfold ValidBox; omega) hok.1 hL)
        (fun hR => ihR (by unfold ValidBox; omega) hok.2 hR)
    | d7 =>
      simp only [checkTree, Bool.and_eq_true, natAdd_eq, natDiv_eq] at hok
      exact inBox_split_d7 hl7 hp
        (fun hL => ihL (by unfold ValidBox; omega) hok.1 hL)
        (fun hR => ihR (by unfold ValidBox; omega) hok.2 hR)

end

end C13b
