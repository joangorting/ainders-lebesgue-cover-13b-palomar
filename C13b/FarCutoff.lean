/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license as described in the file LICENSE.
-/
module

public import C13b.Reduction
public import C13b.Far2DData

/-!
# Far-Translation Cutoffs (`‖t_3‖ ≥ R_3`, `‖t_5‖ ≥ R_5`, `‖t_7‖ ≥ R_7`)

Proves that any convex set `K` containing `disk` and an isometric copy `t + e^{iφ} B_n`
(`n ∈ {3, 5, 7}`) with `‖t‖ ≥ R_n / S_INT` satisfies `volume K ≥ ENNReal.ofReal (167101 / 200000)`:
- **Stage A (`‖t‖ ≥ 1/4`):** Reduces to `(73/100, 0) ∈ K'` and applies a single fixed 380-vertex
  star polygon `(73/100, 0) + treeD[67..445]` (exact area `2328884982959 / 2748779069440 ≈ 0.8472434 > 167101 / 200000`, zero `arccos`).
- **Stage B (`R_n / S_INT ≤ ‖t‖ ≤ 1/4`):** Reduces `t` into the `D_n` fundamental wedge and
  certifies `volume K ≥ 167101 / 200000` via the 84-leaf exact 2D linear tree `farTreeB3/5/7`.

Also provides the reusable list-based witness expansion engine (`expandItems`, `cyclicItemSum`,
`cyclicItemAll`) shared with `C13b/CertSound.lean`.
-/

@[expose] public section

open Set Metric MeasureTheory Complex Real
open scoped ENNReal

namespace C13b

-- ============================================================================
-- Section 1: Generic Witness List Expansion (Shared with `CertSound.lean`)
-- ============================================================================

/-- Expand a single packed item `(b, a, m)` into its `m + 1` consecutive vertices. -/
noncomputable def expandItem (posePt : BodyId → Nat → ℂ) (it : Nat) : List ℂ :=
  let (b, a, m) := unpackItem it
  (List.range (m + 1)).map fun j => posePt b ((a + j) % bodyLen b)

/-- Expand a list of packed items into a flat vertex list. -/
noncomputable def expandItems (posePt : BodyId → Nat → ℂ) (items : List Nat) : List ℂ :=
  items.flatMap (expandItem posePt)

/-- Contribution of item `it1` (its interior run + bridge edge to `it2`) to an edge sum `F`. -/
noncomputable def itemEdgeSum (F : ℂ → ℂ → ℝ) (posePt : BodyId → Nat → ℂ) (it1 it2 : Nat) : ℝ :=
  let (b1, a1, m1) := unpackItem it1
  let (b2, a2, _) := unpackItem it2
  let n1 := bodyLen b1
  (∑ j : Fin m1, F (posePt b1 ((a1 + j.1) % n1)) (posePt b1 ((a1 + j.1 + 1) % n1))) +
    F (posePt b1 ((a1 + m1) % n1)) (posePt b2 (a2 % bodyLen b2))

/-- Predicate asserting `P` on every interior step of `it1` and its bridge edge to `it2`. -/
def itemEdgeAll (P : ℂ → ℂ → Prop) (posePt : BodyId → Nat → ℂ) (it1 it2 : Nat) : Prop :=
  let (b1, a1, m1) := unpackItem it1
  let (b2, a2, _) := unpackItem it2
  let n1 := bodyLen b1
  (∀ j : Fin m1, P (posePt b1 ((a1 + j.1) % n1)) (posePt b1 ((a1 + j.1 + 1) % n1))) ∧
    P (posePt b1 ((a1 + m1) % n1)) (posePt b2 (a2 % bodyLen b2))

/-- Cyclic sum of `itemEdgeSum` along a list of items wrapping back to `first`. -/
noncomputable def cyclicItemSum (F : ℂ → ℂ → ℝ) (posePt : BodyId → Nat → ℂ) (first : Nat) :
    List Nat → ℝ
  | [] => 0
  | [last] => itemEdgeSum F posePt last first
  | a :: b :: rest => itemEdgeSum F posePt a b + cyclicItemSum F posePt first (b :: rest)

/-- Cyclic conjunction of `itemEdgeAll` along a list of items wrapping back to `first`. -/
def cyclicItemAll (P : ℂ → ℂ → Prop) (posePt : BodyId → Nat → ℂ) (first : Nat) :
    List Nat → Prop
  | [] => True
  | [last] => itemEdgeAll P posePt last first
  | a :: b :: rest => itemEdgeAll P posePt a b ∧ cyclicItemAll P posePt first (b :: rest)

/-- Sum of `F` over consecutive edges of a non-empty list `vs` ending with `(last, target)`. -/
noncomputable def listPathSum (F : ℂ → ℂ → ℝ) (target : ℂ) : List ℂ → ℝ
  | [] => 0
  | [x] => F x target
  | x :: y :: rest => F x y + listPathSum F target (y :: rest)

def listPathAll (P : ℂ → ℂ → Prop) (target : ℂ) : List ℂ → Prop
  | [] => True
  | [x] => P x target
  | x :: y :: rest => P x y ∧ listPathAll P target (y :: rest)

lemma expandItem_ne_nil (posePt : BodyId → Nat → ℂ) (it : Nat) :
    expandItem posePt it ≠ [] := by
  unfold expandItem
  rcases unpackItem it with ⟨b, a, m⟩
  simp [List.range_succ]

lemma expandItem_head (posePt : BodyId → Nat → ℂ) (it : Nat) :
    (expandItem posePt it).head (expandItem_ne_nil posePt it) =
      let (b, a, _) := unpackItem it
      posePt b (a % bodyLen b) := by
  have hgen : ∀ (b : BodyId) (a m : Nat) (h : ((List.range (m + 1)).map fun j => posePt b ((a + j) % bodyLen b)) ≠ []),
      ((List.range (m + 1)).map fun j => posePt b ((a + j) % bodyLen b)).head h = posePt b (a % bodyLen b) := by
    intro b a m h
    cases m <;> simp [List.range_succ_eq_map]
  rcases hup : unpackItem it with ⟨b, a, m⟩
  simp only [expandItem, hup]
  exact hgen b a m _

lemma expandItems_ne_nil (posePt : BodyId → Nat → ℂ) (first : Nat) (rest : List Nat) :
    expandItems posePt (first :: rest) ≠ [] := by
  simp only [expandItems, List.flatMap_cons, ne_eq, List.append_eq_nil_iff, not_and]
  intro h; exact absurd h (expandItem_ne_nil posePt first)

lemma listPathSum_append (F : ℂ → ℂ → ℝ) (target : ℂ) {xs ys : List ℂ}
    (hys : ys ≠ []) :
    listPathSum F target (xs ++ ys) =
      listPathSum F (ys.head hys) xs + listPathSum F target ys := by
  induction xs with
  | nil => simp [listPathSum]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => exact absurd rfl hys
      | cons y ys' => simp [listPathSum]
    | cons x2 xs' =>
      change listPathSum F target (x :: (x2 :: (xs' ++ ys))) = _
      simp only [listPathSum]
      have h1 : listPathSum F target ((x2 :: xs') ++ ys) =
          listPathSum F (ys.head hys) (x2 :: xs') + listPathSum F target ys := ih
      change F x x2 + listPathSum F target ((x2 :: xs') ++ ys) = _
      rw [h1]; ring

lemma listPathAll_append (P : ℂ → ℂ → Prop) (target : ℂ) {xs ys : List ℂ}
    (hys : ys ≠ []) :
    listPathAll P target (xs ++ ys) ↔
      listPathAll P (ys.head hys) xs ∧ listPathAll P target ys := by
  induction xs with
  | nil => simp [listPathAll]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => exact absurd rfl hys
      | cons y ys' => simp [listPathAll]
    | cons x2 xs' =>
      change listPathAll P target (x :: (x2 :: (xs' ++ ys))) ↔ _
      simp only [listPathAll]
      change (P x x2 ∧ listPathAll P target ((x2 :: xs') ++ ys)) ↔ _
      rw [ih, and_assoc]

private lemma listPathSum_range (F : ℂ → ℂ → ℝ) (g : Nat → ℂ) (target : ℂ) (m : Nat) :
    listPathSum F target ((List.range (m + 1)).map g) =
      (∑ j : Fin m, F (g j.1) (g (j.1 + 1))) + F (g m) target := by
  induction m generalizing g with
  | zero => simp [listPathSum]
  | succ m ih =>
    have hcons : (List.range (m + 2)).map g = g 0 :: (List.range (m + 1)).map (fun j => g (j + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
    rw [hcons]
    have hne : (List.range (m + 1)).map (fun j => g (j + 1)) ≠ [] := by simp
    cases htail : (List.range (m + 1)).map (fun j => g (j + 1)) with
    | nil => exact absurd htail hne
    | cons y ys =>
      have hy : y = g 1 := by
        have h1 := congrArg (List.head? ·) htail
        simp [List.range_succ_eq_map] at h1
        exact h1.symm
      change F (g 0) y + listPathSum F target (y :: ys) = _
      rw [← htail, ih (fun j => g (j + 1)), hy]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ]
      ring

private lemma listPathAll_range (P : ℂ → ℂ → Prop) (g : Nat → ℂ) (target : ℂ) (m : Nat) :
    listPathAll P target ((List.range (m + 1)).map g) ↔
      (∀ j : Fin m, P (g j.1) (g (j.1 + 1))) ∧ P (g m) target := by
  induction m generalizing g with
  | zero => simp [listPathAll]
  | succ m ih =>
    have hcons : (List.range (m + 2)).map g = g 0 :: (List.range (m + 1)).map (fun j => g (j + 1)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
    rw [hcons]
    have hne : (List.range (m + 1)).map (fun j => g (j + 1)) ≠ [] := by simp
    cases htail : (List.range (m + 1)).map (fun j => g (j + 1)) with
    | nil => exact absurd htail hne
    | cons y ys =>
      have hy : y = g 1 := by
        have h1 := congrArg (List.head? ·) htail
        simp [List.range_succ_eq_map] at h1
        exact h1.symm
      change (P (g 0) y ∧ listPathAll P target (y :: ys)) ↔ _
      rw [← htail, ih (fun j => g (j + 1)), hy]
      constructor
      · rintro ⟨h0, hrest, hlast⟩
        refine ⟨fun j => ?_, hlast⟩
        refine Fin.cases ?_ ?_ j
        · simpa using h0
        · intro k; simpa using hrest k
      · rintro ⟨hall, hlast⟩
        exact ⟨by simpa using hall 0, fun k => by simpa using hall k.succ, hlast⟩

lemma listPathSum_expandItems (F : ℂ → ℂ → ℝ) (posePt : BodyId → Nat → ℂ) (first : Nat) :
    ∀ items : List Nat,
      listPathSum F (let (b, a, _) := unpackItem first; posePt b (a % bodyLen b))
        (expandItems posePt items) =
        cyclicItemSum F posePt first items
  | [] => rfl
  | [last] => by
    simp only [expandItems, List.flatMap_cons, List.flatMap_nil, List.append_nil, cyclicItemSum]
    unfold expandItem itemEdgeSum
    rcases unpackItem last with ⟨b1, a1, m1⟩
    rcases unpackItem first with ⟨b2, a2, m2⟩
    simpa [add_assoc] using listPathSum_range F (fun j => posePt b1 ((a1 + j) % bodyLen b1))
      (posePt b2 (a2 % bodyLen b2)) m1
  | a :: b :: rest => by
    simp only [expandItems, List.flatMap_cons, cyclicItemSum]
    have hne : expandItems posePt (b :: rest) ≠ [] := expandItems_ne_nil posePt b rest
    change listPathSum F _ (expandItem posePt a ++ expandItems posePt (b :: rest)) = _
    rw [listPathSum_append F _ hne, listPathSum_expandItems F posePt first (b :: rest)]
    congr 1
    have hhead : (expandItems posePt (b :: rest)).head hne =
        (let (bb, ab, _) := unpackItem b; posePt bb (ab % bodyLen bb)) := by
      simp only [expandItems, List.flatMap_cons]
      rw [List.head_append_of_ne_nil (expandItem_ne_nil posePt b), expandItem_head]
    rw [hhead]
    unfold expandItem itemEdgeSum
    rcases unpackItem a with ⟨b1, a1, m1⟩
    rcases unpackItem b with ⟨b2, a2, m2⟩
    simpa [add_assoc] using listPathSum_range F (fun j => posePt b1 ((a1 + j) % bodyLen b1))
      (posePt b2 (a2 % bodyLen b2)) m1

lemma listPathAll_expandItems (P : ℂ → ℂ → Prop) (posePt : BodyId → Nat → ℂ) (first : Nat) :
    ∀ items : List Nat,
      listPathAll P (let (b, a, _) := unpackItem first; posePt b (a % bodyLen b))
        (expandItems posePt items) ↔
        cyclicItemAll P posePt first items
  | [] => Iff.rfl
  | [last] => by
    simp only [expandItems, List.flatMap_cons, List.flatMap_nil, List.append_nil, cyclicItemAll]
    unfold expandItem itemEdgeAll
    rcases unpackItem last with ⟨b1, a1, m1⟩
    rcases unpackItem first with ⟨b2, a2, m2⟩
    simpa [add_assoc] using listPathAll_range P (fun j => posePt b1 ((a1 + j) % bodyLen b1))
      (posePt b2 (a2 % bodyLen b2)) m1
  | a :: b :: rest => by
    simp only [expandItems, List.flatMap_cons, cyclicItemAll]
    have hne : expandItems posePt (b :: rest) ≠ [] := expandItems_ne_nil posePt b rest
    change listPathAll P _ (expandItem posePt a ++ expandItems posePt (b :: rest)) ↔ _
    rw [listPathAll_append P _ hne, listPathAll_expandItems P posePt first (b :: rest)]
    apply and_congr_left'
    have hhead : (expandItems posePt (b :: rest)).head hne =
        (let (bb, ab, _) := unpackItem b; posePt bb (ab % bodyLen bb)) := by
      simp only [expandItems, List.flatMap_cons]
      rw [List.head_append_of_ne_nil (expandItem_ne_nil posePt b), expandItem_head]
    rw [hhead]
    unfold expandItem itemEdgeAll
    rcases unpackItem a with ⟨b1, a1, m1⟩
    rcases unpackItem b with ⟨b2, a2, m2⟩
    simpa [add_assoc] using listPathAll_range P (fun j => posePt b1 ((a1 + j) % bodyLen b1))
      (posePt b2 (a2 % bodyLen b2)) m1

private lemma getElem_eq_of_eq {α : Type*} (l : List α) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

lemma sum_fin_eq_listPathSum (F : ℂ → ℂ → ℝ) {vs : List ℂ} (hvs : vs ≠ []) :
    let hN : 0 < vs.length := List.length_pos_of_ne_nil hvs
    (∑ i : Fin vs.length, F (vs[i.1]'i.2) (vs[(finNext hN i).1]'(finNext hN i).2)) =
      listPathSum F (vs.head hvs) vs := by
  have hgen : ∀ (l : List ℂ) (target : ℂ),
      (∑ i : Fin l.length,
        F (l[i.1]'i.2) (if h : i.1 + 1 < l.length then l[i.1 + 1]'h else target)) =
      listPathSum F target l := by
    intro l target
    induction l with
    | nil => simp [listPathSum]
    | cons x xs ih =>
      cases xs with
      | nil => simp [listPathSum]
      | cons y ys =>
        change (∑ i : Fin ((y :: ys).length + 1),
          F ((x :: y :: ys)[i.1]'i.2)
            (if h : i.1 + 1 < (x :: y :: ys).length then (x :: y :: ys)[i.1 + 1]'h else target)) =
          listPathSum F target (x :: y :: ys)
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
                   listPathSum]
        have hlt : 0 + 1 < (x :: y :: ys).length := by simp
        simp only [hlt, ↓reduceDIte]
        congr 1
        rw [← ih]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hlen : (x :: y :: ys).length = (y :: ys).length + 1 := rfl
        by_cases hj : j.1 + 1 < (y :: ys).length
        · have hj' : j.1 + 1 + 1 < (x :: y :: ys).length := by omega
          simp only [hj, hj', ↓reduceDIte, List.getElem_cons_succ]
        · have hj' : ¬(j.1 + 1 + 1 < (x :: y :: ys).length) := by omega
          simp only [hj, hj', ↓reduceDIte]
  intro hN
  rw [← hgen vs (vs.head hvs)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  by_cases hi : i.1 + 1 < vs.length
  · have hmod : (finNext hN i).1 = i.1 + 1 := Nat.mod_eq_of_lt hi
    simp only [hi, ↓reduceDIte]
    exact getElem_eq_of_eq vs _ _ hmod
  · have heq : i.1 + 1 = vs.length := by omega
    have hmod : (finNext hN i).1 = 0 := by simp [finNext, heq]
    simp only [hi, ↓reduceDIte]
    rw [List.head_eq_getElem hvs]
    exact getElem_eq_of_eq vs _ _ hmod

lemma all_fin_iff_listPathAll (P : ℂ → ℂ → Prop) {vs : List ℂ} (hvs : vs ≠ []) :
    let hN : 0 < vs.length := List.length_pos_of_ne_nil hvs
    (∀ i : Fin vs.length, P (vs[i.1]'i.2) (vs[(finNext hN i).1]'(finNext hN i).2)) ↔
      listPathAll P (vs.head hvs) vs := by
  have hgen : ∀ (l : List ℂ) (target : ℂ),
      (∀ i : Fin l.length,
        P (l[i.1]'i.2) (if h : i.1 + 1 < l.length then l[i.1 + 1]'h else target)) ↔
      listPathAll P target l := by
    intro l target
    induction l with
    | nil => simp [listPathAll]
    | cons x xs ih =>
      cases xs with
      | nil => simp [listPathAll]
      | cons y ys =>
        simp only [listPathAll, ← ih]
        have hlen : (x :: y :: ys).length = (y :: ys).length + 1 := rfl
        constructor
        · intro hall
          refine ⟨?_, fun j => ?_⟩
          · have h0 := hall ⟨0, by simp⟩
            simp at h0; exact h0
          · have hj := hall j.succ
            by_cases hlt : j.1 + 1 < (y :: ys).length
            · have hlt' : j.1 + 1 + 1 < (x :: y :: ys).length := by omega
              simpa [hlt, hlt'] using hj
            · have hlt' : ¬(j.1 + 1 + 1 < (x :: y :: ys).length) := by omega
              simpa [hlt, hlt'] using hj
        · rintro ⟨h0, hrest⟩ i
          refine Fin.cases ?_ ?_ i
          · simpa using h0
          · intro j
            have hj := hrest j
            by_cases hlt : j.1 + 1 < (y :: ys).length
            · have hlt' : j.1 + 1 + 1 < (x :: y :: ys).length := by omega
              simpa [hlt, hlt'] using hj
            · have hlt' : ¬(j.1 + 1 + 1 < (x :: y :: ys).length) := by omega
              simpa [hlt, hlt'] using hj
  intro hN
  rw [← hgen vs (vs.head hvs)]
  refine forall_congr' fun i => ?_
  by_cases hi : i.1 + 1 < vs.length
  · have hmod : (finNext hN i).1 = i.1 + 1 := Nat.mod_eq_of_lt hi
    have hget : vs[(finNext hN i).1]'(finNext hN i).2 = vs[i.1 + 1]'hi :=
      getElem_eq_of_eq vs _ _ hmod
    simp only [hi, ↓reduceDIte, hget]
  · have heq : i.1 + 1 = vs.length := by omega
    have hmod : (finNext hN i).1 = 0 := by simp [finNext, heq]
    have hget : vs[(finNext hN i).1]'(finNext hN i).2 = vs.head hvs := by
      rw [List.head_eq_getElem hvs]
      exact getElem_eq_of_eq vs _ _ hmod
    simp only [hi, ↓reduceDIte, hget]

lemma expandItems_length (posePt1 posePt2 : BodyId → Nat → ℂ) (items : List Nat) :
    (expandItems posePt1 items).length = (expandItems posePt2 items).length := by
  induction items with
  | nil => rfl
  | cons it rest ih =>
    simp only [expandItems, List.flatMap_cons, List.length_append, expandItem, List.length_map,
               List.length_range] at ih ⊢
    omega

lemma expandItems_getElem_continuousOn {items : List Nat}
    (posePt : ℝ → BodyId → Nat → ℂ)
    (hcont : ∀ b idx, ContinuousOn (fun s => posePt s b idx) (Icc 0 1))
    (i : Fin (expandItems (posePt 0) items).length) :
    ContinuousOn (fun s =>
      (expandItems (posePt s) items)[i.1]'(by rw [expandItems_length (posePt s) (posePt 0)]; exact i.2))
      (Icc 0 1) := by
  have hex : ∀ (l : List Nat) (k : Nat) (hk : k < (expandItems (posePt 0) l).length),
      ∃ b idx, ∀ s, (expandItems (posePt s) l)[k]'(by rw [expandItems_length (posePt s) (posePt 0)]; exact hk) =
        posePt s b idx := by
    intro l
    induction l with
    | nil => intro k hk; simp [expandItems] at hk
    | cons it rest ih =>
      intro k hk
      simp only [expandItems, List.flatMap_cons] at hk ⊢
      have hlen_it : ∀ s, (expandItem (posePt s) it).length = (unpackItem it).2.2 + 1 := by
        intro s; unfold expandItem; rcases unpackItem it with ⟨b, a, m⟩; simp
      by_cases hlt : k < (unpackItem it).2.2 + 1
      · rcases hup : unpackItem it with ⟨b, a, m⟩
        have hlt_m : k < m + 1 := by rw [hup] at hlt; exact hlt
        refine ⟨b, (a + k) % bodyLen b, fun s => ?_⟩
        have hlt_s : k < (expandItem (posePt s) it).length := by rw [hlen_it s, hup]; exact hlt_m
        rw [List.getElem_append_left hlt_s]
        have hget : (expandItem (posePt s) it)[k]'hlt_s = posePt s b ((a + k) % bodyLen b) := by
          have h1 : expandItem (posePt s) it = (List.range (m + 1)).map fun j => posePt s b ((a + j) % bodyLen b) := by
            simp [expandItem, hup]
          simp [h1]
        exact hget
      · have hk' : k - ((unpackItem it).2.2 + 1) < (expandItems (posePt 0) rest).length := by
          have hlen_app : (expandItem (posePt 0) it ++ List.flatMap (expandItem (posePt 0)) rest).length =
              (expandItem (posePt 0) it).length + (expandItems (posePt 0) rest).length := List.length_append
          rw [hlen_app, hlen_it 0] at hk; omega
        obtain ⟨b, idx, hb⟩ := ih (k - ((unpackItem it).2.2 + 1)) hk'
        refine ⟨b, idx, fun s => ?_⟩
        have hge_s : (expandItem (posePt s) it).length ≤ k := by rw [hlen_it s]; omega
        rw [List.getElem_append_right hge_s]
        have hsub : k - (expandItem (posePt s) it).length = k - ((unpackItem it).2.2 + 1) := by rw [hlen_it s]
        have hlt_r : k - ((unpackItem it).2.2 + 1) < (expandItems (posePt s) rest).length := by
          rw [expandItems_length (posePt s) (posePt 0)]; exact hk'
        have hlt_r' : k - (expandItem (posePt s) it).length < (List.flatMap (expandItem (posePt s)) rest).length := by
          rw [hsub]; exact hlt_r
        have hget : (List.flatMap (expandItem (posePt s)) rest)[k - (expandItem (posePt s) it).length]'hlt_r' =
            (expandItems (posePt s) rest)[k - ((unpackItem it).2.2 + 1)]'hlt_r :=
          getElem_eq_of_eq (expandItems (posePt s) rest) hlt_r' hlt_r hsub
        rw [hget]
        exact hb s
  obtain ⟨b, idx, hEq⟩ := hex items i.1 i.2
  have hfun : (fun s => (expandItems (posePt s) items)[i.1]'(by rw [expandItems_length (posePt s) (posePt 0)]; exact i.2)) =
      fun s => posePt s b idx := funext hEq
  rw [hfun]
  exact hcont b idx

/-- Main bridge from `cyclicItemAll`/`cyclicItemSum` along a homotopy `posePt : ℝ → BodyId → Nat → ℂ`
to `starPolygon_volume_ge` at `s = 1`. -/
theorem expandItems_volume_ge {K : Set Plane} (hK : Convex ℝ K) (h0 : (0 : ℂ) ∈ K)
    {first : Nat} {rest : List Nat}
    (posePt : ℝ → BodyId → Nat → ℂ)
    (hcont : ∀ b idx, ContinuousOn (fun s => posePt s b idx) (Icc 0 1))
    (hmem : ∀ it ∈ first :: rest,
      let (b, a, m) := unpackItem it
      ∀ j ≤ m, posePt 1 b ((a + j) % bodyLen b) ∈ K)
    (hpos_all : ∀ s ∈ Icc (0 : ℝ) 1,
      cyclicItemAll (fun u v => 0 < cross2 u v) (posePt s) first (first :: rest))
    (hwind0 : cyclicItemSum stepAngle (posePt 0) first (first :: rest) = 2 * Real.pi) :
    ENNReal.ofReal ((1 / 2) * cyclicItemSum cross2 (posePt 1) first (first :: rest)) ≤ volume K := by
  let items := first :: rest
  have hne0 : expandItems (posePt 0) items ≠ [] := expandItems_ne_nil (posePt 0) first rest
  let N := (expandItems (posePt 0) items).length
  have hN : 0 < N := List.length_pos_of_ne_nil hne0
  let γ : Fin N → ℝ → ℂ := fun i s =>
    (expandItems (posePt s) items)[i.1]'(by rw [expandItems_length (posePt s) (posePt 0)]; exact i.2)
  have hhead : ∀ s, (expandItems (posePt s) items).head (expandItems_ne_nil (posePt s) first rest) =
      (let (b, a, _) := unpackItem first; posePt s b (a % bodyLen b)) := by
    intro s
    simp only [items, expandItems, List.flatMap_cons]
    rw [List.head_append_of_ne_nil (expandItem_ne_nil (posePt s) first), expandItem_head]
  have hpos_γ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i : Fin N, 0 < cross2 (γ i s) (γ (finNext hN i) s) := by
    intro s hs
    have hnes := expandItems_ne_nil (posePt s) first rest
    have hall := (listPathAll_expandItems (fun u v => 0 < cross2 u v) (posePt s) first items).mpr (hpos_all s hs)
    rw [← hhead s] at hall
    have hfin := (all_fin_iff_listPathAll (fun u v => 0 < cross2 u v) hnes).mpr hall
    intro i
    have hlen_eq : (expandItems (posePt s) (first :: rest)).length = N :=
      expandItems_length (posePt s) (posePt 0) (first :: rest)
    have hi_lt : i.1 < (expandItems (posePt s) (first :: rest)).length := by omega
    have hi' := hfin ⟨i.1, hi_lt⟩
    have hnxt_eq : (finNext (List.length_pos_of_ne_nil hnes) ⟨i.1, hi_lt⟩).1 = (finNext hN i).1 := by
      simp only [finNext, hlen_eq]
    have hget2 : (expandItems (posePt s) (first :: rest))[(finNext (List.length_pos_of_ne_nil hnes) ⟨i.1, hi_lt⟩).1]'(finNext _ _).2 =
        γ (finNext hN i) s :=
      getElem_eq_of_eq (expandItems (posePt s) (first :: rest)) _ _ hnxt_eq
    rw [hget2] at hi'
    exact hi'
  have hcont_γ : ∀ i : Fin N, ContinuousOn (γ i) (Icc 0 1) :=
    fun i => expandItems_getElem_continuousOn posePt hcont i
  have hwind_inv := sum_stepAngle_continuous_inv hN γ hcont_γ hpos_γ
  have hwind0_fin : ∑ i : Fin N, stepAngle (γ i 0) (γ (finNext hN i) 0) = 2 * Real.pi := by
    have hsum := sum_fin_eq_listPathSum stepAngle hne0
    rw [hhead 0, listPathSum_expandItems] at hsum
    simpa [γ, N, items] using hsum.trans hwind0
  have hwind1_fin : ∑ i : Fin N, stepAngle (γ i 1) (γ (finNext hN i) 1) = 2 * Real.pi :=
    hwind_inv.trans hwind0_fin
  have harea1 : ∑ i : Fin N, cross2 (γ i 1) (γ (finNext hN i) 1) =
      cyclicItemSum cross2 (posePt 1) first items := by
    have hne1 := expandItems_ne_nil (posePt 1) first rest
    have hsum := sum_fin_eq_listPathSum cross2 hne1
    rw [hhead 1, listPathSum_expandItems] at hsum
    rw [← hsum]
    have hlen_eq : (expandItems (posePt 1) (first :: rest)).length = N :=
      expandItems_length (posePt 1) (posePt 0) (first :: rest)
    refine Finset.sum_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun i _ => ?_
    have hnxt_eq : (finNext hN i).1 = (finNext (List.length_pos_of_ne_nil hne1) ⟨i.1, by omega⟩).1 := by
      simp only [finNext, hlen_eq]
    congr 1
    exact getElem_eq_of_eq (expandItems (posePt 1) (first :: rest)) _ _ hnxt_eq
  have hv_mem : ∀ i : Fin N, γ i 1 ∈ K := by
    intro i
    have hmem_list : γ i 1 ∈ expandItems (posePt 1) items := List.getElem_mem _
    simp only [expandItems, List.mem_flatMap] at hmem_list
    rcases hmem_list with ⟨it, hit_mem, hpt_mem⟩
    have hspec := hmem it hit_mem
    unfold expandItem at hpt_mem
    rcases hup : unpackItem it with ⟨b, a, m⟩
    rw [hup] at hpt_mem hspec
    simp only [List.mem_map, List.mem_range] at hpt_mem
    rcases hpt_mem with ⟨j, hj, hpt_eq⟩
    rw [← hpt_eq]
    exact hspec j (by omega)
  rw [← harea1]
  exact starPolygon_volume_ge hK h0 hN (fun i => γ i 1) hv_mem (hpos_γ 1 ⟨zero_le_one, le_refl 1⟩) hwind1_fin

-- ============================================================================
-- Section 2: Stage A — Far Cutoff for `‖t‖ ≥ 1/4` (Single Fixed 380-gon, Zero `arccos`)
-- ============================================================================

private lemma treeD_67_qy : (t8Get treeD 67).qy = ⟨false, 384120⟩ := rfl
private lemma treeD_445_qy : (t8Get treeD 445).qy = ⟨true, 384120⟩ := rfl
private lemma prefDiff_stageA : prefDiff .d 67 378 = 1275050627212 := rfl

/-- Any convex set containing `disk` and `(73/100, 0)` has Lebesgue measure ≥ `167101 / 200000`. -/
lemma stageA_point_bound {K : Set Plane} (hK : Convex ℝ K) (hD : disk ⊆ K)
    (hp : ((73 : ℝ) / 100 : ℂ) ∈ K) :
    ENNReal.ofReal ((167101 : ℝ) / 200000) ≤ volume K := by
  let v : Fin 380 → ℂ := fun i =>
    if i.1 = 0 then ((73 : ℝ) / 100 : ℂ) else bodyPt .d (66 + i.1)
  have hN : 0 < (380 : ℕ) := by norm_num
  have hS : (S_INT : ℝ) = 1048576 := by unfold S_INT; norm_num
  have hv_mem : ∀ i : Fin 380, v i ∈ K := by
    intro i
    by_cases h0 : i.1 = 0
    · simp only [v, h0, ↓reduceIte]; exact hp
    · simp only [v, h0, ↓reduceIte]
      exact hD (bodyPt_mem_disk (by have : lenD = 512 := rfl; omega))
  have hy67 : (bodyPt .d 67).im = 384120 / (1048576 : ℝ) := by
    simp [bodyPt, bodyGet, ptComplex, treeD_67_qy, SInt.toReal, hS]
  have hy445 : (bodyPt .d 445).im = -384120 / (1048576 : ℝ) := by
    simp [bodyPt, bodyGet, ptComplex, treeD_445_qy, SInt.toReal, hS]
  have hcr0 : cross2 (v ⟨0, hN⟩) (v ⟨1, by norm_num⟩) = (73 / 100 : ℝ) * (384120 / 1048576) := by
    have hre73 : (((73 : ℝ) / 100 : ℂ)).re = 73 / 100 := by norm_num
    have him73 : (((73 : ℝ) / 100 : ℂ)).im = 0 := by norm_num
    simp only [v, ↓reduceIte, Nat.one_ne_zero, cross2, hre73, him73, zero_mul, sub_zero]
    rw [hy67]
  have hcr379 : cross2 (v ⟨379, by norm_num⟩) (v ⟨0, hN⟩) = (73 / 100 : ℝ) * (384120 / 1048576) := by
    have hre73 : (((73 : ℝ) / 100 : ℂ)).re = 73 / 100 := by norm_num
    have him73 : (((73 : ℝ) / 100 : ℂ)).im = 0 := by norm_num
    simp only [v, ↓reduceIte, show (379 : Nat) ≠ 0 by norm_num, cross2, hre73, him73, mul_zero, zero_sub]
    have : (66 + 379 : Nat) = 445 := by norm_num
    rw [this, hy445]; ring
  have hpos : ∀ i : Fin 380, 0 < cross2 (v i) (v (finNext hN i)) := by
    intro i
    by_cases h0 : i.1 = 0
    · have hi : i = ⟨0, hN⟩ := Fin.ext h0
      have hnxt : finNext hN i = ⟨1, by norm_num⟩ := Fin.ext (by simp [finNext, h0])
      rw [hnxt, hi, hcr0]; norm_num
    · by_cases hlast : i.1 = 379
      · have hi : i = ⟨379, by norm_num⟩ := Fin.ext hlast
        have hnxt : finNext hN i = ⟨0, hN⟩ := Fin.ext (by simp [finNext, hlast])
        rw [hnxt, hi, hcr379]; norm_num
      · have hnxt_val : (finNext hN i).1 = i.1 + 1 := by
          simp [finNext, Nat.mod_eq_of_lt (show i.1 + 1 < 380 by omega)]
        have hnxt_ne : i.1 + 1 ≠ 0 := by omega
        simp only [v, h0, hnxt_val, hnxt_ne, ↓reduceIte]
        have hmod : 66 + (i.1 + 1) = (66 + i.1 + 1) % bodyLen .d := by
          have : bodyLen .d = 512 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]; omega
        rw [hmod]
        exact bodyPt_step_cross2_pos .d (by have : bodyLen .d = 512 := rfl; omega)
  have hhp_v : ∀ i : Fin 380, hpProp (v i) ↔ i.1 ≤ 189 := by
    intro i
    by_cases h0 : i.1 = 0
    · simp only [v, h0, ↓reduceIte, Nat.zero_le, iff_true]
      right; constructor <;> norm_num
    · simp only [v, h0, ↓reduceIte]
      rw [disk_hpProp_iff (by have : lenD = 512 := rfl; omega)]
      omega
  have hwind : ∑ i : Fin 380, stepAngle (v i) (v (finNext hN i)) = 2 * Real.pi := by
    open Classical in
    rw [sum_stepAngle_cyclic_eq_two_pi_mul_crossings hN v hpos]
    have hsum1 : (∑ i : Fin 380,
        if ¬hpProp (v i) ∧ hpProp (v (finNext hN i)) then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single (⟨379, by norm_num⟩ : Fin 380)]
      · have h1 : ¬hpProp (v ⟨379, by norm_num⟩) := by rw [hhp_v]; norm_num
        have h2 : hpProp (v (finNext hN ⟨379, by norm_num⟩)) := by
          rw [hhp_v]; simp [finNext]
        simp only [h1, not_false_eq_true, h2, and_self, ↓reduceIte]
      · intro i _ hne
        have hval : i.1 ≠ 379 := fun heq => hne (Fin.ext heq)
        have hnot : ¬(¬hpProp (v i) ∧ hpProp (v (finNext hN i))) := by
          rw [hhp_v, hhp_v]
          have hnxt : (finNext hN i).1 = i.1 + 1 := by
            simp [finNext, Nat.mod_eq_of_lt (show i.1 + 1 < 380 by omega)]
          rw [hnxt]; omega
        simp only [hnot, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum1, mul_one]
  have hsum_cr : (167101 : ℝ) / 100000 ≤ ∑ i : Fin 380, cross2 (v i) (v (finNext hN i)) := by
    have hsplit : ∑ i : Fin 380, cross2 (v i) (v (finNext hN i)) =
        cross2 (v ⟨0, hN⟩) (v ⟨1, by norm_num⟩) +
        (∑ j : Fin 378, cross2 (bodyPt .d ((67 + j.1) % bodyLen .d)) (bodyPt .d ((67 + j.1 + 1) % bodyLen .d))) +
        cross2 (v ⟨379, by norm_num⟩) (v ⟨0, hN⟩) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have h0_eq : finNext hN ⟨0, hN⟩ = ⟨1, by norm_num⟩ := Fin.ext (by simp [finNext])
      have h379_eq : finNext hN ⟨379, by norm_num⟩ = ⟨0, hN⟩ := Fin.ext (by simp [finNext])
      change cross2 (v ⟨0, hN⟩) (v (finNext hN ⟨0, hN⟩)) +
          ((∑ j : Fin 378, cross2 (v ⟨j.1 + 1, by omega⟩) (v (finNext hN ⟨j.1 + 1, by omega⟩))) +
            cross2 (v ⟨379, by norm_num⟩) (v (finNext hN ⟨379, by norm_num⟩))) = _
      rw [h0_eq, h379_eq]
      have hmid : (∑ j : Fin 378, cross2 (v ⟨j.1 + 1, by omega⟩) (v (finNext hN ⟨j.1 + 1, by omega⟩))) =
          ∑ j : Fin 378, cross2 (bodyPt .d ((67 + j.1) % bodyLen .d)) (bodyPt .d ((67 + j.1 + 1) % bodyLen .d)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : j.1 + 1 ≠ 0 := by omega
        have h2 : (finNext hN ⟨j.1 + 1, by omega⟩).1 = j.1 + 2 := by
          simp [finNext, Nat.mod_eq_of_lt (show j.1 + 2 < 380 by omega)]
        have h3 : j.1 + 2 ≠ 0 := by omega
        simp only [v, h1, h2, h3, ↓reduceIte]
        have hm1 : 66 + (j.1 + 1) = (67 + j.1) % bodyLen .d := by
          have : bodyLen .d = 512 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]; omega
        have hm2 : 66 + (j.1 + 2) = (67 + j.1 + 1) % bodyLen .d := by
          have : bodyLen .d = 512 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]; omega
        rw [hm1, hm2]
      rw [hmid]; ring
    have hpref := (prefDiff_eq_sum_cross2 .d (a := 67) (m := 378) (by decide) (by decide)).symm
    rw [hsplit, hcr0, hcr379, hpref, prefDiff_stageA, hS]
    norm_num
  have hvol := starPolygon_volume_ge hK (hD zero_mem_disk) hN v hv_mem hpos hwind
  refine le_trans ?_ hvol
  apply ENNReal.ofReal_le_ofReal
  linarith

/-- If `K` is convex, `disk ⊆ K`, and `z ∈ K` with `‖z‖ ≥ 73/100`, then `volume K ≥ 167101 / 200000`. -/
lemma stageA_norm_bound {K : Set Plane} (hK : Convex ℝ K) (hD : disk ⊆ K)
    {z : ℂ} (hz : z ∈ K) (hnorm : (73 : ℝ) / 100 ≤ ‖z‖) :
    ENNReal.ofReal ((167101 : ℝ) / 200000) ≤ volume K := by
  let K' : Set Plane := (fun w => unitVec (-z.arg) * w + 0) '' K
  have hK'_conv : Convex ℝ K' := convex_image_rot_trans hK (-z.arg) 0
  have hK'_vol : volume K' = volume K := volume_image_rot_trans (-z.arg) 0 K
  have hK'_D : disk ⊆ K' := by
    intro w hw
    have hw' : w ∈ (fun x => unitVec (-z.arg) * x) '' disk := by rwa [disk_rot_inv]
    rcases hw' with ⟨x, hx, rfl⟩
    exact ⟨x, hD hx, by simp⟩
  have hnorm_mem : (‖z‖ : ℂ) ∈ K' := by
    refine ⟨z, hz, ?_⟩
    dsimp only
    have hz_polar : z = (‖z‖ : ℂ) * unitVec z.arg := by
      unfold unitVec; exact (Complex.norm_mul_exp_arg_mul_I z).symm
    rw [add_zero]
    conv_lhs => arg 2; rw [hz_polar]
    rw [mul_left_comm, ← unitVec_add, neg_add_cancel, unitVec_zero, mul_one]
  have h73_mem : ((73 : ℝ) / 100 : ℂ) ∈ K' := by
    have hz_pos : 0 < ‖z‖ := by linarith
    set lam : ℝ := (73 / 100) / ‖z‖
    have hlam0 : 0 ≤ lam := by unfold lam; positivity
    have hlam1 : lam ≤ 1 := by unfold lam; rw [div_le_one hz_pos]; exact hnorm
    have hcomb := hK'_conv hnorm_mem (hK'_D zero_mem_disk) hlam0 (sub_nonneg.mpr hlam1) (add_sub_cancel lam 1)
    have heq : lam • (‖z‖ : ℂ) + (1 - lam) • (0 : ℂ) = ((73 : ℝ) / 100 : ℂ) := by
      simp only [smul_zero, add_zero, Complex.real_smul, lam]
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (ne_of_gt hz_pos)]
      push_cast; rfl
    rwa [heq] at hcomb
  rw [← hK'_vol]
  exact stageA_point_bound hK'_conv hK'_D h73_mem

/-- Stage A cutoff for `B_3, B_5, B_7`: if `‖t‖ ≥ 1/4`, then `volume K ≥ 167101 / 200000`. -/
lemma far_ge_quarter_bound {m : ℕ} (hm : m = 1 ∨ m = 2 ∨ m = 3)
    {K : Set Plane} (hK : Convex ℝ K) (hD : disk ⊆ K)
    {φ : ℝ} {t : ℂ} (hB : (fun z => t + unitVec φ * z) '' reuleaux (2 * m + 1) ⊆ K)
    (ht : (1 : ℝ) / 4 ≤ ‖t‖) :
    ENNReal.ofReal ((167101 : ℝ) / 200000) ≤ volume K := by
  set n := 2 * m + 1
  have hn3 : 3 ≤ n := by rcases hm with rfl | rfl | rfl <;> norm_num [n]
  obtain ⟨K', t', hK'_conv, hK'_vol, hK'_D, hK'_B, ht'_norm, ht'_re, ht'_im, ht'_wedge⟩ :=
    reduce_two_body_wedge hn3 hK hD hB
  rw [← hK'_vol]
  have hz_mem : t' + corner n 0 ∈ K' :=
    hK'_B ⟨corner n 0, corner_mem_reuleaux (by rcases hm with rfl | rfl | rfl <;> norm_num) 0, rfl⟩
  have hcorner0 : corner n 0 = (rho n : ℂ) := by
    simp [corner, cornerAngle, unitVec_zero]
  have ht'_ge : (1 : ℝ) / 4 ≤ ‖t'‖ := by linarith
  have ht'_sq : (1 : ℝ) / 16 ≤ t'.re ^ 2 + t'.im ^ 2 := by
    have h1 : (1 / 4 : ℝ) ^ 2 ≤ ‖t'‖ ^ 2 := by nlinarith
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    linarith
  have hnorm_ge : (73 : ℝ) / 100 ≤ ‖t' + corner n 0‖ := by
    have hsq : ((73 : ℝ) / 100) ^ 2 ≤ ‖t' + corner n 0‖ ^ 2 := by
      rw [hcorner0, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
      rcases hm with rfl | rfl | rfl
      · have htan : Real.tan (Real.pi / ((3 : ℕ) : ℝ)) = Real.sqrt 3 := by push_cast; exact Real.tan_pi_div_three
        rw [htan] at ht'_wedge
        have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have him2 : t'.im ^ 2 ≤ 3 * t'.re ^ 2 := by nlinarith
        have hre_ge : (1 : ℝ) / 8 ≤ t'.re := by nlinarith
        have hr3 : (577 : ℝ) / 1000 < rho 3 := by
          have h := corner3_approx ⟨0, by norm_num⟩
          have h1 : |((corner 3 0) - ⟨((approxCorner3 ⟨0, by norm_num⟩).1 : ℝ) / 10000000,
              ((approxCorner3 ⟨0, by norm_num⟩).2 : ℝ) / 10000000⟩).re| ≤ 2 / 10000000 :=
            le_trans (Complex.abs_re_le_norm _) h
          simp only [approxCorner3, corner, cornerAngle, Int.cast_zero, mul_zero, zero_div,
                     unitVec_zero, mul_one, Complex.sub_re, Complex.ofReal_re] at h1
          push_cast at h1; linarith [(abs_le.mp h1).1]
        nlinarith
      · have htan : Real.tan (Real.pi / ((5 : ℕ) : ℝ)) < 93 / 128 := by push_cast; exact tan_pi_div_five_lt
        have him_le : t'.im ≤ (93 / 128 : ℝ) * t'.re := by nlinarith
        have hre_ge : (3 : ℝ) / 16 ≤ t'.re := by nlinarith
        have hr5 : (525 : ℝ) / 1000 < rho 5 := by
          have h := corner5_approx ⟨0, by norm_num⟩
          have h1 : |((corner 5 0) - ⟨((approxCorner5 ⟨0, by norm_num⟩).1 : ℝ) / 10000000,
              ((approxCorner5 ⟨0, by norm_num⟩).2 : ℝ) / 10000000⟩).re| ≤ 2 / 10000000 :=
            le_trans (Complex.abs_re_le_norm _) h
          simp only [approxCorner5, corner, cornerAngle, Int.cast_zero, mul_zero, zero_div,
                     unitVec_zero, mul_one, Complex.sub_re, Complex.ofReal_re] at h1
          push_cast at h1; linarith [(abs_le.mp h1).1]
        nlinarith
      · have htan : Real.tan (Real.pi / ((7 : ℕ) : ℝ)) < 482 / 1000 := by push_cast; exact tan_pi_div_seven_lt
        have him_le : t'.im ≤ (482 / 1000 : ℝ) * t'.re := by nlinarith
        have hre_ge : (9 : ℝ) / 40 ≤ t'.re := by nlinarith
        have hr7 : (512 : ℝ) / 1000 < rho 7 := by
          have h := corner7_approx ⟨0, by norm_num⟩
          have h1 : |((corner 7 0) - ⟨((approxCorner7 ⟨0, by norm_num⟩).1 : ℝ) / 10000000,
              ((approxCorner7 ⟨0, by norm_num⟩).2 : ℝ) / 10000000⟩).re| ≤ 2 / 10000000 :=
            le_trans (Complex.abs_re_le_norm _) h
          simp only [approxCorner7, corner, cornerAngle, Int.cast_zero, mul_zero, zero_div,
                     unitVec_zero, mul_one, Complex.sub_re, Complex.ofReal_re] at h1
          push_cast at h1; linarith [(abs_le.mp h1).1]
        nlinarith
    nlinarith [norm_nonneg (t' + corner n 0)]
  exact stageA_norm_bound hK'_conv hK'_D hz_mem hnorm_ge

-- ============================================================================
-- Section 3: Stage B — 2D Linear Radial Cutoff (`checkFar2DTree_sound`)
-- ============================================================================

/-- World vertex position for the 2-body configuration `D ∪ (t + B_n)`. -/
noncomputable def farPosePt (t : ℂ) (b : BodyId) (idx : Nat) : ℂ :=
  match b with
  | .d => bodyPt .d idx
  | _  => t + bodyPt b idx

lemma bodyPt_norm_le_one (b : BodyId) {i : Nat} (hi : i < bodyLen b) :
    ‖bodyPt b i‖ ≤ 1 := by
  have h0_in : ∀ n : ℕ, 3 ≤ n → (0 : ℂ) ∈ reuleaux n := by
    intro n hn
    simp only [reuleaux, mem_iInter, Metric.mem_closedBall, dist_zero_left]
    intro k
    have hrho_lt1 : rho n < 1 := by
      unfold rho
      have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlt : Real.pi / (2 * (n : ℝ)) ≤ Real.pi / 6 := by
        have : (6 : ℝ) ≤ 2 * (n : ℝ) := by linarith
        exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) this
      have hcos : Real.cos (Real.pi / 6) ≤ Real.cos (Real.pi / (2 * (n : ℝ))) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hlt
      rw [Real.cos_pi_div_six] at hcos
      have hsq3 : 1 < Real.sqrt 3 := by
        have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
        nlinarith [Real.sqrt_nonneg 3]
      rw [div_lt_one (by linarith)]
      linarith
    simp only [corner, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (rho_pos hn)),
               norm_unitVec, mul_one]
    exact le_of_lt hrho_lt1
  cases b
  · have h := bodyPt_mem_disk hi
    simp only [disk, Metric.mem_closedBall, dist_zero_right] at h; linarith
  · have h := hasUnitDiameter_reuleaux (m := 1) (by norm_num) _ (bodyPt_mem_reuleaux3 hi) 0 (h0_in 3 (by norm_num))
    simpa [dist_zero_right] using h
  · have h := hasUnitDiameter_reuleaux (m := 2) (by norm_num) _ (bodyPt_mem_reuleaux5 hi) 0 (h0_in 5 (by norm_num))
    simpa [dist_zero_right] using h
  · have h := hasUnitDiameter_reuleaux (m := 3) (by norm_num) _ (bodyPt_mem_reuleaux7 hi) 0 (h0_in 7 (by norm_num))
    simpa [dist_zero_right] using h

lemma bodyPt_coords_le_S (b : BodyId) {i : Nat} (hi : i < bodyLen b) :
    (bodyGet b i).qx.mag ≤ S_INT ∧ (bodyGet b i).qy.mag ≤ S_INT := by
  have hnorm := bodyPt_norm_le_one b hi
  have hS : (0 : ℝ) < (S_INT : ℝ) := by unfold S_INT; norm_num
  have hre : ((bodyGet b i).qx.mag : ℝ) / (S_INT : ℝ) ≤ 1 := by
    have h1 : |(bodyPt b i).re| ≤ ‖bodyPt b i‖ := Complex.abs_re_le_norm (bodyPt b i)
    have h2 : |(bodyPt b i).re| = ((bodyGet b i).qx.mag : ℝ) / (S_INT : ℝ) := by
      simp [bodyPt, ptComplex, abs_div, SInt.abs_toReal, abs_of_pos hS]
    linarith
  have him : ((bodyGet b i).qy.mag : ℝ) / (S_INT : ℝ) ≤ 1 := by
    have h1 : |(bodyPt b i).im| ≤ ‖bodyPt b i‖ := Complex.abs_im_le_norm (bodyPt b i)
    have h2 : |(bodyPt b i).im| = ((bodyGet b i).qy.mag : ℝ) / (S_INT : ℝ) := by
      simp [bodyPt, ptComplex, abs_div, SInt.abs_toReal, abs_of_pos hS]
    linarith
  rw [div_le_one hS] at hre him
  exact ⟨by exact_mod_cast hre, by exact_mod_cast him⟩

lemma cross2_le_norm_mul (a b : ℂ) : |cross2 a b| ≤ ‖a‖ * ‖b‖ := by
  have hsq : cross2 a b ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    unfold cross2
    nlinarith [sq_nonneg (a.re * b.re + a.im * b.im)]
  have hnn : 0 ≤ ‖a‖ * ‖b‖ := by positivity
  rw [abs_le]; constructor <;> nlinarith only [hsq, hnn]

lemma prefDiff_le_bound (b : BodyId) {a m : Nat} (ha : a < bodyLen b) (hm : m < bodyLen b) :
    prefDiff b a m ≤ 512 * S2_INT := by
  have hS : (0 : ℝ) < (S_INT : ℝ) := by unfold S_INT; norm_num
  have hsum := prefDiff_eq_sum_cross2 b ha hm
  have hle : ∑ j : Fin m, cross2 (bodyPt b ((a + j.1) % bodyLen b))
      (bodyPt b ((a + j.1 + 1) % bodyLen b)) ≤ (m : ℝ) := by
    calc ∑ j : Fin m, cross2 (bodyPt b ((a + j.1) % bodyLen b))
          (bodyPt b ((a + j.1 + 1) % bodyLen b))
        ≤ ∑ _j : Fin m, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro j _
          have h1 := bodyPt_norm_le_one b (Nat.mod_lt (a + j.1) (bodyLen_pos b))
          have h2 := bodyPt_norm_le_one b (Nat.mod_lt (a + j.1 + 1) (bodyLen_pos b))
          have h3 := (abs_le.mp (cross2_le_norm_mul (bodyPt b ((a + j.1) % bodyLen b))
            (bodyPt b ((a + j.1 + 1) % bodyLen b)))).2
          nlinarith [norm_nonneg (bodyPt b ((a + j.1) % bodyLen b)),
                     norm_nonneg (bodyPt b ((a + j.1 + 1) % bodyLen b))]
      _ = (m : ℝ) := by simp
  have hm512 : (m : ℝ) ≤ 512 := by
    have := bodyLen_le_512 b
    exact_mod_cast (show m ≤ 512 by omega)
  have hreal : (prefDiff b a m : ℝ) ≤ 512 * (S_INT : ℝ) ^ 2 := by
    rw [← div_le_iff₀ (sq_pos_of_pos hS), hsum]; linarith
  have hS2 : (S2_INT : ℝ) = (S_INT : ℝ) ^ 2 := by unfold S2_INT S_INT; norm_num
  rw [← hS2] at hreal
  exact_mod_cast hreal

lemma bAddS_toInt {acc : Nat} {s : SInt} (hno : s.mag ≤ acc) :
    ((bAddS acc s : Nat) : ℤ) = (acc : ℤ) + s.toInt := by
  cases s with | mk neg mag =>
  dsimp only at hno
  cases neg <;> simp only [bAddS, SInt.toInt, Bool.false_eq_true, ↓reduceIte, natAdd_eq, natSub_eq] <;> omega

lemma bSubS_toInt {acc : Nat} {s : SInt} (hno : s.mag ≤ acc) :
    ((bSubS acc s : Nat) : ℤ) = (acc : ℤ) - s.toInt := by
  cases s with | mk neg mag =>
  dsimp only at hno
  cases neg <;> simp only [bSubS, SInt.toInt, Bool.false_eq_true, ↓reduceIte, natAdd_eq, natSub_eq] <;> omega

lemma bAbs_toInt (a : Nat) :
    ((bAbs a : Nat) : ℤ) = |(a : ℤ) - (ACC_BIAS : ℤ)| := by
  unfold bAbs
  by_cases h : ACC_BIAS ≤ a
  · rw [natBle_true.mpr h]; simp only [↓reduceIte, natSub_eq]
    rw [abs_of_nonneg (by omega)]; omega
  · rw [natBle_false.mpr (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte, natSub_eq]
    rw [abs_of_neg (by omega)]; omega

private lemma sint_abs_toInt (s : SInt) : |s.toInt| = (s.mag : ℤ) := by
  rw [← SInt.natAbs_toInt]; exact (Int.natCast_natAbs _).symm

private lemma far_bridge_pos {a b : ℂ} {cv : SInt} {rad : Nat}
    (hcv : cv.toReal / (S_INT : ℝ) ^ 2 = cross2 a b)
    (hgt : sPosGt cv rad = true)
    {val : ℝ} (hdiff : |val - cross2 a b| ≤ (rad : ℝ) / (S_INT : ℝ) ^ 2) :
    0 < val := by
  have hS : (0 : ℝ) < (S_INT : ℝ) := by unfold S_INT; norm_num
  have h1 : (rad : ℝ) < cv.toReal := SInt.sPosGt_real hgt
  have h2 : (rad : ℝ) / (S_INT : ℝ) ^ 2 < cross2 a b := by
    rw [← hcv]; exact div_lt_div_of_pos_right h1 (sq_pos_of_pos hS)
  linarith [(abs_le.mp hdiff).1]

private lemma farPosePt_non_d (t : ℂ) {b : BodyId} (hb : b ≠ .d) (idx : Nat) :
    farPosePt t b idx = t + bodyPt b idx := by
  cases b
  · exact absurd rfl hb
  · rfl
  · rfl
  · rfl

private lemma int_abs_mul_le {a b A B : ℤ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg b) (le_trans (abs_nonneg a) ha)

private lemma int_abs_sub_le {a b A B : ℤ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - b| ≤ A + B :=
  le_trans (abs_sub a b) (add_le_add ha hb)

private lemma int_abs_add_le {a b A B : ℤ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a + b| ≤ A + B :=
  le_trans (abs_add_le a b) (add_le_add ha hb)

private lemma sint_mag_le_of_abs {s : SInt} {B : Nat} (h : |s.toInt| ≤ (B : ℤ)) : s.mag ≤ B := by
  rw [sint_abs_toInt] at h; exact_mod_cast h

private lemma far_re_im (cx cy : Nat) (b : BodyId) (i : Nat) :
    let c : ℂ := ⟨(cx : ℝ) / (S_INT : ℝ), (cy : ℝ) / (S_INT : ℝ)⟩
    let p := bodyGet b i
    let qx := match b with | .d => p.qx | _ => sAdd (sPos cx) p.qx
    let qy := match b with | .d => p.qy | _ => sAdd (sPos cy) p.qy
    farPosePt c b i = ⟨qx.toReal / (S_INT : ℝ), qy.toReal / (S_INT : ℝ)⟩ := by
  cases b <;> apply Complex.ext <;>
    simp [farPosePt, bodyPt, ptComplex, SInt.toReal, SInt.toInt_sAdd, SInt.toInt_sPos, add_div]

private lemma far_cr_step {a b : ℂ} {Xx Xy Yx Yy : SInt} {cr1 : Nat}
    (hX : a = ⟨Xx.toReal / (S_INT : ℝ), Xy.toReal / (S_INT : ℝ)⟩)
    (hY : b = ⟨Yx.toReal / (S_INT : ℝ), Yy.toReal / (S_INT : ℝ)⟩)
    (hpos : 0 < cross2 a b) :
    let cr2 := if !(hpInt Xx Xy) && hpInt Yx Yy then cr1 + 1 else cr1
    stepAngle a b = angle02pi b - angle02pi a + 2 * Real.pi * ((cr2 - cr1 : Nat) : ℝ) ∧ cr1 ≤ cr2 := by
  have hS : (0 : ℝ) < (S_INT : ℝ) := by unfold S_INT; norm_num
  have hhpX : hpInt Xx Xy = true ↔ hpProp a := by rw [hX]; exact hpInt_iff_hpProp hS
  have hhpY : hpInt Yx Yy = true ↔ hpProp b := by rw [hY]; exact hpInt_iff_hpProp hS
  open Classical in
  rw [stepAngle_eq_angle02pi_sub hpos]
  by_cases h1 : hpProp a <;> by_cases h2 : hpProp b
  · have hb1 : hpInt Xx Xy = true := hhpX.mpr h1
    have hb2 : hpInt Yx Yy = true := hhpY.mpr h2
    simp [hb1, hb2, h1, h2]
  · have hb1 : hpInt Xx Xy = true := hhpX.mpr h1
    have hb2 : hpInt Yx Yy = false := by cases hv : hpInt Yx Yy <;> [rfl; exact absurd (hhpY.mp hv) h2]
    simp [hb1, hb2, h1, h2]
  · have hb1 : hpInt Xx Xy = false := by cases hv : hpInt Xx Xy <;> [rfl; exact absurd (hhpX.mp hv) h1]
    have hb2 : hpInt Yx Yy = true := hhpY.mpr h2
    simp [hb1, hb2, h1, h2]
  · have hb1 : hpInt Xx Xy = false := by cases hv : hpInt Xx Xy <;> [rfl; exact absurd (hhpX.mp hv) h1]
    have hb2 : hpInt Yx Yy = false := by cases hv : hpInt Yx Yy <;> [rfl; exact absurd (hhpY.mp hv) h2]
    simp [hb1, hb2, h1, h2]

-- Factored helper for Stage 1 (non-disk run)
private lemma far_stage1_nondisk {b1 : BodyId} (hb1 : b1 ≠ .d)
    {cx cy a1 m1 : Nat} (hcx : cx ≤ S_INT / 4) (hcy : cy ≤ S_INT / 4)
    (ha1 : a1 < bodyLen b1) (hm0 : 0 < m1) (hm1 : m1 < bodyLen b1)
    {acc : Far2DAcc}
    (hacc_a : (ACC_BIAS / 2 : ℤ) ≤ (acc.area : ℤ) ∧ (acc.area : ℤ) ≤ (3 * ACC_BIAS / 2 : ℤ))
    (hacc_gx : (ACC_BIAS / 2 : ℤ) ≤ (acc.gx : ℤ) ∧ (acc.gx : ℤ) ≤ (3 * ACC_BIAS / 2 : ℤ))
    (hacc_gy : (ACC_BIAS / 2 : ℤ) ≤ (acc.gy : ℤ) ∧ (acc.gy : ℤ) ≤ (3 * ACC_BIAS / 2 : ℤ))
    (hcr_gt : let ps := bodyGet b1 a1
              let pe := bodyGet b1 ((a1 + m1) % bodyLen b1)
              sPosGt (sCross (sAdd (sPos cx) ps.qx) (sAdd (sPos cy) ps.qy)
                (sAdd (sPos cx) pe.qx) (sAdd (sPos cy) pe.qy)) 0 = true) :
    let idx1 := (a1 + m1) % bodyLen b1
    let ps := bodyGet b1 a1
    let pe := bodyGet b1 idx1
    let xs := sAdd (sPos cx) ps.qx
    let ys := sAdd (sPos cy) ps.qy
    let xe := sAdd (sPos cx) pe.qx
    let ye := sAdd (sPos cy) pe.qy
    let wx := sSub pe.qx ps.qx
    let wy := sSub pe.qy ps.qy
    let cr1 := if !(hpInt xs ys) && hpInt xe ye then acc.crossings + 1 else acc.crossings
    let ar1 := bAddS (acc.area + prefDiff b1 a1 m1) (sCross (sPos cx) (sPos cy) wx wy)
    let gx1 := bAddS acc.gx wy
    let gy1 := bSubS acc.gy wx
    let c : ℂ := ⟨(cx : ℝ) / (S_INT : ℝ), (cy : ℝ) / (S_INT : ℝ)⟩
    (∑ j : Fin m1, stepAngle (farPosePt c b1 ((a1 + j.1) % bodyLen b1))
        (farPosePt c b1 ((a1 + j.1 + 1) % bodyLen b1))) =
      angle02pi (farPosePt c b1 idx1) - angle02pi (farPosePt c b1 a1) +
        2 * Real.pi * ((cr1 - acc.crossings : Nat) : ℝ) ∧
    acc.crossings ≤ cr1 ∧
    (∀ t : ℂ,
      (∑ j : Fin m1, cross2 (farPosePt t b1 ((a1 + j.1) % bodyLen b1))
          (farPosePt t b1 ((a1 + j.1 + 1) % bodyLen b1))) =
        ((((ar1 : ℤ) - (acc.area : ℤ) : ℤ) : ℝ) / (S_INT : ℝ) ^ 2) +
        ((((gx1 : ℤ) - (acc.gx : ℤ) : ℤ) : ℝ) / (S_INT : ℝ)) * (t.re - c.re) +
        ((((gy1 : ℤ) - (acc.gy : ℤ) : ℤ) : ℝ) / (S_INT : ℝ)) * (t.im - c.im)) ∧
    (|(ar1 : ℤ) - (acc.area : ℤ)| ≤ 7 * 10 ^ 14 ∧
     |(gx1 : ℤ) - (acc.gx : ℤ)| ≤ 3 * 10 ^ 6 ∧
     |(gy1 : ℤ) - (acc.gy : ℤ)| ≤ 3 * 10 ^ 6) := by
  have hS_pos : (0 : ℝ) < (S_INT : ℝ) := by unfold S_INT; norm_num
  have hS_val : S_INT = 1048576 := rfl
  have hS2_val : S2_INT = 1099511627776 := rfl
  have hbias_val : ACC_BIAS = 1000000000000000000000000 := rfl
  set idx1 := (a1 + m1) % bodyLen b1
  have hidx1 : idx1 < bodyLen b1 := Nat.mod_lt _ (bodyLen_pos b1)
  set ps := bodyGet b1 a1
  set pe := bodyGet b1 idx1
  set xs := sAdd (sPos cx) ps.qx
  set ys := sAdd (sPos cy) ps.qy
  set xe := sAdd (sPos cx) pe.qx
  set ye := sAdd (sPos cy) pe.qy
  set wx := sSub pe.qx ps.qx
  set wy := sSub pe.qy ps.qy
  set c : ℂ := ⟨(cx : ℝ) / (S_INT : ℝ), (cy : ℝ) / (S_INT : ℝ)⟩
  have hXs : farPosePt c b1 a1 = ⟨xs.toReal / (S_INT : ℝ), ys.toReal / (S_INT : ℝ)⟩ := by
    have h := far_re_im cx cy b1 a1; cases b1 <;> first | exact absurd rfl hb1 | exact h
  have hXe : farPosePt c b1 idx1 = ⟨xe.toReal / (S_INT : ℝ), ye.toReal / (S_INT : ℝ)⟩ := by
    have h := far_re_im cx cy b1 idx1; cases b1 <;> first | exact absurd rfl hb1 | exact h
  have hc_norm : ‖c‖ ≤ 3 / 8 := by
    have hsq : ‖c‖ ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [c]
      have h1 : (cx : ℝ) / (S_INT : ℝ) ≤ 1 / 4 := by
        rw [div_le_iff₀ hS_pos]
        have : (4 * cx : Nat) ≤ S_INT := by omega
        have h' : (4 * cx : ℝ) ≤ (S_INT : ℝ) := by exact_mod_cast this
        linarith
      have h2 : (cy : ℝ) / (S_INT : ℝ) ≤ 1 / 4 := by
        rw [div_le_iff₀ hS_pos]
        have : (4 * cy : Nat) ≤ S_INT := by omega
        have h' : (4 * cy : ℝ) ≤ (S_INT : ℝ) := by exact_mod_cast this
        linarith
      nlinarith only [h1, h2, div_nonneg (Nat.cast_nonneg cx) (le_of_lt hS_pos),
                      div_nonneg (Nat.cast_nonneg cy) (le_of_lt hS_pos)]
    nlinarith only [hsq, norm_nonneg c]
  have hcr_real : 0 < cross2 (farPosePt c b1 a1) (farPosePt c b1 idx1) := by
    rw [hXs, hXe]; unfold cross2
    have halg : xs.toReal / (S_INT : ℝ) * (ye.toReal / (S_INT : ℝ)) -
        ys.toReal / (S_INT : ℝ) * (xe.toReal / (S_INT : ℝ)) =
        (sCross xs ys xe ye).toReal / (S_INT : ℝ) ^ 2 := by rw [SInt.toReal_sCross]; ring
    rw [halg]
    have hpos_r : (0 : ℝ) < (sCross xs ys xe ye).toReal := by simpa using SInt.sPosGt_real hcr_gt
    positivity
  have hpref_bnd := prefDiff_le_bound b1 ha1 hm1
  have hps_b := bodyPt_coords_le_S b1 ha1
  have hpe_b := bodyPt_coords_le_S b1 hidx1
  have hwx_mag : wx.mag ≤ 2 * S_INT := by
    apply sint_mag_le_of_abs
    have h2 : wx.toInt = pe.qx.toInt - ps.qx.toInt := SInt.toInt_sSub _ _
    have h3 : |pe.qx.toInt| ≤ (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hpe_b.1
    have h4 : |ps.qx.toInt| ≤ (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hps_b.1
    rw [h2]; have := int_abs_sub_le h3 h4; push_cast; linarith
  have hwy_mag : wy.mag ≤ 2 * S_INT := by
    apply sint_mag_le_of_abs
    have h2 : wy.toInt = pe.qy.toInt - ps.qy.toInt := SInt.toInt_sSub _ _
    have h3 : |pe.qy.toInt| ≤ (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hpe_b.2
    have h4 : |ps.qy.toInt| ≤ (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hps_b.2
    rw [h2]; have := int_abs_sub_le h3 h4; push_cast; linarith
  have htc_mag : (sCross (sPos cx) (sPos cy) wx wy).mag ≤ S2_INT := by
    apply sint_mag_le_of_abs
    have h2 : (sCross (sPos cx) (sPos cy) wx wy).toInt = (cx : ℤ) * wy.toInt - (cy : ℤ) * wx.toInt := by
      simp [SInt.toInt_sCross]
    have h3 : |wx.toInt| ≤ 2 * (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hwx_mag
    have h4 : |wy.toInt| ≤ 2 * (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hwy_mag
    have hcx' : |(cx : ℤ)| ≤ (S_INT : ℤ) / 4 := by rw [abs_of_nonneg (by omega)]; omega
    have hcy' : |(cy : ℤ)| ≤ (S_INT : ℤ) / 4 := by rw [abs_of_nonneg (by omega)]; omega
    have hmul1 := int_abs_mul_le hcx' h4
    have hmul2 := int_abs_mul_le hcy' h3
    rw [h2]
    have hsub := int_abs_sub_le hmul1 hmul2
    have hS4 : ((S_INT : ℤ) / 4) * (2 * (S_INT : ℤ)) = (S2_INT : ℤ) / 2 := by rw [hS_val, hS2_val]; norm_num
    omega
  have har_eq : ((bAddS (acc.area + prefDiff b1 a1 m1) (sCross (sPos cx) (sPos cy) wx wy) : Nat) : ℤ) =
      (acc.area : ℤ) + (prefDiff b1 a1 m1 : ℤ) + (sCross (sPos cx) (sPos cy) wx wy).toInt := by
    rw [bAddS_toInt (by omega)]; push_cast; ring
  have hgx_eq : ((bAddS acc.gx wy : Nat) : ℤ) = (acc.gx : ℤ) + wy.toInt := bAddS_toInt (by omega)
  have hgy_eq : ((bSubS acc.gy wx : Nat) : ℤ) = (acc.gy : ℤ) - wx.toInt := bSubS_toInt (by omega)
  have hstep_cr := far_cr_step (cr1 := acc.crossings) hXs hXe hcr_real
  refine ⟨?_, hstep_cr.2, ?_, ?_, ?_, ?_⟩
  · have hrun_ang := reuleaux_run_stepAngle hb1 hc_norm 0 ha1 hm0 hm1
      (by simpa [farPosePt_non_d c hb1, unitVec_zero, idx1] using hcr_real)
    have hrun_ang' : (∑ j : Fin m1, stepAngle (farPosePt c b1 ((a1 + j.1) % bodyLen b1))
        (farPosePt c b1 ((a1 + j.1 + 1) % bodyLen b1))) =
        stepAngle (farPosePt c b1 a1) (farPosePt c b1 idx1) := by
      simpa [farPosePt_non_d c hb1, unitVec_zero, idx1] using hrun_ang
    rw [hrun_ang']; exact hstep_cr.1
  · intro t
    have hsum := bodyPt_run_cross2_sum b1 t 0 ha1 hm1
    simp only [unitVec_zero, one_mul] at hsum
    simp_rw [farPosePt_non_d t hb1]
    rw [hsum, har_eq, hgx_eq, hgy_eq]
    have hcr_t : cross2 t (bodyPt b1 idx1 - bodyPt b1 a1) =
        ((sCross (sPos cx) (sPos cy) wx wy).toReal / (S_INT : ℝ) ^ 2) +
        (wy.toReal / (S_INT : ℝ)) * (t.re - c.re) +
        ((-wx.toReal) / (S_INT : ℝ)) * (t.im - c.im) := by
      unfold cross2
      rw [SInt.toReal_sCross]
      have hcx_r : (sPos cx).toReal = (cx : ℝ) := by simp [SInt.toReal]
      have hcy_r : (sPos cy).toReal = (cy : ℝ) := by simp [SInt.toReal]
      have hwx_r : wx.toReal = pe.qx.toReal - ps.qx.toReal := SInt.toReal_sSub _ _
      have hwy_r : wy.toReal = pe.qy.toReal - ps.qy.toReal := SInt.toReal_sSub _ _
      rw [hcx_r, hcy_r, hwx_r, hwy_r]
      simp only [bodyPt, ptComplex, Complex.sub_re, Complex.sub_im, c, ps, pe]
      ring
    simp only [idx1] at hcr_t
    rw [hcr_t]; unfold SInt.toReal; push_cast; ring
  · rw [har_eq]
    have h1 : |(sCross (sPos cx) (sPos cy) wx wy).toInt| ≤ (S2_INT : ℤ) := by
      rw [sint_abs_toInt]; exact_mod_cast htc_mag
    have h2 : |(prefDiff b1 a1 m1 : ℤ)| ≤ 512 * (S2_INT : ℤ) := by
      rw [abs_of_nonneg (by omega)]; exact_mod_cast hpref_bnd
    have h3 : (acc.area : ℤ) + (prefDiff b1 a1 m1 : ℤ) + (sCross (sPos cx) (sPos cy) wx wy).toInt - (acc.area : ℤ) =
        (prefDiff b1 a1 m1 : ℤ) + (sCross (sPos cx) (sPos cy) wx wy).toInt := by ring
    rw [h3]
    have h4 := int_abs_add_le h2 h1
    omega
  · rw [hgx_eq]
    have h1 := sint_abs_toInt wy
    have h2 : (acc.gx : ℤ) + wy.toInt - (acc.gx : ℤ) = wy.toInt := by ring
    rw [h2]; omega
  · rw [hgy_eq]
    have h1 := sint_abs_toInt wx
    have h2 : (acc.gy : ℤ) - wx.toInt - (acc.gy : ℤ) = -wx.toInt := by ring
    rw [h2, abs_neg]; omega

-- Factored helper for Stage 2 bridge: (.d, b2 ≠ .d)
private lemma far_bridge_db {b2 : BodyId} (hb2 : b2 ≠ .d)
    {cx cy ht idx1 a2 cr1 ar1 gx1 gy1 : Nat} (hcx : cx ≤ S_INT / 4) (hcy : cy ≤ S_INT / 4)
    (hidx1 : idx1 < bodyLen .d) (ha2 : a2 < bodyLen b2)
    (hgx1 : (ACC_BIAS / 4 : ℤ) ≤ (gx1 : ℤ)) (hgy1 : (ACC_BIAS / 4 : ℤ) ≤ (gy1 : ℤ))
    (hgt : let p1 := bodyGet .d idx1; let p2 := bodyGet b2 a2
           sPosGt (sCross p1.qx p1.qy (sAdd (sPos cx) p2.qx) (sAdd (sPos cy) p2.qy))
             (Nat.mul (normUb p1.qx.mag p1.qy.mag) ht) = true) :
    let p1 := bodyGet .d idx1
    let p2 := bodyGet b2 a2
    let Xx := p1.qx; let Xy := p1.qy
    let Yx := sAdd (sPos cx) p2.qx; let Yy := sAdd (sPos cy) p2.qy
    let cv := sCross Xx Xy Yx Yy
    let cr2 := if !(hpInt Xx Xy) && hpInt Yx Yy then cr1 + 1 else cr1
    let ar2 := ar1 + cv.mag
    let gx2 := bSubS gx1 Xy
    let gy2 := bAddS gy1 Xx
    let c : ℂ := ⟨(cx : ℝ) / (S_INT : ℝ), (cy : ℝ) / (S_INT : ℝ)⟩
    (∀ t : ℂ, ‖t - c‖ ≤ (ht : ℝ) / (S_INT : ℝ) →
      0 < cross2 (farPosePt t .d idx1) (farPosePt t b2 a2)) ∧
    (stepAngle (farPosePt c .d idx1) (farPosePt c b2 a2) =
      angle02pi (farPosePt c b2 a2) - angle02pi (farPosePt c .d idx1) +
      2 * Real.pi * ((cr2 - cr1 : Nat) : ℝ) ∧ cr1 ≤ cr2) ∧
    (∀ t : ℂ, cross2 (farPosePt t .d idx1) (farPosePt t b2 a2) =
      ((((ar2 : ℤ) - (ar1 : ℤ) : ℤ) : ℝ) / (S_INT : ℝ) ^ 2) +
      ((((gx2 : ℤ) - (gx1 : ℤ) : ℤ) : ℝ) / (S_INT : ℝ)) * (t.re - c.re) +
      ((((gy2 : ℤ) - (gy1 : ℤ) : ℤ) : ℝ) / (S_INT : ℝ)) * (t.im - c.im)) ∧
    (|(ar2 : ℤ) - (ar1 : ℤ)| ≤ 10 ^ 14 ∧ |(gx2 : ℤ) - (gx1 : ℤ)| ≤ 5 * 10 ^ 6 ∧ |(gy2 : ℤ) - (gy1 : ℤ)| ≤ 5 * 10 ^ 6) := by
  have hS_pos : (0 : ℝ) < (S_INT : ℝ) := by unfold S_INT; norm_num
  have hS_val : S_INT = 1048576 := rfl
  have hS2_val : S2_INT = 1099511627776 := rfl
  have hbias_val : ACC_BIAS = 1000000000000000000000000 := rfl
  set p1 := bodyGet .d idx1; set p2 := bodyGet b2 a2
  set Xx := p1.qx; set Xy := p1.qy
  set Yx := sAdd (sPos cx) p2.qx; set Yy := sAdd (sPos cy) p2.qy
  set cv := sCross Xx Xy Yx Yy
  set rad := Nat.mul (normUb Xx.mag Xy.mag) ht
  set c : ℂ := ⟨(cx : ℝ) / (S_INT : ℝ), (cy : ℝ) / (S_INT : ℝ)⟩
  have hXc : farPosePt c .d idx1 = ⟨Xx.toReal / (S_INT : ℝ), Xy.toReal / (S_INT : ℝ)⟩ := far_re_im cx cy .d idx1
  have hYc : farPosePt c b2 a2 = ⟨Yx.toReal / (S_INT : ℝ), Yy.toReal / (S_INT : ℝ)⟩ := by
    have h := far_re_im cx cy b2 a2; cases b2 <;> first | exact absurd rfl hb2 | exact h
  have hcr2_eq : cv.toReal / (S_INT : ℝ) ^ 2 = cross2 (farPosePt c .d idx1) (farPosePt c b2 a2) := by
    rw [hXc, hYc]; unfold cross2; rw [SInt.toReal_sCross]; ring
  obtain ⟨hmag, _⟩ := SInt.sPosGt_mag hgt
  have hX_norm : ‖farPosePt c .d idx1‖ ≤ (normUb Xx.mag Xy.mag : ℝ) / (S_INT : ℝ) := by
    rw [hXc]
    have h1 : ‖(⟨Xx.toReal, Xy.toReal⟩ : ℂ)‖ ≤ (normUb Xx.mag Xy.mag : ℝ) :=
      norm_le_normUb (by simp [SInt.abs_toReal]) (by simp [SInt.abs_toReal])
    have hsc : (⟨Xx.toReal / (S_INT : ℝ), Xy.toReal / (S_INT : ℝ)⟩ : ℂ) =
        ((1 / (S_INT : ℝ) : ℝ) : ℂ) * ⟨Xx.toReal, Xy.toReal⟩ := by
      apply Complex.ext <;>
        (simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                    zero_mul, sub_zero, add_zero]; ring)
    rw [hsc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right h1 (le_of_lt hS_pos)
  have hdiff_eq : ∀ t : ℂ, cross2 (farPosePt t .d idx1) (farPosePt t b2 a2) -
      cross2 (farPosePt c .d idx1) (farPosePt c b2 a2) = cross2 (farPosePt c .d idx1) (t - c) := by
    intro t; simp only [farPosePt]
    rw [← cross2_sub_right]; congr 1; cases b2 <;> first | exact absurd rfl hb2 | ring
  have hpos_t : ∀ t : ℂ, ‖t - c‖ ≤ (ht : ℝ) / (S_INT : ℝ) →
      0 < cross2 (farPosePt t .d idx1) (farPosePt t b2 a2) := by
    intro t htc
    apply far_bridge_pos hcr2_eq hgt
    rw [hdiff_eq t]
    calc |cross2 (farPosePt c .d idx1) (t - c)|
        ≤ ‖farPosePt c .d idx1‖ * ‖t - c‖ := cross2_le_norm_mul _ _
      _ ≤ ((normUb Xx.mag Xy.mag : ℝ) / (S_INT : ℝ)) * ((ht : ℝ) / (S_INT : ℝ)) :=
          mul_le_mul hX_norm htc (norm_nonneg _) (by positivity)
      _ = (rad : ℝ) / (S_INT : ℝ) ^ 2 := by simp [rad]; ring
  have hp1_b := bodyPt_coords_le_S .d hidx1
  have hp2_b := bodyPt_coords_le_S b2 ha2
  have hgx_eq : ((bSubS gx1 Xy : Nat) : ℤ) = (gx1 : ℤ) - Xy.toInt := bSubS_toInt (by dsimp only [Xy, p1]; omega)
  have hgy_eq : ((bAddS gy1 Xx : Nat) : ℤ) = (gy1 : ℤ) + Xx.toInt := bAddS_toInt (by dsimp only [Xx, p1]; omega)
  have hcv_bnd : cv.mag ≤ 4 * S2_INT := by
    apply sint_mag_le_of_abs
    have h1 : cv.toInt = Xx.toInt * Yy.toInt - Xy.toInt * Yx.toInt := SInt.toInt_sCross _ _ _ _
    have hXx : |Xx.toInt| ≤ (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hp1_b.1
    have hXy : |Xy.toInt| ≤ (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hp1_b.2
    have hcx' : |(cx : ℤ)| ≤ (S_INT : ℤ) := by rw [abs_of_nonneg (by omega)]; omega
    have hcy' : |(cy : ℤ)| ≤ (S_INT : ℤ) := by rw [abs_of_nonneg (by omega)]; omega
    have hYx : |Yx.toInt| ≤ 2 * (S_INT : ℤ) := by
      have h' : Yx.toInt = (cx : ℤ) + p2.qx.toInt := by simp [Yx, SInt.toInt_sAdd]
      have hp : |p2.qx.toInt| ≤ (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hp2_b.1
      rw [h']; have := int_abs_add_le hcx' hp; omega
    have hYy : |Yy.toInt| ≤ 2 * (S_INT : ℤ) := by
      have h' : Yy.toInt = (cy : ℤ) + p2.qy.toInt := by simp [Yy, SInt.toInt_sAdd]
      have hp : |p2.qy.toInt| ≤ (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hp2_b.2
      rw [h']; have := int_abs_add_le hcy' hp; omega
    have h2 := int_abs_mul_le hXx hYy
    have h3 := int_abs_mul_le hXy hYx
    have h4 := int_abs_sub_le h2 h3
    have hS2 : (S_INT : ℤ) * (2 * (S_INT : ℤ)) = 2 * (S2_INT : ℤ) := by rw [hS_val, hS2_val]; norm_num
    rw [h1]; push_cast; omega
  refine ⟨hpos_t, far_cr_step hXc hYc (hpos_t c (by simp; positivity)), fun t => ?_, ?_, ?_, ?_⟩
  · have h1 := hdiff_eq t
    have hcr_tc : cross2 (farPosePt c .d idx1) (t - c) =
        ((-Xy.toReal) / (S_INT : ℝ)) * (t.re - c.re) + (Xx.toReal / (S_INT : ℝ)) * (t.im - c.im) := by
      rw [hXc]; unfold cross2; simp; ring
    rw [hgx_eq, hgy_eq]
    have har_r : ((((ar1 + cv.mag : Nat) : ℤ) - (ar1 : ℤ) : ℤ) : ℝ) = cv.toReal := by
      unfold SInt.toReal; rw [hmag]; push_cast; ring
    rw [har_r, hcr2_eq]
    have h2 : cross2 (farPosePt t .d idx1) (farPosePt t b2 a2) =
        cross2 (farPosePt c .d idx1) (farPosePt c b2 a2) + cross2 (farPosePt c .d idx1) (t - c) := by linarith
    rw [h2, hcr_tc]; unfold SInt.toReal; push_cast; ring
  · have hsub : ((ar1 + cv.mag : Nat) : ℤ) - (ar1 : ℤ) = (cv.mag : ℤ) := by omega
    rw [hsub, abs_of_nonneg (by omega)]; omega
  · rw [hgx_eq]
    have hsub : (gx1 : ℤ) - Xy.toInt - (gx1 : ℤ) = -Xy.toInt := by ring
    rw [hsub, abs_neg, sint_abs_toInt]; dsimp only [Xy, p1]; omega
  · rw [hgy_eq]
    have hsub : (gy1 : ℤ) + Xx.toInt - (gy1 : ℤ) = Xx.toInt := by ring
    rw [hsub, sint_abs_toInt]; dsimp only [Xx, p1]; omega

-- Factored helper for Stage 2 bridge: (b1 ≠ .d, .d)
private lemma far_bridge_bd {b1 : BodyId} (hb1 : b1 ≠ .d)
    {cx cy ht idx1 a2 cr1 ar1 gx1 gy1 : Nat} (hcx : cx ≤ S_INT / 4) (hcy : cy ≤ S_INT / 4)
    (hidx1 : idx1 < bodyLen b1) (ha2 : a2 < bodyLen .d)
    (hgx1 : (ACC_BIAS / 4 : ℤ) ≤ (gx1 : ℤ)) (hgy1 : (ACC_BIAS / 4 : ℤ) ≤ (gy1 : ℤ))
    (hgt : let p1 := bodyGet b1 idx1; let p2 := bodyGet .d a2
           sPosGt (sCross (sAdd (sPos cx) p1.qx) (sAdd (sPos cy) p1.qy) p2.qx p2.qy)
             (Nat.mul (normUb p2.qx.mag p2.qy.mag) ht) = true) :
    let p1 := bodyGet b1 idx1
    let p2 := bodyGet .d a2
    let Xx := sAdd (sPos cx) p1.qx; let Xy := sAdd (sPos cy) p1.qy
    let Yx := p2.qx; let Yy := p2.qy
    let cv := sCross Xx Xy Yx Yy
    let cr2 := if !(hpInt Xx Xy) && hpInt Yx Yy then cr1 + 1 else cr1
    let ar2 := ar1 + cv.mag
    let gx2 := bAddS gx1 Yy
    let gy2 := bSubS gy1 Yx
    let c : ℂ := ⟨(cx : ℝ) / (S_INT : ℝ), (cy : ℝ) / (S_INT : ℝ)⟩
    (∀ t : ℂ, ‖t - c‖ ≤ (ht : ℝ) / (S_INT : ℝ) →
      0 < cross2 (farPosePt t b1 idx1) (farPosePt t .d a2)) ∧
    (stepAngle (farPosePt c b1 idx1) (farPosePt c .d a2) =
      angle02pi (farPosePt c .d a2) - angle02pi (farPosePt c b1 idx1) +
      2 * Real.pi * ((cr2 - cr1 : Nat) : ℝ) ∧ cr1 ≤ cr2) ∧
    (∀ t : ℂ, cross2 (farPosePt t b1 idx1) (farPosePt t .d a2) =
      ((((ar2 : ℤ) - (ar1 : ℤ) : ℤ) : ℝ) / (S_INT : ℝ) ^ 2) +
      ((((gx2 : ℤ) - (gx1 : ℤ) : ℤ) : ℝ) / (S_INT : ℝ)) * (t.re - c.re) +
      ((((gy2 : ℤ) - (gy1 : ℤ) : ℤ) : ℝ) / (S_INT : ℝ)) * (t.im - c.im)) ∧
    (|(ar2 : ℤ) - (ar1 : ℤ)| ≤ 10 ^ 14 ∧ |(gx2 : ℤ) - (gx1 : ℤ)| ≤ 5 * 10 ^ 6 ∧ |(gy2 : ℤ) - (gy1 : ℤ)| ≤ 5 * 10 ^ 6) := by
  have hS_pos : (0 : ℝ) < (S_INT : ℝ) := by unfold S_INT; norm_num
  have hS_val : S_INT = 1048576 := rfl
  have hS2_val : S2_INT = 1099511627776 := rfl
  have hbias_val : ACC_BIAS = 1000000000000000000000000 := rfl
  set p1 := bodyGet b1 idx1; set p2 := bodyGet .d a2
  set Xx := sAdd (sPos cx) p1.qx; set Xy := sAdd (sPos cy) p1.qy
  set Yx := p2.qx; set Yy := p2.qy
  set cv := sCross Xx Xy Yx Yy
  set rad := Nat.mul (normUb Yx.mag Yy.mag) ht
  set c : ℂ := ⟨(cx : ℝ) / (S_INT : ℝ), (cy : ℝ) / (S_INT : ℝ)⟩
  have hXc : farPosePt c b1 idx1 = ⟨Xx.toReal / (S_INT : ℝ), Xy.toReal / (S_INT : ℝ)⟩ := by
    have h := far_re_im cx cy b1 idx1; cases b1 <;> first | exact absurd rfl hb1 | exact h
  have hYc : farPosePt c .d a2 = ⟨Yx.toReal / (S_INT : ℝ), Yy.toReal / (S_INT : ℝ)⟩ := far_re_im cx cy .d a2
  have hcr2_eq : cv.toReal / (S_INT : ℝ) ^ 2 = cross2 (farPosePt c b1 idx1) (farPosePt c .d a2) := by
    rw [hXc, hYc]; unfold cross2; rw [SInt.toReal_sCross]; ring
  obtain ⟨hmag, _⟩ := SInt.sPosGt_mag hgt
  have hY_norm : ‖farPosePt c .d a2‖ ≤ (normUb Yx.mag Yy.mag : ℝ) / (S_INT : ℝ) := by
    rw [hYc]
    have h1 : ‖(⟨Yx.toReal, Yy.toReal⟩ : ℂ)‖ ≤ (normUb Yx.mag Yy.mag : ℝ) :=
      norm_le_normUb (by simp [SInt.abs_toReal]) (by simp [SInt.abs_toReal])
    have hsc : (⟨Yx.toReal / (S_INT : ℝ), Yy.toReal / (S_INT : ℝ)⟩ : ℂ) =
        ((1 / (S_INT : ℝ) : ℝ) : ℂ) * ⟨Yx.toReal, Yy.toReal⟩ := by
      apply Complex.ext <;>
        (simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                    zero_mul, sub_zero, add_zero]; ring)
    rw [hsc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right h1 (le_of_lt hS_pos)
  have hdiff_eq : ∀ t : ℂ, cross2 (farPosePt t b1 idx1) (farPosePt t .d a2) -
      cross2 (farPosePt c b1 idx1) (farPosePt c .d a2) = cross2 (t - c) (farPosePt c .d a2) := by
    intro t; simp only [farPosePt]
    rw [← cross2_sub_left]; congr 1; cases b1 <;> first | exact absurd rfl hb1 | ring
  have hpos_t : ∀ t : ℂ, ‖t - c‖ ≤ (ht : ℝ) / (S_INT : ℝ) →
      0 < cross2 (farPosePt t b1 idx1) (farPosePt t .d a2) := by
    intro t htc
    apply far_bridge_pos hcr2_eq hgt
    rw [hdiff_eq t]
    calc |cross2 (t - c) (farPosePt c .d a2)|
        ≤ ‖t - c‖ * ‖farPosePt c .d a2‖ := cross2_le_norm_mul _ _
      _ ≤ ((ht : ℝ) / (S_INT : ℝ)) * ((normUb Yx.mag Yy.mag : ℝ) / (S_INT : ℝ)) :=
          mul_le_mul htc hY_norm (norm_nonneg _) (by positivity)
      _ = (rad : ℝ) / (S_INT : ℝ) ^ 2 := by simp [rad]; ring
  have hp1_b := bodyPt_coords_le_S b1 hidx1
  have hp2_b := bodyPt_coords_le_S .d ha2
  have hgx_eq : ((bAddS gx1 Yy : Nat) : ℤ) = (gx1 : ℤ) + Yy.toInt := bAddS_toInt (by dsimp only [Yy, p2]; omega)
  have hgy_eq : ((bSubS gy1 Yx : Nat) : ℤ) = (gy1 : ℤ) - Yx.toInt := bSubS_toInt (by dsimp only [Yx, p2]; omega)
  have hcv_bnd : cv.mag ≤ 4 * S2_INT := by
    apply sint_mag_le_of_abs
    have h1 : cv.toInt = Xx.toInt * Yy.toInt - Xy.toInt * Yx.toInt := SInt.toInt_sCross _ _ _ _
    have hYx : |Yx.toInt| ≤ (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hp2_b.1
    have hYy : |Yy.toInt| ≤ (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hp2_b.2
    have hcx' : |(cx : ℤ)| ≤ (S_INT : ℤ) := by rw [abs_of_nonneg (by omega)]; omega
    have hcy' : |(cy : ℤ)| ≤ (S_INT : ℤ) := by rw [abs_of_nonneg (by omega)]; omega
    have hXx : |Xx.toInt| ≤ 2 * (S_INT : ℤ) := by
      have h' : Xx.toInt = (cx : ℤ) + p1.qx.toInt := by simp [Xx, SInt.toInt_sAdd]
      have hp : |p1.qx.toInt| ≤ (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hp1_b.1
      rw [h']; have := int_abs_add_le hcx' hp; omega
    have hXy : |Xy.toInt| ≤ 2 * (S_INT : ℤ) := by
      have h' : Xy.toInt = (cy : ℤ) + p1.qy.toInt := by simp [Xy, SInt.toInt_sAdd]
      have hp : |p1.qy.toInt| ≤ (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hp1_b.2
      rw [h']; have := int_abs_add_le hcy' hp; omega
    have h2 := int_abs_mul_le hXx hYy
    have h3 := int_abs_mul_le hXy hYx
    have h4 := int_abs_sub_le h2 h3
    have hS2 : (2 * (S_INT : ℤ)) * (S_INT : ℤ) = 2 * (S2_INT : ℤ) := by rw [hS_val, hS2_val]; norm_num
    rw [h1]; push_cast; omega
  refine ⟨hpos_t, far_cr_step hXc hYc (hpos_t c (by simp; positivity)), fun t => ?_, ?_, ?_, ?_⟩
  · have h1 := hdiff_eq t
    have hcr_tc : cross2 (t - c) (farPosePt c .d a2) =
        (Yy.toReal / (S_INT : ℝ)) * (t.re - c.re) + ((-Yx.toReal) / (S_INT : ℝ)) * (t.im - c.im) := by
      rw [hYc]; unfold cross2; simp; ring
    rw [hgx_eq, hgy_eq]
    have har_r : ((((ar1 + cv.mag : Nat) : ℤ) - (ar1 : ℤ) : ℤ) : ℝ) = cv.toReal := by
      unfold SInt.toReal; rw [hmag]; push_cast; ring
    rw [har_r, hcr2_eq]
    have h2 : cross2 (farPosePt t b1 idx1) (farPosePt t .d a2) =
        cross2 (farPosePt c b1 idx1) (farPosePt c .d a2) + cross2 (t - c) (farPosePt c .d a2) := by linarith
    rw [h2, hcr_tc]; unfold SInt.toReal; push_cast; ring
  · have hsub : ((ar1 + cv.mag : Nat) : ℤ) - (ar1 : ℤ) = (cv.mag : ℤ) := by omega
    rw [hsub, abs_of_nonneg (by omega)]; omega
  · rw [hgx_eq]
    have hsub : (gx1 : ℤ) + Yy.toInt - (gx1 : ℤ) = Yy.toInt := by ring
    rw [hsub, sint_abs_toInt]; dsimp only [Yy, p2]; omega
  · rw [hgy_eq]
    have hsub : (gy1 : ℤ) - Yx.toInt - (gy1 : ℤ) = -Yx.toInt := by ring
    rw [hsub, abs_neg, sint_abs_toInt]; dsimp only [Yx, p2]; omega

-- Factored helper for Stage 2 bridge: (b1 ≠ .d, b2 ≠ .d)
private lemma far_bridge_bb {b1 b2 : BodyId} (hb1 : b1 ≠ .d) (hb2 : b2 ≠ .d)
    {cx cy ht idx1 a2 cr1 ar1 gx1 gy1 : Nat} (hcx : cx ≤ S_INT / 4) (hcy : cy ≤ S_INT / 4)
    (hidx1 : idx1 < bodyLen b1) (ha2 : a2 < bodyLen b2)
    (hgx1 : (ACC_BIAS / 4 : ℤ) ≤ (gx1 : ℤ)) (hgy1 : (ACC_BIAS / 4 : ℤ) ≤ (gy1 : ℤ))
    (hgt : let p1 := bodyGet b1 idx1; let p2 := bodyGet b2 a2
           let wx := sSub p2.qx p1.qx; let wy := sSub p2.qy p1.qy
           sPosGt (sAdd (sCross p1.qx p1.qy p2.qx p2.qy) (sCross (sPos cx) (sPos cy) wx wy))
             (Nat.mul (normUb wx.mag wy.mag) ht) = true) :
    let p1 := bodyGet b1 idx1; let p2 := bodyGet b2 a2
    let Xx := sAdd (sPos cx) p1.qx; let Xy := sAdd (sPos cy) p1.qy
    let Yx := sAdd (sPos cx) p2.qx; let Yy := sAdd (sPos cy) p2.qy
    let wx := sSub p2.qx p1.qx; let wy := sSub p2.qy p1.qy
    let cv := sAdd (sCross p1.qx p1.qy p2.qx p2.qy) (sCross (sPos cx) (sPos cy) wx wy)
    let cr2 := if !(hpInt Xx Xy) && hpInt Yx Yy then cr1 + 1 else cr1
    let ar2 := ar1 + cv.mag
    let gx2 := bAddS gx1 wy
    let gy2 := bSubS gy1 wx
    let c : ℂ := ⟨(cx : ℝ) / (S_INT : ℝ), (cy : ℝ) / (S_INT : ℝ)⟩
    (∀ t : ℂ, ‖t - c‖ ≤ (ht : ℝ) / (S_INT : ℝ) →
      0 < cross2 (farPosePt t b1 idx1) (farPosePt t b2 a2)) ∧
    (stepAngle (farPosePt c b1 idx1) (farPosePt c b2 a2) =
      angle02pi (farPosePt c b2 a2) - angle02pi (farPosePt c b1 idx1) +
      2 * Real.pi * ((cr2 - cr1 : Nat) : ℝ) ∧ cr1 ≤ cr2) ∧
    (∀ t : ℂ, cross2 (farPosePt t b1 idx1) (farPosePt t b2 a2) =
      ((((ar2 : ℤ) - (ar1 : ℤ) : ℤ) : ℝ) / (S_INT : ℝ) ^ 2) +
      ((((gx2 : ℤ) - (gx1 : ℤ) : ℤ) : ℝ) / (S_INT : ℝ)) * (t.re - c.re) +
      ((((gy2 : ℤ) - (gy1 : ℤ) : ℤ) : ℝ) / (S_INT : ℝ)) * (t.im - c.im)) ∧
    (|(ar2 : ℤ) - (ar1 : ℤ)| ≤ 10 ^ 14 ∧ |(gx2 : ℤ) - (gx1 : ℤ)| ≤ 5 * 10 ^ 6 ∧ |(gy2 : ℤ) - (gy1 : ℤ)| ≤ 5 * 10 ^ 6) := by
  have hS_pos : (0 : ℝ) < (S_INT : ℝ) := by unfold S_INT; norm_num
  have hS_val : S_INT = 1048576 := rfl
  have hS2_val : S2_INT = 1099511627776 := rfl
  have hbias_val : ACC_BIAS = 1000000000000000000000000 := rfl
  set p1 := bodyGet b1 idx1; set p2 := bodyGet b2 a2
  set Xx := sAdd (sPos cx) p1.qx; set Xy := sAdd (sPos cy) p1.qy
  set Yx := sAdd (sPos cx) p2.qx; set Yy := sAdd (sPos cy) p2.qy
  set wx := sSub p2.qx p1.qx; set wy := sSub p2.qy p1.qy
  set cv := sAdd (sCross p1.qx p1.qy p2.qx p2.qy) (sCross (sPos cx) (sPos cy) wx wy)
  set rad := Nat.mul (normUb wx.mag wy.mag) ht
  set c : ℂ := ⟨(cx : ℝ) / (S_INT : ℝ), (cy : ℝ) / (S_INT : ℝ)⟩
  have hXc : farPosePt c b1 idx1 = ⟨Xx.toReal / (S_INT : ℝ), Xy.toReal / (S_INT : ℝ)⟩ := by
    have h := far_re_im cx cy b1 idx1; cases b1 <;> first | exact absurd rfl hb1 | exact h
  have hYc : farPosePt c b2 a2 = ⟨Yx.toReal / (S_INT : ℝ), Yy.toReal / (S_INT : ℝ)⟩ := by
    have h := far_re_im cx cy b2 a2; cases b2 <;> first | exact absurd rfl hb2 | exact h
  have hcv_eq : cv.toReal / (S_INT : ℝ) ^ 2 = cross2 (farPosePt c b1 idx1) (farPosePt c b2 a2) := by
    rw [hXc, hYc]; unfold cross2
    simp only [cv, wx, wy, Xx, Xy, Yx, Yy, SInt.toReal_sAdd, SInt.toReal_sCross, SInt.toReal_sSub]
    ring
  obtain ⟨hmag, _⟩ := SInt.sPosGt_mag hgt
  have hw_norm : ‖bodyPt b2 a2 - bodyPt b1 idx1‖ ≤ (normUb wx.mag wy.mag : ℝ) / (S_INT : ℝ) := by
    have h1 : ‖(⟨wx.toReal, wy.toReal⟩ : ℂ)‖ ≤ (normUb wx.mag wy.mag : ℝ) :=
      norm_le_normUb (by simp [SInt.abs_toReal]) (by simp [SInt.abs_toReal])
    have hsc : bodyPt b2 a2 - bodyPt b1 idx1 = ((1 / (S_INT : ℝ) : ℝ) : ℂ) * ⟨wx.toReal, wy.toReal⟩ := by
      apply Complex.ext <;>
        (simp only [bodyPt, ptComplex, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
                    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, wx, wy,
                    SInt.toReal_sSub, p1, p2]; ring)
    rw [hsc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right h1 (le_of_lt hS_pos)
  have hdiff_eq : ∀ t : ℂ, cross2 (farPosePt t b1 idx1) (farPosePt t b2 a2) -
      cross2 (farPosePt c b1 idx1) (farPosePt c b2 a2) = cross2 (t - c) (bodyPt b2 a2 - bodyPt b1 idx1) := by
    intro t; simp only [farPosePt_non_d t hb1, farPosePt_non_d t hb2, farPosePt_non_d c hb1, farPosePt_non_d c hb2]
    unfold cross2; simp; ring
  have hpos_t : ∀ t : ℂ, ‖t - c‖ ≤ (ht : ℝ) / (S_INT : ℝ) →
      0 < cross2 (farPosePt t b1 idx1) (farPosePt t b2 a2) := by
    intro t htc
    apply far_bridge_pos hcv_eq hgt
    rw [hdiff_eq t]
    calc |cross2 (t - c) (bodyPt b2 a2 - bodyPt b1 idx1)|
        ≤ ‖t - c‖ * ‖bodyPt b2 a2 - bodyPt b1 idx1‖ := cross2_le_norm_mul _ _
      _ ≤ ((ht : ℝ) / (S_INT : ℝ)) * ((normUb wx.mag wy.mag : ℝ) / (S_INT : ℝ)) :=
          mul_le_mul htc hw_norm (norm_nonneg _) (by positivity)
      _ = (rad : ℝ) / (S_INT : ℝ) ^ 2 := by simp [rad]; ring
  have hp1_b := bodyPt_coords_le_S b1 hidx1
  have hp2_b := bodyPt_coords_le_S b2 ha2
  have hwx_mag : wx.mag ≤ 2 * S_INT := by
    apply sint_mag_le_of_abs
    have h2 : wx.toInt = p2.qx.toInt - p1.qx.toInt := SInt.toInt_sSub _ _
    have h3 : |p2.qx.toInt| ≤ (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hp2_b.1
    have h4 : |p1.qx.toInt| ≤ (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hp1_b.1
    rw [h2]; have := int_abs_sub_le h3 h4; push_cast; linarith
  have hwy_mag : wy.mag ≤ 2 * S_INT := by
    apply sint_mag_le_of_abs
    have h2 : wy.toInt = p2.qy.toInt - p1.qy.toInt := SInt.toInt_sSub _ _
    have h3 : |p2.qy.toInt| ≤ (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hp2_b.2
    have h4 : |p1.qy.toInt| ≤ (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hp1_b.2
    rw [h2]; have := int_abs_sub_le h3 h4; push_cast; linarith
  have hgx_eq : ((bAddS gx1 wy : Nat) : ℤ) = (gx1 : ℤ) + wy.toInt := bAddS_toInt (by omega)
  have hgy_eq : ((bSubS gy1 wx : Nat) : ℤ) = (gy1 : ℤ) - wx.toInt := bSubS_toInt (by omega)
  have hcv_bnd : cv.mag ≤ 6 * S2_INT := by
    apply sint_mag_le_of_abs
    have h1 : cv.toInt = (p1.qx.toInt * p2.qy.toInt - p1.qy.toInt * p2.qx.toInt) +
        ((cx : ℤ) * wy.toInt - (cy : ℤ) * wx.toInt) := by
      simp [cv, SInt.toInt_sAdd, SInt.toInt_sCross]
    have hp1x : |p1.qx.toInt| ≤ (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hp1_b.1
    have hp1y : |p1.qy.toInt| ≤ (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hp1_b.2
    have hp2x : |p2.qx.toInt| ≤ (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hp2_b.1
    have hp2y : |p2.qy.toInt| ≤ (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hp2_b.2
    have hwx' : |wx.toInt| ≤ 2 * (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hwx_mag
    have hwy' : |wy.toInt| ≤ 2 * (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hwy_mag
    have hcx' : |(cx : ℤ)| ≤ (S_INT : ℤ) / 4 := by rw [abs_of_nonneg (by omega)]; omega
    have hcy' : |(cy : ℤ)| ≤ (S_INT : ℤ) / 4 := by rw [abs_of_nonneg (by omega)]; omega
    have hA := int_abs_mul_le hp1x hp2y
    have hB := int_abs_mul_le hp1y hp2x
    have hC := int_abs_mul_le hcx' hwy'
    have hD := int_abs_mul_le hcy' hwx'
    have htri1 := int_abs_sub_le hA hB
    have htri2 := int_abs_sub_le hC hD
    have htri := int_abs_add_le htri1 htri2
    have hS2 : (S_INT : ℤ) * (S_INT : ℤ) = (S2_INT : ℤ) := by rw [hS_val, hS2_val]; norm_num
    have hS4 : ((S_INT : ℤ) / 4) * (2 * (S_INT : ℤ)) = (S2_INT : ℤ) / 2 := by rw [hS_val, hS2_val]; norm_num
    rw [h1]; push_cast; omega
  refine ⟨hpos_t, far_cr_step hXc hYc (hpos_t c (by simp; positivity)), fun t => ?_, ?_, ?_, ?_⟩
  · have h1 := hdiff_eq t
    have hcr_tc : cross2 (t - c) (bodyPt b2 a2 - bodyPt b1 idx1) =
        (wy.toReal / (S_INT : ℝ)) * (t.re - c.re) + ((-wx.toReal) / (S_INT : ℝ)) * (t.im - c.im) := by
      unfold cross2
      simp only [bodyPt, ptComplex, Complex.sub_re, Complex.sub_im, wx, wy, SInt.toReal_sSub]
      ring
    rw [hgx_eq, hgy_eq]
    have har_r : ((((ar1 + cv.mag : Nat) : ℤ) - (ar1 : ℤ) : ℤ) : ℝ) = cv.toReal := by
      unfold SInt.toReal; rw [hmag]; push_cast; ring
    rw [har_r, hcv_eq]
    have h2 : cross2 (farPosePt t b1 idx1) (farPosePt t b2 a2) =
        cross2 (farPosePt c b1 idx1) (farPosePt c b2 a2) + cross2 (t - c) (bodyPt b2 a2 - bodyPt b1 idx1) := by linarith
    rw [h2, hcr_tc]; unfold SInt.toReal; push_cast; ring
  · have hsub : ((ar1 + cv.mag : Nat) : ℤ) - (ar1 : ℤ) = (cv.mag : ℤ) := by omega
    rw [hsub, abs_of_nonneg (by omega)]; omega
  · rw [hgx_eq]
    have hsub : (gx1 : ℤ) + wy.toInt - (gx1 : ℤ) = wy.toInt := by ring
    rw [hsub, sint_abs_toInt]; omega
  · rw [hgy_eq]
    have hsub : (gy1 : ℤ) - wx.toInt - (gy1 : ℤ) = -wx.toInt := by ring
    rw [hsub, abs_neg, sint_abs_toInt]; omega

private lemma bodyEq_eq_true {a b : BodyId} (h : bodyEq a b = true) : a = b := by
  cases a <;> cases b <;> simp [bodyEq] at h ⊢

/-- Single-edge soundness invariant for `checkFar2DEdge`. -/
private lemma checkFar2DEdge_sound {tb : BodyId}
    {cx cy ht : Nat} (hcx : cx ≤ S_INT / 4) (hcy : cy ≤ S_INT / 4)
    {it1 it2 : Nat} {acc : Far2DAcc}
    (hacc_ok : acc.ok = true)
    (hacc_a : (ACC_BIAS / 2 : ℤ) ≤ (acc.area : ℤ) ∧ (acc.area : ℤ) ≤ (3 * ACC_BIAS / 2 : ℤ))
    (hacc_gx : (ACC_BIAS / 2 : ℤ) ≤ (acc.gx : ℤ) ∧ (acc.gx : ℤ) ≤ (3 * ACC_BIAS / 2 : ℤ))
    (hacc_gy : (ACC_BIAS / 2 : ℤ) ≤ (acc.gy : ℤ) ∧ (acc.gy : ℤ) ≤ (3 * ACC_BIAS / 2 : ℤ))
    (hres : (checkFar2DEdge tb cx cy ht it1 it2 acc).ok = true) :
    let res := checkFar2DEdge tb cx cy ht it1 it2 acc
    let c : ℂ := ⟨(cx : ℝ) / (S_INT : ℝ), (cy : ℝ) / (S_INT : ℝ)⟩
    let (b1, a1, m1) := unpackItem it1
    let (b2, a2, _) := unpackItem it2
    ((b1 = .d ∨ b1 = tb) ∧ (b2 = .d ∨ b2 = tb) ∧ a1 < bodyLen b1 ∧ m1 < bodyLen b1 ∧ a2 < bodyLen b2) ∧
    (∀ t : ℂ, ‖t‖ ≤ 3 / 8 → ‖t - c‖ ≤ (ht : ℝ) / (S_INT : ℝ) →
      itemEdgeAll (fun u v => 0 < cross2 u v) (farPosePt t) it1 it2) ∧
    (itemEdgeSum stepAngle (farPosePt c) it1 it2 =
      angle02pi (farPosePt c b2 a2) - angle02pi (farPosePt c b1 a1) +
        2 * Real.pi * ((res.crossings - acc.crossings : Nat) : ℝ) ∧
      acc.crossings ≤ res.crossings) ∧
    (∀ t : ℂ,
      itemEdgeSum cross2 (farPosePt t) it1 it2 =
        ((((res.area : ℤ) - (acc.area : ℤ) : ℤ) : ℝ) / (S_INT : ℝ) ^ 2) +
        ((((res.gx : ℤ) - (acc.gx : ℤ) : ℤ) : ℝ) / (S_INT : ℝ)) * (t.re - c.re) +
        ((((res.gy : ℤ) - (acc.gy : ℤ) : ℤ) : ℝ) / (S_INT : ℝ)) * (t.im - c.im)) ∧
    (|(res.area : ℤ) - (acc.area : ℤ)| ≤ 10 ^ 15 ∧
     |(res.gx : ℤ) - (acc.gx : ℤ)| ≤ 10 ^ 7 ∧
     |(res.gy : ℤ) - (acc.gy : ℤ)| ≤ 10 ^ 7) := by
  have hS_pos : (0 : ℝ) < (S_INT : ℝ) := by unfold S_INT; norm_num
  have hS_val : S_INT = 1048576 := rfl
  have hS2_val : S2_INT = 1099511627776 := rfl
  have hbias_val : ACC_BIAS = 1000000000000000000000000 := rfl
  set c : ℂ := ⟨(cx : ℝ) / (S_INT : ℝ), (cy : ℝ) / (S_INT : ℝ)⟩
  rcases hup1 : unpackItem it1 with ⟨b1, a1, m1⟩
  rcases hup2 : unpackItem it2 with ⟨b2, a2, m2⟩
  have hres0 : (checkFar2DEdge tb cx cy ht it1 it2 acc).ok = true := hres
  unfold checkFar2DEdge at hres0
  simp only [hacc_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hup1, hup2] at hres0
  have hokB : (bodyEq b1 .d || bodyEq b1 tb) = true ∧ (bodyEq b2 .d || bodyEq b2 tb) = true ∧
      a1 < bodyLen b1 ∧ m1 < bodyLen b1 ∧ a2 < bodyLen b2 := by
    by_contra hbad
    have hcond : (!((bodyEq b1 .d || bodyEq b1 tb) && (bodyEq b2 .d || bodyEq b2 tb)) ||
        Nat.ble (bodyLen b1) a1 || Nat.ble (bodyLen b1) m1 || Nat.ble (bodyLen b2) a2) = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, natBle_true]
      by_cases h1 : (bodyEq b1 .d || bodyEq b1 tb) = true
      · by_cases h2 : (bodyEq b2 .d || bodyEq b2 tb) = true
        · by_cases ha1 : a1 < bodyLen b1
          · by_cases hm1 : m1 < bodyLen b1
            · by_cases ha2 : a2 < bodyLen b2
              · exact absurd ⟨h1, h2, ha1, hm1, ha2⟩ hbad
              · right; omega
            · left; right; omega
          · left; left; right; omega
        · left; left; left; right; cases hv : (bodyEq b2 .d || bodyEq b2 tb) <;> simp_all
      · left; left; left; left; cases hv : (bodyEq b1 .d || bodyEq b1 tb) <;> simp_all
    rw [hcond] at hres0; simp at hres0
  have hcond_f : (!((bodyEq b1 .d || bodyEq b1 tb) && (bodyEq b2 .d || bodyEq b2 tb)) ||
      Nat.ble (bodyLen b1) a1 || Nat.ble (bodyLen b1) m1 || Nat.ble (bodyLen b2) a2) = false := by
    rw [hokB.1, hokB.2.1, natBle_false.mpr hokB.2.2.1, natBle_false.mpr hokB.2.2.2.1,
        natBle_false.mpr hokB.2.2.2.2]
    rfl
  rw [hcond_f] at hres0
  simp only [Bool.false_eq_true, ↓reduceIte] at hres0
  have hb1_eq : b1 = .d ∨ b1 = tb :=
    (Bool.or_eq_true _ _).mp hokB.1 |>.imp bodyEq_eq_true bodyEq_eq_true
  have hb2_eq : b2 = .d ∨ b2 = tb :=
    (Bool.or_eq_true _ _).mp hokB.2.1 |>.imp bodyEq_eq_true bodyEq_eq_true
  have ha1 := hokB.2.2.1; have hm1 := hokB.2.2.2.1; have ha2 := hokB.2.2.2.2
  set idx1 := (a1 + m1) % bodyLen b1
  have hidx1 : idx1 < bodyLen b1 := Nat.mod_lt _ (bodyLen_pos b1)
  have hrun_pos : ∀ t : ℂ, ‖t‖ ≤ 3 / 8 →
      ∀ j : Fin m1, 0 < cross2 (farPosePt t b1 ((a1 + j.1) % bodyLen b1))
        (farPosePt t b1 ((a1 + j.1 + 1) % bodyLen b1)) := by
    intro t ht_n j
    have hmod : (a1 + j.1 + 1) % bodyLen b1 = ((a1 + j.1) % bodyLen b1 + 1) % bodyLen b1 :=
      (Nat.mod_add_mod (a1 + j.1) (bodyLen b1) 1).symm
    rw [hmod]
    cases b1 with
    | d => exact bodyPt_step_cross2_pos .d (Nat.mod_lt _ (bodyLen_pos .d))
    | b3 | b5 | b7 =>
      simpa [farPosePt, unitVec_zero] using reuleaux_step_pos_all_t (by intro h; cases h) ht_n 0
        (Nat.mod_lt _ (bodyLen_pos _))
  set st1 := if Nat.beq m1 0 then (true, acc.crossings, acc.area, acc.gx, acc.gy)
    else
      let arA := Nat.add acc.area (prefDiff b1 a1 m1)
      match b1 with
      | .d =>
        let crA := if Nat.ble (bodyLen b1) (Nat.add a1 m1) then Nat.add acc.crossings 1 else acc.crossings
        (true, crA, arA, acc.gx, acc.gy)
      | _ =>
        let endIdx := Nat.mod (Nat.add a1 m1) (bodyLen b1)
        let ps := bodyGet b1 a1
        let pe := bodyGet b1 endIdx
        let xs := sAdd (sPos cx) ps.qx
        let ys := sAdd (sPos cy) ps.qy
        let xe := sAdd (sPos cx) pe.qx
        let ye := sAdd (sPos cy) pe.qy
        if !(sPosGt (sCross xs ys xe ye) 0) then (false, 0, 0, 0, 0)
        else
          let crA := if !(hpInt xs ys) && hpInt xe ye then Nat.add acc.crossings 1 else acc.crossings
          let wx := sSub pe.qx ps.qx
          let wy := sSub pe.qy ps.qy
          let arB := bAddS arA (sCross (sPos cx) (sPos cy) wx wy)
          (true, crA, arB, bAddS acc.gx wy, bSubS acc.gy wx)
  set p1 := bodyGet b1 idx1; set p2 := bodyGet b2 a2
  set Xx := match b1 with | .d => p1.qx | _ => sAdd (sPos cx) p1.qx
  set Xy := match b1 with | .d => p1.qy | _ => sAdd (sPos cy) p1.qy
  set Yx := match b2 with | .d => p2.qx | _ => sAdd (sPos cx) p2.qx
  set Yy := match b2 with | .d => p2.qy | _ => sAdd (sPos cy) p2.qy
  rcases hst1_def : st1 with ⟨ok1, cr1, ar1, gx1, gy1⟩
  have hst1_ok : ok1 = true := by
    cases ok1
    · exfalso
      have hfail : checkFar2DEdge tb cx cy ht it1 it2 acc = Far2DAcc.mk false 0 0 0 0 := by
        conv_lhs =>
          unfold checkFar2DEdge
          simp only [hacc_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hup1, hup2, hcond_f]
        have hstep : ∀ x : Bool × Nat × Nat × Nat × Nat, x = (false, cr1, ar1, gx1, gy1) →
            (if (!x.1) = true then Far2DAcc.mk false 0 0 0 0 else
              let cr2 := if !(hpInt Xx Xy) && hpInt Yx Yy then Nat.add x.2.1 1 else x.2.1
              match b1, b2 with
              | .d, .d =>
                let cv := sCross Xx Xy Yx Yy
                if !(sPosGt cv 0) then ⟨false, 0, 0, 0, 0⟩
                else ⟨true, cr2, Nat.add x.2.2.1 cv.mag, x.2.2.2.1, x.2.2.2.2⟩
              | .d, _ =>
                let cv := sCross Xx Xy Yx Yy
                let rad := Nat.mul (normUb Xx.mag Xy.mag) ht
                if !(sPosGt cv rad) then ⟨false, 0, 0, 0, 0⟩
                else ⟨true, cr2, Nat.add x.2.2.1 cv.mag, bSubS x.2.2.2.1 Xy, bAddS x.2.2.2.2 Xx⟩
              | _, .d =>
                let cv := sCross Xx Xy Yx Yy
                let rad := Nat.mul (normUb Yx.mag Yy.mag) ht
                if !(sPosGt cv rad) then ⟨false, 0, 0, 0, 0⟩
                else ⟨true, cr2, Nat.add x.2.2.1 cv.mag, bAddS x.2.2.2.1 Yy, bSubS x.2.2.2.2 Yx⟩
              | _, _ =>
                let wx := sSub p2.qx p1.qx
                let wy := sSub p2.qy p1.qy
                let cv := sAdd (sCross p1.qx p1.qy p2.qx p2.qy) (sCross (sPos cx) (sPos cy) wx wy)
                let rad := Nat.mul (normUb wx.mag wy.mag) ht
                if !(sPosGt cv rad) then ⟨false, 0, 0, 0, 0⟩
                else ⟨true, cr2, Nat.add x.2.2.1 cv.mag, bAddS x.2.2.2.1 wy, bSubS x.2.2.2.2 wx⟩) =
            Far2DAcc.mk false 0 0 0 0 := by
          intro x hx; rw [hx]; rfl
        cases b1 <;> cases b2 <;> exact hstep st1 hst1_def
      rw [hfail] at hres; cases hres
    · rfl
  subst hst1_ok
  have hst1_props :
      (∑ j : Fin m1, stepAngle (farPosePt c b1 ((a1 + j.1) % bodyLen b1))
          (farPosePt c b1 ((a1 + j.1 + 1) % bodyLen b1))) =
        angle02pi (farPosePt c b1 idx1) - angle02pi (farPosePt c b1 a1) +
          2 * Real.pi * ((cr1 - acc.crossings : Nat) : ℝ) ∧
      acc.crossings ≤ cr1 ∧
      (∀ t : ℂ,
        (∑ j : Fin m1, cross2 (farPosePt t b1 ((a1 + j.1) % bodyLen b1))
            (farPosePt t b1 ((a1 + j.1 + 1) % bodyLen b1))) =
          ((((ar1 : ℤ) - (acc.area : ℤ) : ℤ) : ℝ) / (S_INT : ℝ) ^ 2) +
          ((((gx1 : ℤ) - (acc.gx : ℤ) : ℤ) : ℝ) / (S_INT : ℝ)) * (t.re - c.re) +
          ((((gy1 : ℤ) - (acc.gy : ℤ) : ℤ) : ℝ) / (S_INT : ℝ)) * (t.im - c.im)) ∧
      (|(ar1 : ℤ) - (acc.area : ℤ)| ≤ 7 * 10 ^ 14 ∧
       |(gx1 : ℤ) - (acc.gx : ℤ)| ≤ 3 * 10 ^ 6 ∧
       |(gy1 : ℤ) - (acc.gy : ℤ)| ≤ 3 * 10 ^ 6) := by
    have hcr1 : cr1 = st1.2.1 := by rw [hst1_def]
    have har1 : ar1 = st1.2.2.1 := by rw [hst1_def]
    have hgx1 : gx1 = st1.2.2.2.1 := by rw [hst1_def]
    have hgy1 : gy1 = st1.2.2.2.2 := by rw [hst1_def]
    have hst1_1 : st1.1 = true := by rw [hst1_def]
    rw [hcr1, har1, hgx1, hgy1]
    by_cases hm0 : m1 = 0
    · subst hm0
      have hbeq : Nat.beq 0 0 = true := rfl
      simp only [st1, hbeq, ↓reduceIte, idx1, add_zero, Nat.mod_eq_of_lt ha1,
                 Finset.univ_eq_empty, Finset.sum_empty, sub_self, Nat.sub_self, Nat.cast_zero,
                 mul_zero, zero_add, Int.cast_zero, zero_div, abs_zero]
      exact ⟨trivial, le_refl _, fun _ => by ring, by norm_num, by norm_num, by norm_num⟩
    · have hm_pos : 0 < m1 := Nat.pos_of_ne_zero hm0
      have hbeq : Nat.beq m1 0 = false := natBeq_false.mpr hm0
      by_cases hb1d : b1 = .d
      · subst hb1d
        have hpref_bnd := prefDiff_le_bound .d ha1 hm1
        simp only [st1, hbeq, Bool.false_eq_true, ↓reduceIte, natAdd_eq]
        refine ⟨?_, ?_, ?_, ?_, by simp, by simp⟩
        · have hdisk := disk_run_stepAngle ha1 hm1
          simp only [farPosePt, idx1, bodyLen]
          rw [hdisk]
          by_cases hw : lenD ≤ a1 + m1
          · have hbt : Nat.ble lenD (a1 + m1) = true := natBle_true.mpr hw
            simp only [hbt, ↓reduceIte, hw, Nat.add_sub_cancel_left, Nat.cast_one, mul_one]
          · have hbf : Nat.ble lenD (a1 + m1) = false := natBle_false.mpr (by omega)
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, hw, Nat.sub_self, Nat.cast_zero, mul_zero]
        · by_cases hw : lenD ≤ a1 + m1
          · have hbt : Nat.ble lenD (a1 + m1) = true := natBle_true.mpr hw
            simp only [bodyLen, hbt, ↓reduceIte]; omega
          · have hbf : Nat.ble lenD (a1 + m1) = false := natBle_false.mpr (by omega)
            simp only [bodyLen, hbf, Bool.false_eq_true, ↓reduceIte]; omega
        · intro t
          simp only [farPosePt, sub_self, Int.cast_zero, zero_div, zero_mul, add_zero]
          rw [← prefDiff_eq_sum_cross2 .d ha1 hm1]
          congr 1; push_cast; ring
        · have hsub : ((acc.area + prefDiff .d a1 m1 : Nat) : ℤ) - (acc.area : ℤ) = (prefDiff .d a1 m1 : ℤ) := by omega
          rw [hsub, abs_of_nonneg (by omega)]; omega
      · have hcr_gt : let ps := bodyGet b1 a1; let pe := bodyGet b1 idx1
            sPosGt (sCross (sAdd (sPos cx) ps.qx) (sAdd (sPos cy) ps.qy)
              (sAdd (sPos cx) pe.qx) (sAdd (sPos cy) pe.qy)) 0 = true := by
          cases hv : sPosGt (sCross (sAdd (sPos cx) (bodyGet b1 a1).qx) (sAdd (sPos cy) (bodyGet b1 a1).qy)
              (sAdd (sPos cx) (bodyGet b1 idx1).qx) (sAdd (sPos cy) (bodyGet b1 idx1).qy)) 0
          · exfalso
            cases b1
            · exact absurd rfl hb1d
            all_goals
              simp only [st1, hbeq, Bool.false_eq_true, ↓reduceIte, natAdd_eq, natMod_eq,
                         show (a1 + m1) % bodyLen _ = idx1 from rfl, hv, Bool.not_false] at hst1_1
          · exact hv
        have hst1_eq : st1 =
            (let ps := bodyGet b1 a1; let pe := bodyGet b1 idx1
             let xs := sAdd (sPos cx) ps.qx; let ys := sAdd (sPos cy) ps.qy
             let xe := sAdd (sPos cx) pe.qx; let ye := sAdd (sPos cy) pe.qy
             let wx := sSub pe.qx ps.qx; let wy := sSub pe.qy ps.qy
             (true,
              if !(hpInt xs ys) && hpInt xe ye then acc.crossings + 1 else acc.crossings,
              bAddS (acc.area + prefDiff b1 a1 m1) (sCross (sPos cx) (sPos cy) wx wy),
              bAddS acc.gx wy, bSubS acc.gy wx)) := by
          cases b1
          · exact absurd rfl hb1d
          all_goals
            dsimp only [idx1] at hcr_gt
            simp only [st1, hbeq, Bool.false_eq_true, ↓reduceIte, natAdd_eq, natMod_eq, hcr_gt, Bool.not_true]
            rfl
        rw [hst1_eq]
        exact far_stage1_nondisk hb1d hcx hcy ha1 hm_pos hm1 hacc_a hacc_gx hacc_gy hcr_gt
  have hgx1_lo : (ACC_BIAS / 4 : ℤ) ≤ (gx1 : ℤ) := by have := (abs_le.mp hst1_props.2.2.2.2.1).1; omega
  have hgy1_lo : (ACC_BIAS / 4 : ℤ) ≤ (gy1 : ℤ) := by have := (abs_le.mp hst1_props.2.2.2.2.2).1; omega
  have hstage2_eq : checkFar2DEdge tb cx cy ht it1 it2 acc =
      let cr2 := if !(hpInt Xx Xy) && hpInt Yx Yy then Nat.add cr1 1 else cr1
      match b1, b2 with
      | .d, .d =>
        let cv := sCross Xx Xy Yx Yy
        if !(sPosGt cv 0) then ⟨false, 0, 0, 0, 0⟩
        else ⟨true, cr2, Nat.add ar1 cv.mag, gx1, gy1⟩
      | .d, _ =>
        let cv := sCross Xx Xy Yx Yy
        let rad := Nat.mul (normUb Xx.mag Xy.mag) ht
        if !(sPosGt cv rad) then ⟨false, 0, 0, 0, 0⟩
        else ⟨true, cr2, Nat.add ar1 cv.mag, bSubS gx1 Xy, bAddS gy1 Xx⟩
      | _, .d =>
        let cv := sCross Xx Xy Yx Yy
        let rad := Nat.mul (normUb Yx.mag Yy.mag) ht
        if !(sPosGt cv rad) then ⟨false, 0, 0, 0, 0⟩
        else ⟨true, cr2, Nat.add ar1 cv.mag, bAddS gx1 Yy, bSubS gy1 Yx⟩
      | _, _ =>
        let wx := sSub p2.qx p1.qx
        let wy := sSub p2.qy p1.qy
        let cv := sAdd (sCross p1.qx p1.qy p2.qx p2.qy) (sCross (sPos cx) (sPos cy) wx wy)
        let rad := Nat.mul (normUb wx.mag wy.mag) ht
        if !(sPosGt cv rad) then ⟨false, 0, 0, 0, 0⟩
        else ⟨true, cr2, Nat.add ar1 cv.mag, bAddS gx1 wy, bSubS gy1 wx⟩ := by
    conv_lhs =>
      unfold checkFar2DEdge
      simp only [hacc_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hup1, hup2, hcond_f]
    have hstep : ∀ x : Bool × Nat × Nat × Nat × Nat, x = (true, cr1, ar1, gx1, gy1) →
        (if (!x.1) = true then Far2DAcc.mk false 0 0 0 0 else
          let cr2 := if !(hpInt Xx Xy) && hpInt Yx Yy then Nat.add x.2.1 1 else x.2.1
          match b1, b2 with
          | .d, .d =>
            let cv := sCross Xx Xy Yx Yy
            if !(sPosGt cv 0) then ⟨false, 0, 0, 0, 0⟩
            else ⟨true, cr2, Nat.add x.2.2.1 cv.mag, x.2.2.2.1, x.2.2.2.2⟩
          | .d, _ =>
            let cv := sCross Xx Xy Yx Yy
            let rad := Nat.mul (normUb Xx.mag Xy.mag) ht
            if !(sPosGt cv rad) then ⟨false, 0, 0, 0, 0⟩
            else ⟨true, cr2, Nat.add x.2.2.1 cv.mag, bSubS x.2.2.2.1 Xy, bAddS x.2.2.2.2 Xx⟩
          | _, .d =>
            let cv := sCross Xx Xy Yx Yy
            let rad := Nat.mul (normUb Yx.mag Yy.mag) ht
            if !(sPosGt cv rad) then ⟨false, 0, 0, 0, 0⟩
            else ⟨true, cr2, Nat.add x.2.2.1 cv.mag, bAddS x.2.2.2.1 Yy, bSubS x.2.2.2.2 Yx⟩
          | _, _ =>
            let wx := sSub p2.qx p1.qx
            let wy := sSub p2.qy p1.qy
            let cv := sAdd (sCross p1.qx p1.qy p2.qx p2.qy) (sCross (sPos cx) (sPos cy) wx wy)
            let rad := Nat.mul (normUb wx.mag wy.mag) ht
            if !(sPosGt cv rad) then ⟨false, 0, 0, 0, 0⟩
            else ⟨true, cr2, Nat.add x.2.2.1 cv.mag, bAddS x.2.2.2.1 wy, bSubS x.2.2.2.2 wx⟩) =
        (let cr2 := if !(hpInt Xx Xy) && hpInt Yx Yy then Nat.add cr1 1 else cr1
         match b1, b2 with
         | .d, .d =>
           let cv := sCross Xx Xy Yx Yy
           if !(sPosGt cv 0) then Far2DAcc.mk false 0 0 0 0
           else ⟨true, cr2, Nat.add ar1 cv.mag, gx1, gy1⟩
         | .d, _ =>
           let cv := sCross Xx Xy Yx Yy
           let rad := Nat.mul (normUb Xx.mag Xy.mag) ht
           if !(sPosGt cv rad) then ⟨false, 0, 0, 0, 0⟩
           else ⟨true, cr2, Nat.add ar1 cv.mag, bSubS gx1 Xy, bAddS gy1 Xx⟩
         | _, .d =>
           let cv := sCross Xx Xy Yx Yy
           let rad := Nat.mul (normUb Yx.mag Yy.mag) ht
           if !(sPosGt cv rad) then ⟨false, 0, 0, 0, 0⟩
           else ⟨true, cr2, Nat.add ar1 cv.mag, bAddS gx1 Yy, bSubS gy1 Yx⟩
         | _, _ =>
           let wx := sSub p2.qx p1.qx
           let wy := sSub p2.qy p1.qy
           let cv := sAdd (sCross p1.qx p1.qy p2.qx p2.qy) (sCross (sPos cx) (sPos cy) wx wy)
           let rad := Nat.mul (normUb wx.mag wy.mag) ht
           if !(sPosGt cv rad) then ⟨false, 0, 0, 0, 0⟩
           else ⟨true, cr2, Nat.add ar1 cv.mag, bAddS gx1 wy, bSubS gy1 wx⟩) := by
      intro x hx; rw [hx]; rfl
    cases b1 <;> cases b2 <;> exact hstep st1 hst1_def
  have hbridge :
      let res := checkFar2DEdge tb cx cy ht it1 it2 acc
      (∀ t : ℂ, ‖t - c‖ ≤ (ht : ℝ) / (S_INT : ℝ) →
        0 < cross2 (farPosePt t b1 idx1) (farPosePt t b2 a2)) ∧
      (stepAngle (farPosePt c b1 idx1) (farPosePt c b2 a2) =
        angle02pi (farPosePt c b2 a2) - angle02pi (farPosePt c b1 idx1) +
        2 * Real.pi * ((res.crossings - cr1 : Nat) : ℝ) ∧ cr1 ≤ res.crossings) ∧
      (∀ t : ℂ, cross2 (farPosePt t b1 idx1) (farPosePt t b2 a2) =
        ((((res.area : ℤ) - (ar1 : ℤ) : ℤ) : ℝ) / (S_INT : ℝ) ^ 2) +
        ((((res.gx : ℤ) - (gx1 : ℤ) : ℤ) : ℝ) / (S_INT : ℝ)) * (t.re - c.re) +
        ((((res.gy : ℤ) - (gy1 : ℤ) : ℤ) : ℝ) / (S_INT : ℝ)) * (t.im - c.im)) ∧
      (|(res.area : ℤ) - (ar1 : ℤ)| ≤ 10 ^ 14 ∧
       |(res.gx : ℤ) - (gx1 : ℤ)| ≤ 5 * 10 ^ 6 ∧
       |(res.gy : ℤ) - (gy1 : ℤ)| ≤ 5 * 10 ^ 6) := by
    rw [hstage2_eq]; rw [hstage2_eq] at hres
    cases b1 with
    | d =>
      cases b2 with
      | d =>
        simp only at hres ⊢
        have hgt : sPosGt (sCross Xx Xy Yx Yy) 0 = true := by
          cases hv : sPosGt (sCross Xx Xy Yx Yy) 0
          · exfalso; rw [hv] at hres; change false = true at hres; cases hres
          · rfl
        simp only [hgt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, natAdd_eq]
        obtain ⟨hmag, _⟩ := SInt.sPosGt_mag hgt
        have hXc := far_re_im cx cy .d idx1
        have hYc := far_re_im cx cy .d a2
        have hcr2_eq : cross2 (farPosePt c .d idx1) (farPosePt c .d a2) =
            (sCross Xx Xy Yx Yy).toReal / (S_INT : ℝ) ^ 2 := by
          rw [hXc, hYc]; unfold cross2; rw [SInt.toReal_sCross]; ring
        have hpos_c : 0 < cross2 (farPosePt c .d idx1) (farPosePt c .d a2) := by
          rw [hcr2_eq]; have := SInt.sPosGt_real hgt; positivity
        have hp1_b := bodyPt_coords_le_S .d hidx1; have hp2_b := bodyPt_coords_le_S .d ha2
        have hcv_bnd : (sCross Xx Xy Yx Yy).mag ≤ 2 * S2_INT := by
          apply sint_mag_le_of_abs
          have h1 : (sCross Xx Xy Yx Yy).toInt = Xx.toInt * Yy.toInt - Xy.toInt * Yx.toInt := SInt.toInt_sCross _ _ _ _
          have hXx : |Xx.toInt| ≤ (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hp1_b.1
          have hXy : |Xy.toInt| ≤ (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hp1_b.2
          have hYx : |Yx.toInt| ≤ (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hp2_b.1
          have hYy : |Yy.toInt| ≤ (S_INT : ℤ) := by rw [sint_abs_toInt]; exact_mod_cast hp2_b.2
          have h2 := int_abs_mul_le hXx hYy
          have h3 := int_abs_mul_le hXy hYx
          have h4 := int_abs_sub_le h2 h3
          have hS2 : (S_INT : ℤ) * (S_INT : ℤ) = (S2_INT : ℤ) := by rw [hS_val, hS2_val]; norm_num
          rw [h1]; push_cast; omega
        refine ⟨fun _ _ => hpos_c, far_cr_step hXc hYc hpos_c, fun t => ?_, ?_, by simp, by simp⟩
        · simp only [farPosePt, sub_self, Int.cast_zero, zero_div, zero_mul, add_zero]
          have heq : ((((ar1 + (sCross Xx Xy Yx Yy).mag : Nat) : ℤ) - (ar1 : ℤ) : ℤ) : ℝ) =
              (sCross Xx Xy Yx Yy).toReal := by unfold SInt.toReal; rw [hmag]; push_cast; ring
          rw [heq]; exact hcr2_eq
        · have hsub : ((ar1 + (sCross Xx Xy Yx Yy).mag : Nat) : ℤ) - (ar1 : ℤ) = ((sCross Xx Xy Yx Yy).mag : ℤ) := by omega
          rw [hsub, abs_of_nonneg (by omega)]; omega
      | b3 | b5 | b7 =>
        simp only at hres ⊢
        have hgt : sPosGt (sCross Xx Xy Yx Yy) (Nat.mul (normUb Xx.mag Xy.mag) ht) = true := by
          cases hv : sPosGt (sCross Xx Xy Yx Yy) (Nat.mul (normUb Xx.mag Xy.mag) ht)
          · exfalso; rw [hv] at hres; change false = true at hres; cases hres
          · rfl
        simp only [hgt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, natAdd_eq]
        exact far_bridge_db (by intro h; cases h) hcx hcy hidx1 ha2 hgx1_lo hgy1_lo hgt
    | b3 | b5 | b7 =>
      cases b2 with
      | d =>
        simp only at hres ⊢
        have hgt : sPosGt (sCross Xx Xy Yx Yy) (Nat.mul (normUb Yx.mag Yy.mag) ht) = true := by
          cases hv : sPosGt (sCross Xx Xy Yx Yy) (Nat.mul (normUb Yx.mag Yy.mag) ht)
          · exfalso; rw [hv] at hres; change false = true at hres; cases hres
          · rfl
        simp only [hgt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, natAdd_eq]
        exact far_bridge_bd (by intro h; cases h) hcx hcy hidx1 ha2 hgx1_lo hgy1_lo hgt
      | b3 | b5 | b7 =>
        simp only at hres ⊢
        have hgt : let wx := sSub p2.qx p1.qx; let wy := sSub p2.qy p1.qy
            sPosGt (sAdd (sCross p1.qx p1.qy p2.qx p2.qy) (sCross (sPos cx) (sPos cy) wx wy))
              (Nat.mul (normUb wx.mag wy.mag) ht) = true := by
          cases hv : sPosGt (sAdd (sCross p1.qx p1.qy p2.qx p2.qy)
              (sCross (sPos cx) (sPos cy) (sSub p2.qx p1.qx) (sSub p2.qy p1.qy)))
              (Nat.mul (normUb (sSub p2.qx p1.qx).mag (sSub p2.qy p1.qy).mag) ht)
          · exfalso; rw [hv] at hres; change false = true at hres; cases hres
          · exact hv
        simp only [hgt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, natAdd_eq]
        exact far_bridge_bb (by intro h; cases h) (by intro h; cases h) hcx hcy hidx1 ha2 hgx1_lo hgy1_lo hgt
  refine ⟨⟨hb1_eq, hb2_eq, ha1, hm1, ha2⟩, ?_, ?_, ?_, ?_⟩
  · intro t ht_n htc
    unfold itemEdgeAll
    rw [hup1, hup2]; dsimp only
    rw [Nat.mod_eq_of_lt ha2]
    exact ⟨hrun_pos t ht_n, hbridge.1 t htc⟩
  · unfold itemEdgeSum
    rw [hup1, hup2]; dsimp only
    rw [Nat.mod_eq_of_lt ha2]
    have hcr_le : acc.crossings ≤ (checkFar2DEdge tb cx cy ht it1 it2 acc).crossings :=
      le_trans hst1_props.2.1 hbridge.2.1.2
    refine ⟨?_, hcr_le⟩
    rw [hst1_props.1, hbridge.2.1.1]
    have hsub_cast : (((checkFar2DEdge tb cx cy ht it1 it2 acc).crossings - acc.crossings : Nat) : ℝ) =
        ((cr1 - acc.crossings : Nat) : ℝ) +
        (((checkFar2DEdge tb cx cy ht it1 it2 acc).crossings - cr1 : Nat) : ℝ) := by
      have h1 : (checkFar2DEdge tb cx cy ht it1 it2 acc).crossings - acc.crossings =
          (cr1 - acc.crossings) + ((checkFar2DEdge tb cx cy ht it1 it2 acc).crossings - cr1) := by
        have := hst1_props.2.1; have := hbridge.2.1.2; omega
      rw [h1, Nat.cast_add]
    rw [hsub_cast]; ring
  · intro t
    unfold itemEdgeSum
    rw [hup1, hup2]; dsimp only
    rw [Nat.mod_eq_of_lt ha2]
    rw [hst1_props.2.2.1 t, hbridge.2.2.1 t]
    push_cast; ring
  · have ha_1 := hst1_props.2.2.2.1
    have hgx_1 := hst1_props.2.2.2.2.1
    have hgy_1 := hst1_props.2.2.2.2.2
    have ha_2 := hbridge.2.2.2.1
    have hgx_2 := hbridge.2.2.2.2.1
    have hgy_2 := hbridge.2.2.2.2.2
    have tri : ∀ x y z : ℤ, |x - z| ≤ |x - y| + |y - z| := fun x y z => by
      have : x - z = (x - y) + (y - z) := by ring
      rw [this]; exact abs_add_le _ _
    exact ⟨le_trans (tri _ (ar1 : ℤ) _) (by omega), le_trans (tri _ (gx1 : ℤ) _) (by omega),
           le_trans (tri _ (gy1 : ℤ) _) (by omega)⟩

private lemma checkFar2DEdge_ok_imp {tb : BodyId} {cx cy ht it1 it2 : Nat} {acc : Far2DAcc}
    (h : (checkFar2DEdge tb cx cy ht it1 it2 acc).ok = true) : acc.ok = true := by
  cases hv : acc.ok
  · exfalso; simp [checkFar2DEdge, hv] at h
  · rfl

private lemma checkFar2DLoop_ok_imp {tb : BodyId} {cx cy ht first : Nat} {acc : Far2DAcc} :
    ∀ items : List Nat, (checkFar2DLoop tb cx cy ht first acc items).ok = true → acc.ok = true
  | [], h => h
  | [_last], h => checkFar2DEdge_ok_imp h
  | _a :: b :: rest, h => checkFar2DEdge_ok_imp (checkFar2DLoop_ok_imp (b :: rest) h)

/-- Loop-level soundness invariant for `checkFar2DLoop` (by induction on `items`). -/
private lemma checkFar2DLoop_sound {tb : BodyId}
    {cx cy ht first : Nat} (hcx : cx ≤ S_INT / 4) (hcy : cy ≤ S_INT / 4) :
    ∀ (items : List Nat) (acc : Far2DAcc) (hne : items ≠ []),
      items.length ≤ 64 →
      acc.ok = true →
      |(acc.area : ℤ) - (ACC_BIAS : ℤ)| ≤ ((64 - items.length : Nat) : ℤ) * 10 ^ 15 →
      |(acc.gx : ℤ) - (ACC_BIAS : ℤ)| ≤ ((64 - items.length : Nat) : ℤ) * 10 ^ 7 →
      |(acc.gy : ℤ) - (ACC_BIAS : ℤ)| ≤ ((64 - items.length : Nat) : ℤ) * 10 ^ 7 →
      (checkFar2DLoop tb cx cy ht first acc items).ok = true →
      let res := checkFar2DLoop tb cx cy ht first acc items
      let c : ℂ := ⟨(cx : ℝ) / (S_INT : ℝ), (cy : ℝ) / (S_INT : ℝ)⟩
      let (bf, af, _) := unpackItem first
      let (bh, ah, _) := unpackItem (items.head hne)
      (∀ it ∈ items, let (b, a, m) := unpackItem it; (b = .d ∨ b = tb) ∧ a < bodyLen b ∧ m < bodyLen b) ∧
      (∀ t : ℂ, ‖t‖ ≤ 3 / 8 → ‖t - c‖ ≤ (ht : ℝ) / (S_INT : ℝ) →
        cyclicItemAll (fun u v => 0 < cross2 u v) (farPosePt t) first items) ∧
      (cyclicItemSum stepAngle (farPosePt c) first items =
        angle02pi (farPosePt c bf af) - angle02pi (farPosePt c bh ah) +
          2 * Real.pi * ((res.crossings - acc.crossings : Nat) : ℝ) ∧
        acc.crossings ≤ res.crossings) ∧
      (∀ t : ℂ,
        cyclicItemSum cross2 (farPosePt t) first items =
          ((((res.area : ℤ) - (acc.area : ℤ) : ℤ) : ℝ) / (S_INT : ℝ) ^ 2) +
          ((((res.gx : ℤ) - (acc.gx : ℤ) : ℤ) : ℝ) / (S_INT : ℝ)) * (t.re - c.re) +
          ((((res.gy : ℤ) - (acc.gy : ℤ) : ℤ) : ℝ) / (S_INT : ℝ)) * (t.im - c.im)) := by
  have hbias_val : ACC_BIAS = 1000000000000000000000000 := rfl
  intro items
  induction items with
  | nil => intro _ hne; exact absurd rfl hne
  | cons x xs ih =>
    intro acc hne hlen hacc_ok hda hdgx hdgy hres
    have hda_bnd : (ACC_BIAS / 2 : ℤ) ≤ (acc.area : ℤ) ∧ (acc.area : ℤ) ≤ (3 * ACC_BIAS / 2 : ℤ) := by
      have h1 := abs_le.mp hda; have : ((64 - (x :: xs).length : Nat) : ℤ) ≤ 64 := by omega
      constructor <;> omega
    have hdgx_bnd : (ACC_BIAS / 2 : ℤ) ≤ (acc.gx : ℤ) ∧ (acc.gx : ℤ) ≤ (3 * ACC_BIAS / 2 : ℤ) := by
      have h1 := abs_le.mp hdgx; have : ((64 - (x :: xs).length : Nat) : ℤ) ≤ 64 := by omega
      constructor <;> omega
    have hdgy_bnd : (ACC_BIAS / 2 : ℤ) ≤ (acc.gy : ℤ) ∧ (acc.gy : ℤ) ≤ (3 * ACC_BIAS / 2 : ℤ) := by
      have h1 := abs_le.mp hdgy; have : ((64 - (x :: xs).length : Nat) : ℤ) ≤ 64 := by omega
      constructor <;> omega
    cases xs with
    | nil =>
      simp only [checkFar2DLoop] at hres ⊢
      have h1 := checkFar2DEdge_sound hcx hcy hacc_ok hda_bnd hdgx_bnd hdgy_bnd hres
      rcases hup_x : unpackItem x with ⟨bx, ax, mx⟩
      rcases hup_f : unpackItem first with ⟨bf, af, mf⟩
      simp only [hup_x, hup_f] at h1
      refine ⟨?_, h1.2.1, ?_, h1.2.2.2.1⟩
      · intro it hit
        simp only [List.mem_singleton] at hit; subst hit
        rw [hup_x]; exact ⟨h1.1.1, h1.1.2.2.1, h1.1.2.2.2.1⟩
      · simpa [cyclicItemSum, List.head_cons, hup_x, hup_f] using h1.2.2.1
    | cons y ys =>
      simp only [checkFar2DLoop] at hres ⊢
      set acc1 := checkFar2DEdge tb cx cy ht x y acc
      have hacc1_ok : acc1.ok = true := checkFar2DLoop_ok_imp (y :: ys) hres
      have h1 := checkFar2DEdge_sound hcx hcy hacc_ok hda_bnd hdgx_bnd hdgy_bnd hacc1_ok
      have tri : ∀ u v w : ℤ, |u - w| ≤ |u - v| + |v - w| := fun u v w => by
        have : u - w = (u - v) + (v - w) := by ring
        rw [this]; exact abs_add_le _ _
      have hlen_tail : (y :: ys).length ≤ 64 := by simp only [List.length_cons] at hlen ⊢; omega
      have hstep_len : ((64 - (x :: y :: ys).length : Nat) : ℤ) + 1 = ((64 - (y :: ys).length : Nat) : ℤ) := by
        simp only [List.length_cons] at hlen ⊢; omega
      have h2 := ih acc1 (List.cons_ne_nil y ys) hlen_tail hacc1_ok
        (le_trans (tri _ acc.area _) (by have := h1.2.2.2.2.1; nlinarith only [this, hda, hstep_len]))
        (le_trans (tri _ acc.gx _) (by have := h1.2.2.2.2.2.1; nlinarith only [this, hdgx, hstep_len]))
        (le_trans (tri _ acc.gy _) (by have := h1.2.2.2.2.2.2; nlinarith only [this, hdgy, hstep_len]))
        hres
      rcases hup_x : unpackItem x with ⟨bx, ax, mx⟩
      rcases hup_y : unpackItem y with ⟨by_, ay, my⟩
      rcases hup_f : unpackItem first with ⟨bf, af, mf⟩
      simp only [hup_x, hup_y] at h1
      simp only [hup_y, hup_f, List.head_cons] at h2
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro it hit
        rcases List.mem_cons.mp hit with rfl | hmem_tail
        · rw [hup_x]; exact ⟨h1.1.1, h1.1.2.2.1, h1.1.2.2.2.1⟩
        · exact h2.1 it hmem_tail
      · intro t ht_n htc
        exact ⟨h1.2.1 t ht_n htc, h2.2.1 t ht_n htc⟩
      · simp only [cyclicItemSum, List.head_cons, hup_x]
        have h1_cr : acc.crossings ≤ acc1.crossings := h1.2.2.1.2
        have hcr_le : acc.crossings ≤ (checkFar2DLoop tb cx cy ht first acc1 (y :: ys)).crossings :=
          le_trans h1_cr h2.2.2.1.2
        refine ⟨?_, hcr_le⟩
        rw [h1.2.2.1.1, h2.2.2.1.1]
        have hsub_cast : (((checkFar2DLoop tb cx cy ht first acc1 (y :: ys)).crossings - acc.crossings : Nat) : ℝ) =
            ((acc1.crossings - acc.crossings : Nat) : ℝ) +
            (((checkFar2DLoop tb cx cy ht first acc1 (y :: ys)).crossings - acc1.crossings : Nat) : ℝ) := by
          have : (checkFar2DLoop tb cx cy ht first acc1 (y :: ys)).crossings - acc.crossings =
              (acc1.crossings - acc.crossings) +
              ((checkFar2DLoop tb cx cy ht first acc1 (y :: ys)).crossings - acc1.crossings) := by
            have := h2.2.2.1.2; omega
          rw [this, Nat.cast_add]
        rw [hsub_cast]; ring
      · intro t
        simp only [cyclicItemSum]
        rw [h1.2.2.2.1 t, h2.2.2.2 t]
        push_cast; ring

/-- Soundness of the exact 2D linear radial-cutoff tree checker `checkFar2DTree`. -/
theorem checkFar2DTree_sound {tb : BodyId} (htb : tb ≠ .d) {n : ℕ}
    (hbody : ∀ i < bodyLen tb, bodyPt tb i ∈ reuleaux n)
    {rmin rmax tanNum tanDen : Nat} (htanDen : 0 < tanDen)
    {K : Set Plane} (hK : Convex ℝ K) (hD : disk ⊆ K)
    {t : ℂ} (hB : (fun z => t + z) '' reuleaux n ⊆ K)
    (hrmin : (rmin : ℝ) / (S_INT : ℝ) ≤ ‖t‖)
    (hrmax : ‖t‖ ≤ (rmax : ℝ) / (S_INT : ℝ))
    (htan : t.im ≤ ((tanNum : ℝ) / (tanDen : ℝ)) * t.re) :
    ∀ (x0 x1 y0 y1 : Nat) (tr : Far2DTree),
      x0 ≤ x1 → x1 ≤ S_INT / 4 → y0 ≤ y1 → y1 ≤ S_INT / 4 →
      (x0 : ℝ) / (S_INT : ℝ) ≤ t.re → t.re ≤ (x1 : ℝ) / (S_INT : ℝ) →
      (y0 : ℝ) / (S_INT : ℝ) ≤ t.im → t.im ≤ (y1 : ℝ) / (S_INT : ℝ) →
      checkFar2DTree tb rmin rmax tanNum tanDen x0 x1 y0 y1 tr = true →
      ENNReal.ofReal ((167101 : ℝ) / 200000) ≤ volume K := by
  have hS_pos : (0 : ℝ) < (S_INT : ℝ) := by unfold S_INT; norm_num
  have hS_val : S_INT = 1048576 := rfl
  intro x0 x1 y0 y1 tr
  induction tr generalizing x0 x1 y0 y1 with
  | leaf k items =>
    intro hx01 hx1 hy01 hy1 htx0 htx1 hty0 hty1 hchk
    cases k with
    | belowMin =>
      exfalso
      simp only [checkFar2DTree, natAdd_eq, natMul_eq, natBle_true] at hchk
      have h1 : ((x1 : ℝ) ^ 2 + (y1 : ℝ) ^ 2) < (rmin : ℝ) ^ 2 := by
        have h' : ((x1 * x1 + y1 * y1 + 1 : Nat) : ℝ) ≤ ((rmin * rmin : Nat) : ℝ) := by exact_mod_cast hchk
        push_cast at h'; linarith
      have htx_nn : 0 ≤ t.re := le_trans (by positivity) htx0
      have hty_nn : 0 ≤ t.im := le_trans (by positivity) hty0
      have hsq : ‖t‖ ^ 2 ≤ ((x1 : ℝ) / (S_INT : ℝ)) ^ 2 + ((y1 : ℝ) / (S_INT : ℝ)) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
      have hr_sq : ((rmin : ℝ) / (S_INT : ℝ)) ^ 2 ≤ ‖t‖ ^ 2 := by
        have : 0 ≤ (rmin : ℝ) / (S_INT : ℝ) := by positivity
        nlinarith
      have h2 : ((x1 : ℝ) / (S_INT : ℝ)) ^ 2 + ((y1 : ℝ) / (S_INT : ℝ)) ^ 2 < ((rmin : ℝ) / (S_INT : ℝ)) ^ 2 := by
        rw [div_pow, div_pow, div_pow, ← add_div]
        exact div_lt_div_of_pos_right h1 (sq_pos_of_pos hS_pos)
      linarith
    | aboveMax =>
      exfalso
      simp only [checkFar2DTree, natAdd_eq, natMul_eq, natBle_true] at hchk
      have h1 : (rmax : ℝ) ^ 2 < (x0 : ℝ) ^ 2 + (y0 : ℝ) ^ 2 := by
        have h' : ((rmax * rmax + 1 : Nat) : ℝ) ≤ ((x0 * x0 + y0 * y0 : Nat) : ℝ) := by exact_mod_cast hchk
        push_cast at h'; linarith
      have hx0_nn : 0 ≤ (x0 : ℝ) / (S_INT : ℝ) := by positivity
      have hy0_nn : 0 ≤ (y0 : ℝ) / (S_INT : ℝ) := by positivity
      have hsq : ((x0 : ℝ) / (S_INT : ℝ)) ^ 2 + ((y0 : ℝ) / (S_INT : ℝ)) ^ 2 ≤ ‖t‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
      have hr_sq : ‖t‖ ^ 2 ≤ ((rmax : ℝ) / (S_INT : ℝ)) ^ 2 := by nlinarith [norm_nonneg t]
      have h2 : ((rmax : ℝ) / (S_INT : ℝ)) ^ 2 < ((x0 : ℝ) / (S_INT : ℝ)) ^ 2 + ((y0 : ℝ) / (S_INT : ℝ)) ^ 2 := by
        rw [div_pow, div_pow, div_pow, ← add_div]
        exact div_lt_div_of_pos_right h1 (sq_pos_of_pos hS_pos)
      linarith
    | aboveWedge =>
      exfalso
      simp only [checkFar2DTree, natAdd_eq, natMul_eq, natBle_true] at hchk
      have h1 : (x1 : ℝ) * (tanNum : ℝ) < (y0 : ℝ) * (tanDen : ℝ) := by
        have h' : ((x1 * tanNum + 1 : Nat) : ℝ) ≤ ((y0 * tanDen : Nat) : ℝ) := by exact_mod_cast hchk
        push_cast at h'; linarith
      have htd : (0 : ℝ) < (tanDen : ℝ) := by exact_mod_cast htanDen
      have h2 : (y0 : ℝ) / (S_INT : ℝ) ≤ ((tanNum : ℝ) / (tanDen : ℝ)) * ((x1 : ℝ) / (S_INT : ℝ)) := by
        have htn : (0 : ℝ) ≤ (tanNum : ℝ) / (tanDen : ℝ) := by positivity
        nlinarith
      have h3 : (y0 : ℝ) * (tanDen : ℝ) ≤ (x1 : ℝ) * (tanNum : ℝ) := by
        have h4 : (y0 : ℝ) * (tanDen : ℝ) / ((S_INT : ℝ) * (tanDen : ℝ)) ≤
            (x1 : ℝ) * (tanNum : ℝ) / ((S_INT : ℝ) * (tanDen : ℝ)) := by
          have hl : (y0 : ℝ) * (tanDen : ℝ) / ((S_INT : ℝ) * (tanDen : ℝ)) = (y0 : ℝ) / (S_INT : ℝ) := by
            field_simp [ne_of_gt hS_pos, ne_of_gt htd]
          have hr : (x1 : ℝ) * (tanNum : ℝ) / ((S_INT : ℝ) * (tanDen : ℝ)) =
              ((tanNum : ℝ) / (tanDen : ℝ)) * ((x1 : ℝ) / (S_INT : ℝ)) := by
            field_simp [ne_of_gt hS_pos, ne_of_gt htd]
          rw [hl, hr]; exact h2
        exact (div_le_div_iff_of_pos_right (mul_pos hS_pos htd)).mp h4
      linarith
    | wit =>
      unfold checkFar2DTree at hchk
      simp only [natSub_eq, natMod_eq, natAdd_eq, natDiv_eq] at hchk
      have hguards : (x1 - x0) % 2 = 0 ∧ (y1 - y0) % 2 = 0 ∧ items.length ≤ 64 := by
        by_contra hbad
        have ht : (!Nat.beq ((x1 - x0) % 2) 0 || !Nat.beq ((y1 - y0) % 2) 0 || !Nat.ble items.length 64) = true := by
          simp only [Bool.or_eq_true, Bool.not_eq_true', natBeq_false, natBle_false]
          by_cases h1 : (x1 - x0) % 2 = 0
          · by_cases h2 : (y1 - y0) % 2 = 0
            · right; omega
            · left; right; exact h2
          · left; left; exact h1
        rw [ht] at hchk; simp at hchk
      have hgf : (!Nat.beq ((x1 - x0) % 2) 0 || !Nat.beq ((y1 - y0) % 2) 0 || !Nat.ble items.length 64) = false := by
        simp [natBeq_true.mpr hguards.1, natBeq_true.mpr hguards.2.1, natBle_true.mpr hguards.2.2]
      simp only [hgf, Bool.false_eq_true, ↓reduceIte] at hchk
      cases items with
      | nil => simp at hchk
      | cons first rest =>
        cases rest with
        | nil => simp at hchk
        | cons second tail =>
          set cx := (x0 + x1) / 2
          set cy := (y0 + y1) / 2
          set hx := (x1 - x0) / 2
          set hy := (y1 - y0) / 2
          set ht := normUb hx hy
          set acc := checkFar2DLoop tb cx cy ht first ⟨true, 0, ACC_BIAS, ACC_BIAS, ACC_BIAS⟩ (first :: second :: tail)
          have hacc_ok_cr : acc.ok = true ∧ acc.crossings = 1 := by
            by_contra hbad
            have hcond : (!acc.ok || !Nat.beq acc.crossings 1) = true := by
              simp only [Bool.or_eq_true, Bool.not_eq_true', natBeq_false]
              by_cases h1 : acc.ok = true
              · right; intro hcr; exact hbad ⟨h1, hcr⟩
              · left; cases hv : acc.ok <;> simp_all
            change (if (!acc.ok || !Nat.beq acc.crossings 1) = true then false else _) = true at hchk
            rw [hcond] at hchk; simp at hchk
          have hcf : (!acc.ok || !Nat.beq acc.crossings 1) = false := by
            simp [hacc_ok_cr.1, natBeq_true.mpr hacc_ok_cr.2]
          change (if (!acc.ok || !Nat.beq acc.crossings 1) = true then false else
            Nat.ble (Nat.add ACC_BIAS (Nat.add TARGET_2A_S2 (Nat.add (Nat.mul (bAbs acc.gx) hx) (Nat.mul (bAbs acc.gy) hy)))) acc.area) = true at hchk
          rw [hcf] at hchk
          simp only [Bool.false_eq_true, ↓reduceIte, natAdd_eq, natMul_eq, natBle_true] at hchk
          have hcx_le : cx ≤ S_INT / 4 := by omega
          have hcy_le : cy ≤ S_INT / 4 := by omega
          have hloop := checkFar2DLoop_sound (tb := tb) hcx_le hcy_le (first :: second :: tail)
            ⟨true, 0, ACC_BIAS, ACC_BIAS, ACC_BIAS⟩ (List.cons_ne_nil _ _) hguards.2.2 rfl
            (by simp) (by simp) (by simp) hacc_ok_cr.1
          set c : ℂ := ⟨(cx : ℝ) / (S_INT : ℝ), (cy : ℝ) / (S_INT : ℝ)⟩
          have hre_diff : |t.re - c.re| ≤ (hx : ℝ) / (S_INT : ℝ) := by
            have h1 : x0 + hx = cx ∧ cx + hx = x1 := by omega
            have h1r : (x0 : ℝ) + (hx : ℝ) = (cx : ℝ) := by exact_mod_cast h1.1
            have h2r : (cx : ℝ) + (hx : ℝ) = (x1 : ℝ) := by exact_mod_cast h1.2
            simp only [c]; rw [abs_le]
            constructor
            · have : (cx : ℝ) / (S_INT : ℝ) - (hx : ℝ) / (S_INT : ℝ) = (x0 : ℝ) / (S_INT : ℝ) := by
                rw [← sub_div, ← h1r]; ring
              linarith
            · have : (cx : ℝ) / (S_INT : ℝ) + (hx : ℝ) / (S_INT : ℝ) = (x1 : ℝ) / (S_INT : ℝ) := by
                rw [← add_div, h2r]
              linarith
          have him_diff : |t.im - c.im| ≤ (hy : ℝ) / (S_INT : ℝ) := by
            have h1 : y0 + hy = cy ∧ cy + hy = y1 := by omega
            have h1r : (y0 : ℝ) + (hy : ℝ) = (cy : ℝ) := by exact_mod_cast h1.1
            have h2r : (cy : ℝ) + (hy : ℝ) = (y1 : ℝ) := by exact_mod_cast h1.2
            simp only [c]; rw [abs_le]
            constructor
            · have : (cy : ℝ) / (S_INT : ℝ) - (hy : ℝ) / (S_INT : ℝ) = (y0 : ℝ) / (S_INT : ℝ) := by
                rw [← sub_div, ← h1r]; ring
              linarith
            · have : (cy : ℝ) / (S_INT : ℝ) + (hy : ℝ) / (S_INT : ℝ) = (y1 : ℝ) / (S_INT : ℝ) := by
                rw [← add_div, h2r]
              linarith
          have htc_norm : ‖t - c‖ ≤ (ht : ℝ) / (S_INT : ℝ) := by
            have h1 : ‖((S_INT : ℝ) : ℂ) * (t - c)‖ ≤ (ht : ℝ) := by
              apply norm_le_normUb
              · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
                           Complex.sub_im, zero_mul, sub_zero, abs_mul, abs_of_pos hS_pos]
                have h2 := (le_div_iff₀ hS_pos).mp hre_diff; linarith
              · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
                           Complex.sub_im, zero_mul, add_zero, abs_mul, abs_of_pos hS_pos]
                have h2 := (le_div_iff₀ hS_pos).mp him_diff; linarith
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hS_pos)] at h1
            exact (le_div_iff₀' hS_pos).mpr h1
          let seg : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * c + (s : ℂ) * t
          let posePt : ℝ → BodyId → Nat → ℂ := fun s => farPosePt (seg s)
          have hcont : ∀ b idx, ContinuousOn (fun s => posePt s b idx) (Icc 0 1) := by
            intro b idx
            apply Continuous.continuousOn
            cases b
            · exact continuous_const
            all_goals
              exact (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
                (Complex.continuous_ofReal.mul continuous_const)).add continuous_const
          have hmem : ∀ it ∈ first :: second :: tail,
              let (b, a, m) := unpackItem it
              ∀ j ≤ m, posePt 1 b ((a + j) % bodyLen b) ∈ K := by
            intro it hit
            have hspec := hloop.1 it hit
            rcases hup : unpackItem it with ⟨b, a, m⟩
            rw [hup] at hspec
            intro j _
            have hseg1 : seg 1 = t := by simp [seg]
            simp only [posePt, hseg1]
            rcases hspec.1 with hb_d | hb_tb
            · rw [hb_d]; exact hD (bodyPt_mem_disk (Nat.mod_lt _ (bodyLen_pos .d)))
            · rw [hb_tb, farPosePt_non_d t htb]
              exact hB ⟨bodyPt tb ((a + j) % bodyLen tb), hbody _ (Nat.mod_lt _ (bodyLen_pos tb)), rfl⟩
          have hpos_all : ∀ s ∈ Icc (0 : ℝ) 1,
              cyclicItemAll (fun u v => 0 < cross2 u v) (posePt s) first (first :: second :: tail) := by
            intro s ⟨hs0, hs1⟩
            have hseg_norm : ‖seg s‖ ≤ 3 / 8 := by
              have hc_n : ‖c‖ ≤ 3 / 8 := by
                have hsq : ‖c‖ ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by
                  rw [Complex.sq_norm, Complex.normSq_apply]; simp only [c]
                  have h1 : (cx : ℝ) / (S_INT : ℝ) ≤ 1 / 4 := by
                    rw [div_le_iff₀ hS_pos]
                    have : (4 * cx : Nat) ≤ S_INT := by omega
                    have h' : (4 * cx : ℝ) ≤ (S_INT : ℝ) := by exact_mod_cast this
                    linarith
                  have h2 : (cy : ℝ) / (S_INT : ℝ) ≤ 1 / 4 := by
                    rw [div_le_iff₀ hS_pos]
                    have : (4 * cy : Nat) ≤ S_INT := by omega
                    have h' : (4 * cy : ℝ) ≤ (S_INT : ℝ) := by exact_mod_cast this
                    linarith
                  nlinarith only [h1, h2, div_nonneg (Nat.cast_nonneg cx) (le_of_lt hS_pos),
                                  div_nonneg (Nat.cast_nonneg cy) (le_of_lt hS_pos)]
                nlinarith only [hsq, norm_nonneg c]
              have ht_n : ‖t‖ ≤ 3 / 8 := by
                have hsq : ‖t‖ ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by
                  rw [Complex.sq_norm, Complex.normSq_apply]
                  have h1 : t.re ≤ 1 / 4 := le_trans htx1 (by
                    rw [div_le_iff₀ hS_pos]
                    have : (4 * x1 : Nat) ≤ S_INT := by omega
                    have h' : (4 * x1 : ℝ) ≤ (S_INT : ℝ) := by exact_mod_cast this
                    linarith)
                  have h2 : t.im ≤ 1 / 4 := le_trans hty1 (by
                    rw [div_le_iff₀ hS_pos]
                    have : (4 * y1 : Nat) ≤ S_INT := by omega
                    have h' : (4 * y1 : ℝ) ≤ (S_INT : ℝ) := by exact_mod_cast this
                    linarith)
                  have h0x : 0 ≤ t.re := le_trans (by positivity) htx0
                  have h0y : 0 ≤ t.im := le_trans (by positivity) hty0
                  nlinarith only [h1, h2, h0x, h0y]
                nlinarith only [hsq, norm_nonneg t]
              calc ‖seg s‖ ≤ ‖((1 - s : ℝ) : ℂ) * c‖ + ‖(s : ℂ) * t‖ := norm_add_le _ _
                _ = (1 - s) * ‖c‖ + s * ‖t‖ := by
                    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                        Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0]
                _ ≤ (1 - s) * (3 / 8) + s * (3 / 8) := by nlinarith only [hc_n, ht_n, hs0, hs1]
                _ = 3 / 8 := by ring
            have hseg_diff : ‖seg s - c‖ ≤ (ht : ℝ) / (S_INT : ℝ) := by
              have hdiff : seg s - c = (s : ℂ) * (t - c) := by simp only [seg]; push_cast; ring
              rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
              calc s * ‖t - c‖ ≤ 1 * ‖t - c‖ := by nlinarith only [hs1, norm_nonneg (t - c)]
                _ = ‖t - c‖ := one_mul _
                _ ≤ (ht : ℝ) / (S_INT : ℝ) := htc_norm
            exact hloop.2.1 (seg s) hseg_norm hseg_diff
          have hwind0 : cyclicItemSum stepAngle (posePt 0) first (first :: second :: tail) = 2 * Real.pi := by
            have hseg0 : seg 0 = c := by simp [seg]
            simp only [posePt, hseg0]
            have hw := hloop.2.2.1.1
            simp only [List.head_cons, Nat.sub_zero, sub_self, zero_add] at hw
            change cyclicItemSum stepAngle (farPosePt c) first (first :: second :: tail) =
              2 * Real.pi * (acc.crossings : ℝ) at hw
            rw [hw, hacc_ok_cr.2]; norm_num
          have hvol := expandItems_volume_ge hK (hD zero_mem_disk) posePt hcont hmem hpos_all hwind0
          refine le_trans ?_ hvol
          apply ENNReal.ofReal_le_ofReal
          have hseg1 : seg 1 = t := by simp [seg]
          simp only [posePt, hseg1]
          rw [hloop.2.2.2 t]
          have hgx_drop : -((((bAbs acc.gx : Nat) : ℝ) * (hx : ℝ)) / (S_INT : ℝ) ^ 2) ≤
              ((((acc.gx : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (S_INT : ℝ)) * (t.re - c.re) := by
            have habs_g : |((((acc.gx : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ))| = ((bAbs acc.gx : Nat) : ℝ) := by
              have h1 := bAbs_toInt acc.gx
              have h2 : (((bAbs acc.gx : Nat) : ℤ) : ℝ) = ((|(acc.gx : ℤ) - (ACC_BIAS : ℤ)| : ℤ) : ℝ) := by
                exact_mod_cast h1
              simpa [Int.cast_abs] using h2.symm
            have hprod : |((((acc.gx : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (S_INT : ℝ)) * (t.re - c.re)| ≤
                (((bAbs acc.gx : Nat) : ℝ) * (hx : ℝ)) / (S_INT : ℝ) ^ 2 := by
              rw [abs_mul, abs_div, habs_g, abs_of_pos hS_pos]
              calc ((bAbs acc.gx : Nat) : ℝ) / (S_INT : ℝ) * |t.re - c.re|
                  ≤ ((bAbs acc.gx : Nat) : ℝ) / (S_INT : ℝ) * ((hx : ℝ) / (S_INT : ℝ)) :=
                    mul_le_mul_of_nonneg_left hre_diff (by positivity)
                _ = (((bAbs acc.gx : Nat) : ℝ) * (hx : ℝ)) / (S_INT : ℝ) ^ 2 := by ring
            exact (abs_le.mp hprod).1
          have hgy_drop : -((((bAbs acc.gy : Nat) : ℝ) * (hy : ℝ)) / (S_INT : ℝ) ^ 2) ≤
              ((((acc.gy : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (S_INT : ℝ)) * (t.im - c.im) := by
            have habs_g : |((((acc.gy : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ))| = ((bAbs acc.gy : Nat) : ℝ) := by
              have h1 := bAbs_toInt acc.gy
              have h2 : (((bAbs acc.gy : Nat) : ℤ) : ℝ) = ((|(acc.gy : ℤ) - (ACC_BIAS : ℤ)| : ℤ) : ℝ) := by
                exact_mod_cast h1
              simpa [Int.cast_abs] using h2.symm
            have hprod : |((((acc.gy : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (S_INT : ℝ)) * (t.im - c.im)| ≤
                (((bAbs acc.gy : Nat) : ℝ) * (hy : ℝ)) / (S_INT : ℝ) ^ 2 := by
              rw [abs_mul, abs_div, habs_g, abs_of_pos hS_pos]
              calc ((bAbs acc.gy : Nat) : ℝ) / (S_INT : ℝ) * |t.im - c.im|
                  ≤ ((bAbs acc.gy : Nat) : ℝ) / (S_INT : ℝ) * ((hy : ℝ) / (S_INT : ℝ)) :=
                    mul_le_mul_of_nonneg_left him_diff (by positivity)
                _ = (((bAbs acc.gy : Nat) : ℝ) * (hy : ℝ)) / (S_INT : ℝ) ^ 2 := by ring
            exact (abs_le.mp hprod).1
          have hchk_r : (TARGET_2A_S2 : ℝ) + ((bAbs acc.gx : Nat) : ℝ) * (hx : ℝ) +
              ((bAbs acc.gy : Nat) : ℝ) * (hy : ℝ) ≤ (acc.area : ℝ) - (ACC_BIAS : ℝ) := by
            have h1 : ((ACC_BIAS + (TARGET_2A_S2 + (bAbs acc.gx * hx + bAbs acc.gy * hy)) : Nat) : ℝ) ≤
                (acc.area : ℝ) := by exact_mod_cast hchk
            push_cast at h1; linarith
          have htarg : (167101 : ℝ) / 100000 ≤ (TARGET_2A_S2 : ℝ) / (S_INT : ℝ) ^ 2 := by
            have hT : TARGET_2A_S2 = 1837294925130 := rfl
            rw [hT, div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hS_pos)]
            have : (S_INT : ℝ) = 1048576 := by unfold S_INT; norm_num
            rw [this]; norm_num
          have hdiv_ge : (TARGET_2A_S2 : ℝ) / (S_INT : ℝ) ^ 2 ≤
              ((((acc.area : ℤ) - (ACC_BIAS : ℤ) : ℤ) : ℝ) / (S_INT : ℝ) ^ 2) -
              (((bAbs acc.gx : Nat) : ℝ) * (hx : ℝ)) / (S_INT : ℝ) ^ 2 -
              (((bAbs acc.gy : Nat) : ℝ) * (hy : ℝ)) / (S_INT : ℝ) ^ 2 := by
            rw [← sub_div, ← sub_div]
            apply div_le_div_of_nonneg_right _ (le_of_lt (sq_pos_of_pos hS_pos))
            push_cast; linarith
          linarith
  | split splitY left right ihL ihR =>
    intro hx01 hx1 hy01 hy1 htx0 htx1 hty0 hty1 hchk
    simp only [checkFar2DTree, natAdd_eq, natDiv_eq] at hchk
    cases splitY
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      set mx := (x0 + x1) / 2
      by_cases hle : t.re ≤ (mx : ℝ) / (S_INT : ℝ)
      · exact ihL x0 mx y0 y1 (by omega) (by omega) hy01 hy1 htx0 hle hty0 hty1 hchk.1
      · push Not at hle
        exact ihR mx x1 y0 y1 (by omega) hx1 hy01 hy1 (le_of_lt hle) htx1 hty0 hty1 hchk.2
    · simp only [↓reduceIte, Bool.and_eq_true] at hchk
      set my := (y0 + y1) / 2
      by_cases hle : t.im ≤ (my : ℝ) / (S_INT : ℝ)
      · exact ihL x0 x1 y0 my hx01 hx1 (by omega) (by omega) htx0 htx1 hty0 hle hchk.1
      · push Not at hle
        exact ihR x0 x1 my y1 hx01 hx1 (by omega) hy1 htx0 htx1 (le_of_lt hle) hty1 hchk.2

-- ============================================================================
-- Section 4: Concrete Far-Cutoff Theorems for `B_3`, `B_5`, `B_7`
-- ============================================================================

private theorem farTreeB3_ok :
    checkFar2DTree .b3 R3_INT 262144 1733 1000 0 262144 0 262144 farTreeB3 = true := rfl

private theorem farTreeB5_ok :
    checkFar2DTree .b5 R5_INT 262144 727 1000 0 262144 0 262144 farTreeB5 = true := rfl

private theorem farTreeB7_ok :
    checkFar2DTree .b7 R7_INT 262144 482 1000 0 262144 0 131072 farTreeB7 = true := rfl

/-- Far-translation cutoff for `B_3`: if `‖t‖ ≥ R3_INT / S_INT = 17/256`, then `volume K ≥ 167101 / 200000`. -/
theorem far_cutoff_b3 {K : Set Plane} (hK : Convex ℝ K) (hD : disk ⊆ K)
    {φ : ℝ} {t : ℂ} (hB : (fun z => t + unitVec φ * z) '' reuleaux 3 ⊆ K)
    (ht : (R3_INT : ℝ) / (S_INT : ℝ) ≤ ‖t‖) :
    ENNReal.ofReal ((167101 : ℝ) / 200000) ≤ volume K := by
  by_cases hq : (1 : ℝ) / 4 ≤ ‖t‖
  · exact far_ge_quarter_bound (m := 1) (Or.inl rfl) hK hD hB hq
  · push Not at hq
    obtain ⟨K', t', hK'_conv, hK'_vol, hK'_D, hK'_B, ht'_norm, ht'_re, ht'_im, ht'_wedge⟩ :=
      reduce_two_body_wedge (n := 3) (by norm_num) hK hD hB
    rw [← hK'_vol]
    have htan : t'.im ≤ ((1733 : ℝ) / 1000) * t'.re := by
      have h1 : Real.tan (Real.pi / ((3 : ℕ) : ℝ)) = Real.sqrt 3 := by push_cast; exact Real.tan_pi_div_three
      rw [h1] at ht'_wedge
      nlinarith [sqrt_three_lt]
    have hre_le : t'.re ≤ (262144 : ℝ) / (S_INT : ℝ) := by
      have h1 : t'.re ≤ ‖t'‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
      have hS : (S_INT : ℝ) = 1048576 := by unfold S_INT; norm_num
      rw [hS]; linarith
    have him_le : t'.im ≤ (262144 : ℝ) / (S_INT : ℝ) := by
      have h1 : t'.im ≤ ‖t'‖ := le_trans (le_abs_self _) (Complex.abs_im_le_norm _)
      have hS : (S_INT : ℝ) = 1048576 := by unfold S_INT; norm_num
      rw [hS]; linarith
    have hrmax : ‖t'‖ ≤ (262144 : ℝ) / (S_INT : ℝ) := by
      have hS : (S_INT : ℝ) = 1048576 := by unfold S_INT; norm_num
      rw [hS]; linarith
    exact checkFar2DTree_sound (tb := .b3) (by intro h; cases h) (fun _ hi => bodyPt_mem_reuleaux3 hi)
      (by norm_num) hK'_conv hK'_D hK'_B (by linarith) hrmax htan
      0 262144 0 262144 farTreeB3 (by norm_num) (by decide) (by norm_num) (by decide)
      (by simpa using ht'_re) hre_le (by simpa using ht'_im) him_le farTreeB3_ok

/-- Far-translation cutoff for `B_5`: if `‖t‖ ≥ R5_INT / S_INT = 17/256`, then `volume K ≥ 167101 / 200000`. -/
theorem far_cutoff_b5 {K : Set Plane} (hK : Convex ℝ K) (hD : disk ⊆ K)
    {φ : ℝ} {t : ℂ} (hB : (fun z => t + unitVec φ * z) '' reuleaux 5 ⊆ K)
    (ht : (R5_INT : ℝ) / (S_INT : ℝ) ≤ ‖t‖) :
    ENNReal.ofReal ((167101 : ℝ) / 200000) ≤ volume K := by
  by_cases hq : (1 : ℝ) / 4 ≤ ‖t‖
  · exact far_ge_quarter_bound (m := 2) (Or.inr (Or.inl rfl)) hK hD hB hq
  · push Not at hq
    obtain ⟨K', t', hK'_conv, hK'_vol, hK'_D, hK'_B, ht'_norm, ht'_re, ht'_im, ht'_wedge⟩ :=
      reduce_two_body_wedge (n := 5) (by norm_num) hK hD hB
    rw [← hK'_vol]
    have htan : t'.im ≤ ((727 : ℝ) / 1000) * t'.re := by
      have h1 : Real.tan (Real.pi / ((5 : ℕ) : ℝ)) < 93 / 128 := by push_cast; exact tan_pi_div_five_lt
      nlinarith
    have hre_le : t'.re ≤ (262144 : ℝ) / (S_INT : ℝ) := by
      have h1 : t'.re ≤ ‖t'‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
      have hS : (S_INT : ℝ) = 1048576 := by unfold S_INT; norm_num
      rw [hS]; linarith
    have him_le : t'.im ≤ (262144 : ℝ) / (S_INT : ℝ) := by
      have h1 : t'.im ≤ ‖t'‖ := le_trans (le_abs_self _) (Complex.abs_im_le_norm _)
      have hS : (S_INT : ℝ) = 1048576 := by unfold S_INT; norm_num
      rw [hS]; linarith
    have hrmax : ‖t'‖ ≤ (262144 : ℝ) / (S_INT : ℝ) := by
      have hS : (S_INT : ℝ) = 1048576 := by unfold S_INT; norm_num
      rw [hS]; linarith
    exact checkFar2DTree_sound (tb := .b5) (by intro h; cases h) (fun _ hi => bodyPt_mem_reuleaux5 hi)
      (by norm_num) hK'_conv hK'_D hK'_B (by linarith) hrmax htan
      0 262144 0 262144 farTreeB5 (by norm_num) (by decide) (by norm_num) (by decide)
      (by simpa using ht'_re) hre_le (by simpa using ht'_im) him_le farTreeB5_ok

/-- Far-translation cutoff for `B_7`: if `‖t‖ ≥ R7_INT / S_INT = 1/16`, then `volume K ≥ 167101 / 200000`. -/
theorem far_cutoff_b7 {K : Set Plane} (hK : Convex ℝ K) (hD : disk ⊆ K)
    {φ : ℝ} {t : ℂ} (hB : (fun z => t + unitVec φ * z) '' reuleaux 7 ⊆ K)
    (ht : (R7_INT : ℝ) / (S_INT : ℝ) ≤ ‖t‖) :
    ENNReal.ofReal ((167101 : ℝ) / 200000) ≤ volume K := by
  by_cases hq : (1 : ℝ) / 4 ≤ ‖t‖
  · exact far_ge_quarter_bound (m := 3) (Or.inr (Or.inr rfl)) hK hD hB hq
  · push Not at hq
    obtain ⟨K', t', hK'_conv, hK'_vol, hK'_D, hK'_B, ht'_norm, ht'_re, ht'_im, ht'_wedge⟩ :=
      reduce_two_body_wedge (n := 7) (by norm_num) hK hD hB
    rw [← hK'_vol]
    have htan : t'.im ≤ ((482 : ℝ) / 1000) * t'.re := by
      have h1 : Real.tan (Real.pi / ((7 : ℕ) : ℝ)) < 482 / 1000 := by push_cast; exact tan_pi_div_seven_lt
      nlinarith
    have hre_le : t'.re ≤ (262144 : ℝ) / (S_INT : ℝ) := by
      have h1 : t'.re ≤ ‖t'‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
      have hS : (S_INT : ℝ) = 1048576 := by unfold S_INT; norm_num
      rw [hS]; linarith
    have him_le : t'.im ≤ (131072 : ℝ) / (S_INT : ℝ) := by
      have hS : (S_INT : ℝ) = 1048576 := by unfold S_INT; norm_num
      rw [hS] at hre_le ⊢; linarith
    have hrmax : ‖t'‖ ≤ (262144 : ℝ) / (S_INT : ℝ) := by
      have hS : (S_INT : ℝ) = 1048576 := by unfold S_INT; norm_num
      rw [hS]; linarith
    exact checkFar2DTree_sound (tb := .b7) (by intro h; cases h) (fun _ hi => bodyPt_mem_reuleaux7 hi)
      (by norm_num) hK'_conv hK'_D hK'_B (by linarith) hrmax htan
      0 262144 0 131072 farTreeB7 (by norm_num) (by decide) (by norm_num) (by decide)
      (by simpa using ht'_re) hre_le (by simpa using ht'_im) him_le farTreeB7_ok

end C13b
