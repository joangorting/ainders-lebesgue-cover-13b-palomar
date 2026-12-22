/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under Apache-2.0 license as described in the file LICENSE.
-/
module

public import C13b.VertTableData

/-!
# Zero-Float Pure-Enum + Biased-Nat 8D & 2D Certificate Checker (`C_13b ≥ 167101 / 200000`)

High-speed kernel-computable binary split tree verifiers:
- Zero `BEq`/`DecidableEq` typeclass dispatch in hot loops.
- Factored 8+8+8 `Tree8` lookups (24 AST nodes per lookup).
- Biased-`Nat` accumulators (`ACC_BIAS = 10^24`) inside split sub-structs (`GradB3`, `GradB5`,
  `GradB7`, `HessL1`, `HessL2`) — 1 single GMP `Nat.add`/`Nat.sub` per update!
- Dedicated fast path for single-witness leaves (`ws = [ww]`).
-/

@[expose] public section

namespace C13b

def S_INT : Nat := 1048576
def S2_INT : Nat := Nat.mul S_INT S_INT
def LIFT : Nat := 64
def LIFT2 : Nat := 4096
def W_INT : Nat := 67108864
def W2_INT : Nat := Nat.mul W_INT W_INT
def BOX_BIAS : Nat := 1048576
def ACC_BIAS : Nat := 1000000000000000000000000
def EPS_ROT : Nat := 5

def R3_INT : Nat := 69632
def Y3_INT : Nat := 61440
def R5_INT : Nat := 69632
def U5_INT : Nat := 761856
def R7_INT : Nat := 65536
def U7_INT : Nat := 507904

def TARGET_2A_W2 : Nat := Nat.div (Nat.add (Nat.mul 167101 W2_INT) 99999) 100000
def TARGET_2A_S2 : Nat := Nat.div (Nat.add (Nat.mul 167101 S2_INT) 99999) 100000

@[inline] def sZero : SInt := ⟨false, 0⟩
@[inline] def sPos (n : Nat) : SInt := ⟨false, n⟩
@[inline] def sNeg (a : SInt) : SInt :=
  match a with | ⟨false, m⟩ => ⟨true, m⟩ | ⟨true, m⟩ => ⟨false, m⟩

@[inline] def sAdd (a b : SInt) : SInt :=
  match a, b with
  | ⟨false, ma⟩, ⟨false, mb⟩ => ⟨false, Nat.add ma mb⟩
  | ⟨true,  ma⟩, ⟨true,  mb⟩ => ⟨true,  Nat.add ma mb⟩
  | ⟨false, ma⟩, ⟨true,  mb⟩ => if Nat.ble mb ma then ⟨false, Nat.sub ma mb⟩ else ⟨true, Nat.sub mb ma⟩
  | ⟨true,  ma⟩, ⟨false, mb⟩ => if Nat.ble ma mb then ⟨false, Nat.sub mb ma⟩ else ⟨true, Nat.sub ma mb⟩

@[inline] def sSub (a b : SInt) : SInt :=
  match a, b with
  | ⟨false, ma⟩, ⟨true,  mb⟩ => ⟨false, Nat.add ma mb⟩
  | ⟨true,  ma⟩, ⟨false, mb⟩ => ⟨true,  Nat.add ma mb⟩
  | ⟨false, ma⟩, ⟨false, mb⟩ => if Nat.ble mb ma then ⟨false, Nat.sub ma mb⟩ else ⟨true, Nat.sub mb ma⟩
  | ⟨true,  ma⟩, ⟨true,  mb⟩ => if Nat.ble ma mb then ⟨false, Nat.sub mb ma⟩ else ⟨true, Nat.sub ma mb⟩

@[inline] def sMul (a b : SInt) : SInt :=
  match a, b with
  | ⟨false, ma⟩, ⟨false, mb⟩ => ⟨false, Nat.mul ma mb⟩
  | ⟨true,  ma⟩, ⟨true,  mb⟩ => ⟨false, Nat.mul ma mb⟩
  | ⟨false, ma⟩, ⟨true,  mb⟩ => ⟨true,  Nat.mul ma mb⟩
  | ⟨true,  ma⟩, ⟨false, mb⟩ => ⟨true,  Nat.mul ma mb⟩

@[inline] def sMulNat (a : SInt) (k : Nat) : SInt :=
  match a with | ⟨neg, m⟩ => ⟨neg, Nat.mul m k⟩

@[inline] def sDivPos (a : SInt) (d : Nat) : SInt :=
  match a with | ⟨neg, m⟩ => ⟨neg, Nat.div m d⟩

@[inline] def sCross (ax ay bx by_ : SInt) : SInt := sSub (sMul ax by_) (sMul ay bx)

@[inline] def sPosGt (a : SInt) (r : Nat) : Bool :=
  match a with | ⟨false, m⟩ => !(Nat.ble m r) | ⟨true, _⟩ => false

@[inline] def sGeNat (a : SInt) (r : Nat) : Bool :=
  match a with | ⟨false, m⟩ => Nat.ble r m | ⟨true, m⟩ => Nat.beq r 0 && Nat.beq m 0

-- Biased-Nat helpers (zero SInt allocation in accumulators!)
@[inline] def bAddS (acc : Nat) (s : SInt) : Nat :=
  match s with | ⟨false, m⟩ => Nat.add acc m | ⟨true, m⟩ => Nat.sub acc m

@[inline] def bSubS (acc : Nat) (s : SInt) : Nat :=
  match s with | ⟨false, m⟩ => Nat.sub acc m | ⟨true, m⟩ => Nat.add acc m

@[inline] def bAddSMul (acc : Nat) (s : SInt) (k : Nat) : Nat :=
  match s with | ⟨false, m⟩ => Nat.add acc (Nat.mul m k) | ⟨true, m⟩ => Nat.sub acc (Nat.mul m k)

@[inline] def bSubSMul (acc : Nat) (s : SInt) (k : Nat) : Nat :=
  match s with | ⟨false, m⟩ => Nat.sub acc (Nat.mul m k) | ⟨true, m⟩ => Nat.add acc (Nat.mul m k)

@[inline] def bAddW (acc e w : Nat) : Nat :=
  if Nat.ble ACC_BIAS e then Nat.add acc (Nat.mul w (Nat.sub e ACC_BIAS))
  else Nat.sub acc (Nat.mul w (Nat.sub ACC_BIAS e))

@[inline] def bAbs (a : Nat) : Nat :=
  if Nat.ble ACC_BIAS a then Nat.sub a ACC_BIAS else Nat.sub ACC_BIAS a

@[inline] def fromBiased (x : Nat) : SInt :=
  if Nat.ble BOX_BIAS x then ⟨false, Nat.sub x BOX_BIAS⟩
  else ⟨true, Nat.sub BOX_BIAS x⟩

@[inline] def ceilDivPos (a d : Nat) : Nat :=
  if Nat.beq a 0 then 0 else Nat.div (Nat.sub (Nat.add a d) 1) d

@[inline] def normUb (x y : Nat) : Nat :=
  if Nat.ble y x then Nat.add x (Nat.div (Nat.add (Nat.mul 7 y) 15) 16)
  else Nat.add y (Nat.div (Nat.add (Nat.mul 7 x) 15) 16)

@[inline] def hpInt (x y : SInt) : Bool :=
  match y with
  | ⟨false, 0⟩ => match x with | ⟨false, mx⟩ => !(Nat.beq mx 0) | ⟨true, _⟩ => false
  | ⟨false, _⟩ => true
  | ⟨true,  0⟩ => match x with | ⟨false, mx⟩ => !(Nat.beq mx 0) | ⟨true, _⟩ => false
  | ⟨true,  _⟩ => false

@[inline] def t8Step (t : Tree8) (k : Nat) : Tree8 :=
  match t with
  | .leaf r => .leaf r
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    if Nat.ble k 3 then
      if Nat.ble k 1 then (if Nat.beq k 0 then c0 else c1)
      else (if Nat.beq k 2 then c2 else c3)
    else
      if Nat.ble k 5 then (if Nat.beq k 4 then c4 else c5)
      else (if Nat.beq k 6 then c6 else c7)

@[inline] def t8Get (t : Tree8) (idx : Nat) : PtRec :=
  let t1 := t8Step t (Nat.div idx 64)
  let r1 := Nat.mod idx 64
  let t2 := t8Step t1 (Nat.div r1 8)
  let t3 := t8Step t2 (Nat.mod r1 8)
  match t3 with
  | .leaf r => r
  | .node c0 _ _ _ _ _ _ _ => match c0 with | .leaf r => r | _ => ⟨sZero, sZero, 0, 0⟩

inductive BodyId | d | b3 | b5 | b7
inductive Dim8 | d0 | d1 | d2 | d3 | d4 | d5 | d6 | d7
inductive LeafK | wedge | cut | l0 | l1 | l2
inductive FarLeafK | belowMin | aboveMax | aboveWedge | wit

structure WWit where
  w : Nat
  items : List Nat

inductive CertTree
  | leaf (k : LeafK) (ws : List WWit)
  | split (d : Dim8) (left right : CertTree)

inductive Far2DTree
  | leaf (k : FarLeafK) (items : List Nat)
  | split (splitY : Bool) (left right : Far2DTree)

@[inline] def bodyEq (a b : BodyId) : Bool :=
  match a, b with
  | .d, .d => true | .b3, .b3 => true | .b5, .b5 => true | .b7, .b7 => true
  | _, _ => false

@[inline] def bodyOfNat (b : Nat) : BodyId :=
  if Nat.ble b 1 then (if Nat.beq b 0 then .d else .b3)
  else (if Nat.beq b 2 then .b5 else .b7)

@[inline] def bodyLen (b : BodyId) : Nat :=
  match b with | .d => lenD | .b3 => lenB3 | .b5 => lenB5 | .b7 => lenB7

@[inline] def bodyTotalPref (b : BodyId) : Nat :=
  match b with | .d => totalPrefD | .b3 => totalPrefB3 | .b5 => totalPrefB5 | .b7 => totalPrefB7

@[inline] def bodyGet (b : BodyId) (idx : Nat) : PtRec :=
  match b with
  | .d  => t8Get treeD idx
  | .b3 => t8Get treeB3 idx
  | .b5 => t8Get treeB5 idx
  | .b7 => t8Get treeB7 idx

@[inline] def bodyAllowed (k : LeafK) (b : BodyId) : Bool :=
  match k with
  | .l0 => match b with | .d | .b3 => true | _ => false
  | .l1 => match b with | .d | .b3 | .b5 => true | .b7 => false
  | .l2 => true
  | _   => false

@[inline] def unpackItem (n : Nat) : BodyId × Nat × Nat :=
  let b := bodyOfNat (Nat.mod n 4)
  let q := Nat.div n 4
  (b, Nat.mod q 512, Nat.div q 512)

@[inline] def prefDiff (b : BodyId) (a m : Nat) : Nat :=
  let nb := bodyLen b
  let pa := (bodyGet b a).pref
  let am := Nat.add a m
  if Nat.ble nb am then
    Nat.add (Nat.sub (bodyTotalPref b) pa) (bodyGet b (Nat.sub am nb)).pref
  else
    Nat.sub (bodyGet b am).pref pa

-- ============================================================================
-- Part 1: 2D Linear Radial Cutoff Checker (`Far2DTree`)
-- ============================================================================

structure Far2DAcc where
  ok : Bool
  crossings : Nat
  area : Nat
  gx : Nat
  gy : Nat

def checkFar2DEdge (tb : BodyId) (cx cy ht : Nat) (it1 it2 : Nat) (acc : Far2DAcc) : Far2DAcc :=
  if !acc.ok then acc else
  let (b1, a1, m1) := unpackItem it1
  let (b2, a2, _) := unpackItem it2
  let okB := (bodyEq b1 .d || bodyEq b1 tb) && (bodyEq b2 .d || bodyEq b2 tb)
  let n1 := bodyLen b1
  let n2 := bodyLen b2
  if !okB || Nat.ble n1 a1 || Nat.ble n1 m1 || Nat.ble n2 a2 then ⟨false, 0, 0, 0, 0⟩ else
  let (ok1, cr1, ar1, gx1, gy1) :=
    if Nat.beq m1 0 then (true, acc.crossings, acc.area, acc.gx, acc.gy)
    else
      let arA := Nat.add acc.area (prefDiff b1 a1 m1)
      match b1 with
      | .d =>
        let crA := if Nat.ble n1 (Nat.add a1 m1) then Nat.add acc.crossings 1 else acc.crossings
        (true, crA, arA, acc.gx, acc.gy)
      | _ =>
        let endIdx := Nat.mod (Nat.add a1 m1) n1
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
  if !ok1 then ⟨false, 0, 0, 0, 0⟩ else
  let idx1 := Nat.mod (Nat.add a1 m1) n1
  let p1 := bodyGet b1 idx1
  let p2 := bodyGet b2 a2
  let Xx := match b1 with | .d => p1.qx | _ => sAdd (sPos cx) p1.qx
  let Xy := match b1 with | .d => p1.qy | _ => sAdd (sPos cy) p1.qy
  let Yx := match b2 with | .d => p2.qx | _ => sAdd (sPos cx) p2.qx
  let Yy := match b2 with | .d => p2.qy | _ => sAdd (sPos cy) p2.qy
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
    else ⟨true, cr2, Nat.add ar1 cv.mag, bAddS gx1 wy, bSubS gy1 wx⟩

def checkFar2DLoop (tb : BodyId) (cx cy ht first : Nat) (acc : Far2DAcc) : List Nat → Far2DAcc
  | [] => acc
  | [last] => checkFar2DEdge tb cx cy ht last first acc
  | a :: b :: rest => checkFar2DLoop tb cx cy ht first (checkFar2DEdge tb cx cy ht a b acc) (b :: rest)

def checkFar2DTree (tb : BodyId) (rmin rmax tanNum tanDen x0 x1 y0 y1 : Nat) : Far2DTree → Bool
  | .leaf .belowMin _ =>
    Nat.ble (Nat.add (Nat.add (Nat.mul x1 x1) (Nat.mul y1 y1)) 1) (Nat.mul rmin rmin)
  | .leaf .aboveMax _ =>
    Nat.ble (Nat.add (Nat.mul rmax rmax) 1) (Nat.add (Nat.mul x0 x0) (Nat.mul y0 y0))
  | .leaf .aboveWedge _ =>
    Nat.ble (Nat.add (Nat.mul x1 tanNum) 1) (Nat.mul y0 tanDen)
  | .leaf .wit items =>
    if !(Nat.beq (Nat.mod (Nat.sub x1 x0) 2) 0) ||
       !(Nat.beq (Nat.mod (Nat.sub y1 y0) 2) 0) ||
       !(Nat.ble items.length 64) then false
    else match items with
    | [] | [_] => false
    | first :: _ =>
      let cx := Nat.div (Nat.add x0 x1) 2
      let cy := Nat.div (Nat.add y0 y1) 2
      let hx := Nat.div (Nat.sub x1 x0) 2
      let hy := Nat.div (Nat.sub y1 y0) 2
      let ht := normUb hx hy
      let acc := checkFar2DLoop tb cx cy ht first ⟨true, 0, ACC_BIAS, ACC_BIAS, ACC_BIAS⟩ items
      if !acc.ok || !(Nat.beq acc.crossings 1) then false
      else
        let drop := Nat.add (Nat.mul (bAbs acc.gx) hx) (Nat.mul (bAbs acc.gy) hy)
        Nat.ble (Nat.add ACC_BIAS (Nat.add TARGET_2A_S2 drop)) acc.area
  | .split splitY left right =>
    if splitY then
      let my := Nat.div (Nat.add y0 y1) 2
      checkFar2DTree tb rmin rmax tanNum tanDen x0 x1 y0 my left &&
      checkFar2DTree tb rmin rmax tanNum tanDen x0 x1 my y1 right
    else
      let mx := Nat.div (Nat.add x0 x1) 2
      checkFar2DTree tb rmin rmax tanNum tanDen x0 mx y0 y1 left &&
      checkFar2DTree tb rmin rmax tanNum tanDen mx x1 y0 y1 right

-- ============================================================================
-- Part 2: Ultra-Fast Biased-Nat Split-Accumulator 8D Checker (`CertTree`)
-- ============================================================================

structure Pose8 where
  tx1 : SInt
  ty1 : SInt
  tx2 : SInt
  ty2 : SInt
  tn2 : Nat
  cs2 : SInt
  sn2 : SInt
  tx3 : SInt
  ty3 : SInt
  tn3 : Nat
  cs3 : SInt
  sn3 : SInt
  hxy1 : Nat
  hxy2 : Nat
  hphi2 : Nat
  hxy3 : Nat
  hphi3 : Nat
  h0 : Nat
  h1 : Nat
  h2 : Nat
  h3 : Nat
  h4 : Nat
  h5 : Nat
  h6 : Nat
  h7 : Nat

def mkPose8 (l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 : Nat) : Pose8 :=
  let c0 := Nat.div (Nat.add l0 h0) 2
  let c1 := Nat.div (Nat.add l1 h1) 2
  let c2 := Nat.div (Nat.add l2 h2) 2
  let c3 := Nat.div (Nat.add l3 h3) 2
  let c4 := Nat.div (Nat.add l4 h4) 2
  let c5 := Nat.div (Nat.add l5 h5) 2
  let c6 := Nat.div (Nat.add l6 h6) 2
  let c7 := Nat.div (Nat.add l7 h7) 2
  let d0 := Nat.mul (Nat.div (Nat.sub h0 l0) 2) LIFT
  let d1 := Nat.mul (Nat.div (Nat.sub h1 l1) 2) LIFT
  let d2 := Nat.mul (Nat.div (Nat.sub h2 l2) 2) LIFT
  let d3 := Nat.mul (Nat.div (Nat.sub h3 l3) 2) LIFT
  let hu5 := Nat.div (Nat.sub h4 l4) 2
  let d5 := Nat.mul (Nat.div (Nat.sub h5 l5) 2) LIFT
  let d6 := Nat.mul (Nat.div (Nat.sub h6 l6) 2) LIFT
  let hu7 := Nat.div (Nat.sub h7 l7) 2
  let cu5 := Nat.sub c4 BOX_BIAS
  let den5 := Nat.add S2_INT (Nat.mul cu5 cu5)
  let cs2 := sPos (Nat.div (Nat.mul W_INT (Nat.sub S2_INT (Nat.mul cu5 cu5))) den5)
  let sn2 := sPos (Nat.div (Nat.mul W_INT (Nat.mul 2 (Nat.mul S_INT cu5))) den5)
  let um5 := Nat.sub l4 BOX_BIAS
  let hp2 := ceilDivPos (Nat.mul 2 (Nat.mul (Nat.mul hu5 LIFT) S2_INT)) (Nat.add S2_INT (Nat.mul um5 um5))
  let cu7 := Nat.sub c7 BOX_BIAS
  let den7 := Nat.add S2_INT (Nat.mul cu7 cu7)
  let cs3 := sPos (Nat.div (Nat.mul W_INT (Nat.sub S2_INT (Nat.mul cu7 cu7))) den7)
  let sn3 := sPos (Nat.div (Nat.mul W_INT (Nat.mul 2 (Nat.mul S_INT cu7))) den7)
  let um7 := Nat.sub l7 BOX_BIAS
  let hp3 := ceilDivPos (Nat.mul 2 (Nat.mul (Nat.mul hu7 LIFT) S2_INT)) (Nat.add S2_INT (Nat.mul um7 um7))
  let tx2 := sMulNat (fromBiased c2) LIFT
  let ty2 := sMulNat (fromBiased c3) LIFT
  let tx3 := sMulNat (fromBiased c5) LIFT
  let ty3 := sMulNat (fromBiased c6) LIFT
  { tx1 := sMulNat (fromBiased c0) LIFT
    ty1 := sMulNat (fromBiased c1) LIFT
    tx2 := tx2, ty2 := ty2, tn2 := normUb tx2.mag ty2.mag
    cs2 := cs2, sn2 := sn2
    tx3 := tx3, ty3 := ty3, tn3 := normUb tx3.mag ty3.mag
    cs3 := cs3, sn3 := sn3
    hxy1 := normUb d0 d1
    hxy2 := normUb d2 d3
    hphi2 := hp2
    hxy3 := normUb d5 d6
    hphi3 := hp3
    h0 := d0, h1 := d1, h2 := d2, h3 := d3, h4 := hp2, h5 := d5, h6 := d6, h7 := hp3 }

@[inline] def rotVec (P : Pose8) (b : BodyId) (vx vy : SInt) : SInt × SInt :=
  match b with
  | .d | .b3 => (sMulNat vx LIFT, sMulNat vy LIFT)
  | .b5 => (sDivPos (sSub (sMul P.cs2 vx) (sMul P.sn2 vy)) S_INT,
            sDivPos (sAdd (sMul P.sn2 vx) (sMul P.cs2 vy)) S_INT)
  | .b7 => (sDivPos (sSub (sMul P.cs3 vx) (sMul P.sn3 vy)) S_INT,
            sDivPos (sAdd (sMul P.sn3 vx) (sMul P.cs3 vy)) S_INT)

@[inline] def addTrans (P : Pose8) (b : BodyId) (rx ry : SInt) : SInt × SInt :=
  match b with
  | .d  => (rx, ry)
  | .b3 => (sAdd P.tx1 rx, sAdd P.ty1 ry)
  | .b5 => (sAdd P.tx2 rx, sAdd P.ty2 ry)
  | .b7 => (sAdd P.tx3 rx, sAdd P.ty3 ry)

-- ALL signed accumulator fields are plain biased Nats (+ ACC_BIAS)! Zero SInt allocations!
structure GradB3 where
  g0 : Nat
  g1 : Nat
  ge0 : Nat
  ge1 : Nat

structure GradB5 where
  g2 : Nat
  g3 : Nat
  g4 : Nat
  ge2 : Nat
  ge3 : Nat
  ge4 : Nat

structure GradB7 where
  g5 : Nat
  g6 : Nat
  g7 : Nat
  ge5 : Nat
  ge6 : Nat
  ge7 : Nat

structure HessL1 where
  h44 : Nat
  r44 : Nat
  h24 : Nat
  h34 : Nat
  r24 : Nat
  r34 : Nat
  h03 : Nat
  h12 : Nat
  h04 : Nat
  h14 : Nat
  r04 : Nat
  r14 : Nat

structure HessL2 where
  h77 : Nat
  r77 : Nat
  h57 : Nat
  h67 : Nat
  r57 : Nat
  r67 : Nat
  h06 : Nat
  h15 : Nat
  h07 : Nat
  h17 : Nat
  r07 : Nat
  r17 : Nat
  h26 : Nat
  h35 : Nat
  h27 : Nat
  h37 : Nat
  r27 : Nat
  r37 : Nat
  h45 : Nat
  h46 : Nat
  h47 : Nat
  r45 : Nat
  r46 : Nat
  r47 : Nat

structure TayAcc where
  ok : Bool
  crossings : Nat
  valLb : Nat
  gb3 : GradB3
  gb5 : GradB5
  gb7 : GradB7
  hl1 : HessL1
  hl2 : HessL2

def emptyGradB3 : GradB3 := ⟨ACC_BIAS, ACC_BIAS, 0, 0⟩
def emptyGradB5 : GradB5 := ⟨ACC_BIAS, ACC_BIAS, ACC_BIAS, 0, 0, 0⟩
def emptyGradB7 : GradB7 := ⟨ACC_BIAS, ACC_BIAS, ACC_BIAS, 0, 0, 0⟩
def emptyHessL1 : HessL1 := ⟨ACC_BIAS, 0, ACC_BIAS, ACC_BIAS, 0, 0, ACC_BIAS, ACC_BIAS, ACC_BIAS, ACC_BIAS, 0, 0⟩
def emptyHessL2 : HessL2 := ⟨ACC_BIAS, 0, ACC_BIAS, ACC_BIAS, 0, 0, ACC_BIAS, ACC_BIAS, ACC_BIAS, ACC_BIAS, 0, 0,
                             ACC_BIAS, ACC_BIAS, ACC_BIAS, ACC_BIAS, 0, 0, ACC_BIAS, ACC_BIAS, ACC_BIAS, 0, 0, 0⟩
def emptyTayAcc : TayAcc := ⟨true, 0, ACC_BIAS, emptyGradB3, emptyGradB5, emptyGradB7, emptyHessL1, emptyHessL2⟩
def failTayAcc  : TayAcc := ⟨false, 0, 0, emptyGradB3, emptyGradB5, emptyGradB7, emptyHessL1, emptyHessL2⟩

@[inline] def addSameBodyChord (P : Pose8) (b : BodyId) (wx wy : SInt)
    (cr : Nat) (acc : TayAcc) (addVal : SInt) (cradH : Nat) : TayAcc :=
  let wn := normUb (Nat.mul wx.mag LIFT) (Nat.mul wy.mag LIFT)
  let (rwx, rwy) := rotVec P b wx wy
  match b with
  | .b3 =>
    let g := acc.gb3
    ⟨true, cr, bAddS acc.valLb addVal,
      ⟨bAddSMul g.g0 rwy W_INT, bSubSMul g.g1 rwx W_INT, g.ge0, g.ge1⟩,
      acc.gb5, acc.gb7, acc.hl1, acc.hl2⟩
  | .b5 =>
    let g := acc.gb5
    let h := acc.hl1
    let hrwE := Nat.add (ceilDivPos (Nat.mul wn P.hphi2) W_INT) EPS_ROT
    let hrwW := Nat.mul hrwE W_INT
    let tcr := sCross P.tx2 P.ty2 rwx rwy
    let tdot := sAdd (sMul P.tx2 rwx) (sMul P.ty2 rwy)
    ⟨true, cr, Nat.sub (bAddS acc.valLb addVal) (Nat.mul P.tn2 EPS_ROT),
      acc.gb3,
      ⟨bAddSMul g.g2 rwy W_INT, bSubSMul g.g3 rwx W_INT, bAddS g.g4 tdot,
       Nat.add g.ge2 (Nat.mul EPS_ROT W_INT), Nat.add g.ge3 (Nat.mul EPS_ROT W_INT),
       Nat.add g.ge4 (Nat.mul P.tn2 EPS_ROT)⟩,
      acc.gb7,
      ⟨bSubS h.h44 tcr, Nat.add h.r44 cradH,
       bAddSMul h.h24 rwx W_INT, bAddSMul h.h34 rwy W_INT,
       Nat.add h.r24 hrwW, Nat.add h.r34 hrwW,
       h.h03, h.h12, h.h04, h.h14, h.r04, h.r14⟩,
      acc.hl2⟩
  | .b7 =>
    let g := acc.gb7
    let h := acc.hl2
    let hrwE := Nat.add (ceilDivPos (Nat.mul wn P.hphi3) W_INT) EPS_ROT
    let hrwW := Nat.mul hrwE W_INT
    let tcr := sCross P.tx3 P.ty3 rwx rwy
    let tdot := sAdd (sMul P.tx3 rwx) (sMul P.ty3 rwy)
    ⟨true, cr, Nat.sub (bAddS acc.valLb addVal) (Nat.mul P.tn3 EPS_ROT),
      acc.gb3, acc.gb5,
      ⟨bAddSMul g.g5 rwy W_INT, bSubSMul g.g6 rwx W_INT, bAddS g.g7 tdot,
       Nat.add g.ge5 (Nat.mul EPS_ROT W_INT), Nat.add g.ge6 (Nat.mul EPS_ROT W_INT),
       Nat.add g.ge7 (Nat.mul P.tn3 EPS_ROT)⟩,
      acc.hl1,
      ⟨bSubS h.h77 tcr, Nat.add h.r77 cradH,
       bAddSMul h.h57 rwx W_INT, bAddSMul h.h67 rwy W_INT,
       Nat.add h.r57 hrwW, Nat.add h.r67 hrwW,
       h.h06, h.h15, h.h07, h.h17, h.r07, h.r17,
       h.h26, h.h35, h.h27, h.h37, h.r27, h.r37,
       h.h45, h.h46, h.h47, h.r45, h.r46, h.r47⟩⟩
  | .d => acc

@[inline] def sameBodyCrad (P : Pose8) (b : BodyId) (wx wy : SInt) : Nat :=
  let wn := normUb (Nat.mul wx.mag LIFT) (Nat.mul wy.mag LIFT)
  match b with
  | .b3 => Nat.mul wn P.hxy1
  | .b5 =>
    let hrwE := Nat.add (ceilDivPos (Nat.mul wn P.hphi2) W_INT) EPS_ROT
    Nat.add (Nat.add (Nat.mul P.tn2 hrwE) (Nat.mul (Nat.add wn EPS_ROT) P.hxy2)) (Nat.mul P.hxy2 hrwE)
  | .b7 =>
    let hrwE := Nat.add (ceilDivPos (Nat.mul wn P.hphi3) W_INT) EPS_ROT
    Nat.add (Nat.add (Nat.mul P.tn3 hrwE) (Nat.mul (Nat.add wn EPS_ROT) P.hxy3)) (Nat.mul P.hxy3 hrwE)
  | .d => 0

def evalEdge8 (P : Pose8) (lk : LeafK) (it1 it2 : Nat) (acc : TayAcc) : TayAcc :=
  if !acc.ok then acc else
  let (b1, a1, m1) := unpackItem it1
  let (b2, a2, _) := unpackItem it2
  let n1 := bodyLen b1
  let n2 := bodyLen b2
  if !(bodyAllowed lk b1) || !(bodyAllowed lk b2) || Nat.ble n1 a1 || Nat.ble n1 m1 || Nat.ble n2 a2 then
    failTayAcc
  else
  let idx1 := Nat.mod (Nat.add a1 m1) n1
  let p1 := bodyGet b1 idx1
  let (rq1x, rq1y) := rotVec P b1 p1.qx p1.qy
  let (Xx, Xy) := addTrans P b1 rq1x rq1y
  let Xn := normUb Xx.mag Xy.mag
  let acc1 : TayAcc :=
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
        let eps1 := match b1 with | .b5 | .b7 => EPS_ROT | _ => 0
        let runRad := Nat.mul (Nat.add (Nat.add (normUb xs.mag ys.mag) Xn) eps1) eps1
        if !(sPosGt (sCross xs ys Xx Xy) runRad) then failTayAcc
        else if !(Nat.beq eps1 0) && (Nat.ble ys.mag eps1 || Nat.ble Xy.mag eps1) then failTayAcc
        else
          let cr := if !(hpInt xs ys) && hpInt Xx Xy then Nat.add acc.crossings 1 else acc.crossings
          let wx := sSub p1.qx pS.qx
          let wy := sSub p1.qy pS.qy
          let (rwx, rwy) := rotVec P b1 wx wy
          let tcr := match b1 with
            | .b3 => sCross P.tx1 P.ty1 rwx rwy
            | .b5 => sCross P.tx2 P.ty2 rwx rwy
            | .b7 => sCross P.tx3 P.ty3 rwx rwy
            | .d  => sZero
          let crad := sameBodyCrad P b1 wx wy
          addSameBodyChord P b1 wx wy cr acc (sAdd (sPos ps) tcr) crad
  if !acc1.ok then failTayAcc else
  let p2 := bodyGet b2 a2
  let (rq2x, rq2y) := rotVec P b2 p2.qx p2.qy
  let (Yx, Yy) := addTrans P b2 rq2x rq2y
  let eps1 := match b1 with | .b5 | .b7 => EPS_ROT | _ => 0
  let eps2 := match b2 with | .b5 | .b7 => EPS_ROT | _ => 0
  if (!(Nat.beq eps1 0) && Nat.ble Xy.mag eps1) || (!(Nat.beq eps2 0) && Nat.ble Yy.mag eps2) then
    failTayAcc
  else
  let cr2 := if !(hpInt Xx Xy) && hpInt Yx Yy then Nat.add acc1.crossings 1 else acc1.crossings
  let sameNonDisk := match b1, b2 with | .b3, .b3 | .b5, .b5 | .b7, .b7 => true | _, _ => false
  if sameNonDisk then
    let axb := sMulNat (sCross p1.qx p1.qy p2.qx p2.qy) LIFT2
    let wx := sSub p2.qx p1.qx
    let wy := sSub p2.qy p1.qy
    let (rwx, rwy) := rotVec P b1 wx wy
    let tcr := match b1 with
      | .b3 => sCross P.tx1 P.ty1 rwx rwy
      | .b5 => sCross P.tx2 P.ty2 rwx rwy
      | .b7 => sCross P.tx3 P.ty3 rwx rwy
      | .d  => sZero
    let cv := sAdd axb tcr
    let crad := sameBodyCrad P b1 wx wy
    if !(sPosGt cv crad) then failTayAcc
    else addSameBodyChord P b1 wx wy cr2 acc1 cv crad
  else
    let q1n := match b1 with | .d => 0 | _ => Nat.mul p1.qr LIFT
    let q2n := match b2 with | .d => 0 | _ => Nat.mul p2.qr LIFT
    let rd1 := match b1 with | .b5 => Nat.add (ceilDivPos (Nat.mul q1n P.hphi2) W_INT) EPS_ROT
                             | .b7 => Nat.add (ceilDivPos (Nat.mul q1n P.hphi3) W_INT) EPS_ROT
                             | _ => 0
    let rd2 := match b2 with | .b5 => Nat.add (ceilDivPos (Nat.mul q2n P.hphi2) W_INT) EPS_ROT
                             | .b7 => Nat.add (ceilDivPos (Nat.mul q2n P.hphi3) W_INT) EPS_ROT
                             | _ => 0
    let rX := match b1 with | .d => 0 | .b3 => P.hxy1 | .b5 => Nat.add P.hxy2 rd1 | .b7 => Nat.add P.hxy3 rd1
    let rY := match b2 with | .d => 0 | .b3 => P.hxy1 | .b5 => Nat.add P.hxy2 rd2 | .b7 => Nat.add P.hxy3 rd2
    let Yn := normUb Yx.mag Yy.mag
    let cv := sCross Xx Xy Yx Yy
    let crad := Nat.add (Nat.add (Nat.mul Xn rY) (Nat.mul Yn rX)) (Nat.mul rX rY)
    if !(sPosGt cv crad) then failTayAcc else
    let valErr := Nat.add (Nat.add (Nat.mul Xn eps2) (Nat.mul Yn eps1)) (Nat.mul eps1 eps2)
    let val' := Nat.sub (Nat.add acc1.valLb cv.mag) valErr
    let gb3' := match b1, b2 with
      | .b3, _ => let g := acc1.gb3
                  ⟨bAddSMul g.g0 Yy W_INT, bSubSMul g.g1 Yx W_INT,
                   Nat.add g.ge0 (Nat.mul W_INT eps2), Nat.add g.ge1 (Nat.mul W_INT eps2)⟩
      | _, .b3 => let g := acc1.gb3
                  ⟨bSubSMul g.g0 Xy W_INT, bAddSMul g.g1 Xx W_INT,
                   Nat.add g.ge0 (Nat.mul W_INT eps1), Nat.add g.ge1 (Nat.mul W_INT eps1)⟩
      | _, _ => acc1.gb3
    let gb5' := match b1, b2 with
      | .b5, _ =>
        let g := acc1.gb5
        let q1e := Nat.add q1n EPS_ROT
        let ePhi := Nat.add (Nat.add (Nat.mul q1e eps2) (Nat.mul Yn EPS_ROT)) (Nat.mul EPS_ROT eps2)
        ⟨bAddSMul g.g2 Yy W_INT, bSubSMul g.g3 Yx W_INT,
         bSubS (bSubS g.g4 (sMul rq1y Yy)) (sMul rq1x Yx),
         Nat.add g.ge2 (Nat.mul W_INT eps2), Nat.add g.ge3 (Nat.mul W_INT eps2), Nat.add g.ge4 ePhi⟩
      | _, .b5 =>
        let g := acc1.gb5
        let q2e := Nat.add q2n EPS_ROT
        let ePhi := Nat.add (Nat.add (Nat.mul Xn EPS_ROT) (Nat.mul q2e eps1)) (Nat.mul eps1 EPS_ROT)
        ⟨bSubSMul g.g2 Xy W_INT, bAddSMul g.g3 Xx W_INT,
         bAddS (bAddS g.g4 (sMul Xx rq2x)) (sMul Xy rq2y),
         Nat.add g.ge2 (Nat.mul W_INT eps1), Nat.add g.ge3 (Nat.mul W_INT eps1), Nat.add g.ge4 ePhi⟩
      | _, _ => acc1.gb5
    let gb7' := match b1, b2 with
      | .b7, _ =>
        let g := acc1.gb7
        let q1e := Nat.add q1n EPS_ROT
        let ePhi := Nat.add (Nat.add (Nat.mul q1e eps2) (Nat.mul Yn EPS_ROT)) (Nat.mul EPS_ROT eps2)
        ⟨bAddSMul g.g5 Yy W_INT, bSubSMul g.g6 Yx W_INT,
         bSubS (bSubS g.g7 (sMul rq1y Yy)) (sMul rq1x Yx),
         Nat.add g.ge5 (Nat.mul W_INT eps2), Nat.add g.ge6 (Nat.mul W_INT eps2), Nat.add g.ge7 ePhi⟩
      | _, .b7 =>
        let g := acc1.gb7
        let q2e := Nat.add q2n EPS_ROT
        let ePhi := Nat.add (Nat.add (Nat.mul Xn EPS_ROT) (Nat.mul q2e eps1)) (Nat.mul eps1 EPS_ROT)
        ⟨bSubSMul g.g5 Xy W_INT, bAddSMul g.g6 Xx W_INT,
         bAddS (bAddS g.g7 (sMul Xx rq2x)) (sMul Xy rq2y),
         Nat.add g.ge5 (Nat.mul W_INT eps1), Nat.add g.ge6 (Nat.mul W_INT eps1), Nat.add g.ge7 ePhi⟩
      | _, _ => acc1.gb7
    let hl1' := match b1, b2 with
      | .b5, .d | .b5, .b7 =>
        let h := acc1.hl1
        let q1e := Nat.add q1n EPS_ROT
        let rD := Nat.add (Nat.add (Nat.mul q1e rY) (Nat.mul Yn rd1)) (Nat.mul rd1 rY)
        ⟨bAddS h.h44 (sCross (sNeg rq1x) (sNeg rq1y) Yx Yy), Nat.add h.r44 rD,
         h.h24, h.h34, h.r24, h.r34, h.h03, h.h12, h.h04, h.h14, h.r04, h.r14⟩
      | .d, .b5 | .b7, .b5 =>
        let h := acc1.hl1
        let q2e := Nat.add q2n EPS_ROT
        let rD := Nat.add (Nat.add (Nat.mul Xn rd2) (Nat.mul q2e rX)) (Nat.mul rX rd2)
        ⟨bAddS h.h44 (sCross Xx Xy (sNeg rq2x) (sNeg rq2y)), Nat.add h.r44 rD,
         h.h24, h.h34, h.r24, h.r34, h.h03, h.h12, h.h04, h.h14, h.r04, h.r14⟩
      | .b3, .b5 =>
        let h := acc1.hl1
        let q2e := Nat.add q2n EPS_ROT
        let rD := Nat.add (Nat.add (Nat.mul Xn rd2) (Nat.mul q2e rX)) (Nat.mul rX rd2)
        let rW := Nat.mul W_INT rd2
        ⟨bAddS h.h44 (sCross Xx Xy (sNeg rq2x) (sNeg rq2y)), Nat.add h.r44 rD,
         h.h24, h.h34, h.r24, h.r34,
         Nat.add h.h03 W2_INT, Nat.sub h.h12 W2_INT,
         bAddSMul h.h04 rq2x W_INT, bAddSMul h.h14 rq2y W_INT,
         Nat.add h.r04 rW, Nat.add h.r14 rW⟩
      | .b5, .b3 =>
        let h := acc1.hl1
        let q1e := Nat.add q1n EPS_ROT
        let rD := Nat.add (Nat.add (Nat.mul q1e rY) (Nat.mul Yn rd1)) (Nat.mul rd1 rY)
        let rW := Nat.mul W_INT rd1
        ⟨bAddS h.h44 (sCross (sNeg rq1x) (sNeg rq1y) Yx Yy), Nat.add h.r44 rD,
         h.h24, h.h34, h.r24, h.r34,
         Nat.sub h.h03 W2_INT, Nat.add h.h12 W2_INT,
         bSubSMul h.h04 rq1x W_INT, bSubSMul h.h14 rq1y W_INT,
         Nat.add h.r04 rW, Nat.add h.r14 rW⟩
      | _, _ => acc1.hl1
    let hl2' := match b1, b2 with
      | .b7, .d =>
        let h := acc1.hl2
        let q1e := Nat.add q1n EPS_ROT
        let rD := Nat.add (Nat.add (Nat.mul q1e rY) (Nat.mul Yn rd1)) (Nat.mul rd1 rY)
        ⟨bAddS h.h77 (sCross (sNeg rq1x) (sNeg rq1y) Yx Yy), Nat.add h.r77 rD,
         h.h57, h.h67, h.r57, h.r67, h.h06, h.h15, h.h07, h.h17, h.r07, h.r17,
         h.h26, h.h35, h.h27, h.h37, h.r27, h.r37, h.h45, h.h46, h.h47, h.r45, h.r46, h.r47⟩
      | .d, .b7 =>
        let h := acc1.hl2
        let q2e := Nat.add q2n EPS_ROT
        let rD := Nat.add (Nat.add (Nat.mul Xn rd2) (Nat.mul q2e rX)) (Nat.mul rX rd2)
        ⟨bAddS h.h77 (sCross Xx Xy (sNeg rq2x) (sNeg rq2y)), Nat.add h.r77 rD,
         h.h57, h.h67, h.r57, h.r67, h.h06, h.h15, h.h07, h.h17, h.r07, h.r17,
         h.h26, h.h35, h.h27, h.h37, h.r27, h.r37, h.h45, h.h46, h.h47, h.r45, h.r46, h.r47⟩
      | .b3, .b7 =>
        let h := acc1.hl2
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
        let h := acc1.hl2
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
        let h := acc1.hl2
        let q1e := Nat.add q1n EPS_ROT
        let q2e := Nat.add q2n EPS_ROT
        let rD := Nat.add (Nat.add (Nat.mul Xn rd2) (Nat.mul q2e rX)) (Nat.mul rX rd2)
        let rW2 := Nat.mul W_INT rd2
        let rW1 := Nat.mul W_INT rd1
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
        let h := acc1.hl2
        let q1e := Nat.add q1n EPS_ROT
        let q2e := Nat.add q2n EPS_ROT
        let rD := Nat.add (Nat.add (Nat.mul q1e rY) (Nat.mul Yn rd1)) (Nat.mul rd1 rY)
        let rW1 := Nat.mul W_INT rd1
        let rW2 := Nat.mul W_INT rd2
        let r47 := Nat.add (Nat.add (Nat.mul q1e rd2) (Nat.mul q2e rd1)) (Nat.mul rd1 rd2)
        ⟨bAddS h.h77 (sCross (sNeg rq1x) (sNeg rq1y) Yx Yy), Nat.add h.r77 rD,
         h.h57, h.h67, h.r57, h.r67, h.h06, h.h15, h.h07, h.h17, h.r07, h.r17,
         Nat.sub h.h26 W2_INT, Nat.add h.h35 W2_INT,
         bSubSMul h.h27 rq1x W_INT, bSubSMul h.h37 rq1y W_INT,
         Nat.add h.r27 rW1, Nat.add h.r37 rW1,
         bAddSMul h.h45 rq2x W_INT, bAddSMul h.h46 rq2y W_INT,
         bAddS h.h47 (sCross (sNeg rq1y) rq1x (sNeg rq2y) rq2x),
         Nat.add h.r45 rW2, Nat.add h.r46 rW2, Nat.add h.r47 r47⟩
      | _, _ => acc1.hl2
    ⟨true, cr2, val', gb3', gb5', gb7', hl1', hl2'⟩

def evalWitLoop (P : Pose8) (lk : LeafK) (first : Nat) (acc : TayAcc) : List Nat → TayAcc
  | [] => acc
  | [last] => evalEdge8 P lk last first acc
  | a :: b :: rest => evalWitLoop P lk first (evalEdge8 P lk a b acc) (b :: rest)

def accumWeighted (lk : LeafK) (w : Nat) (e a : TayAcc) : TayAcc :=
  let gb3' := ⟨bAddW a.gb3.g0 e.gb3.g0 w, bAddW a.gb3.g1 e.gb3.g1 w,
               Nat.add a.gb3.ge0 (Nat.mul w e.gb3.ge0), Nat.add a.gb3.ge1 (Nat.mul w e.gb3.ge1)⟩
  let gb5' := match lk with
    | .l0 => a.gb5
    | _ => ⟨bAddW a.gb5.g2 e.gb5.g2 w, bAddW a.gb5.g3 e.gb5.g3 w, bAddW a.gb5.g4 e.gb5.g4 w,
            Nat.add a.gb5.ge2 (Nat.mul w e.gb5.ge2), Nat.add a.gb5.ge3 (Nat.mul w e.gb5.ge3), Nat.add a.gb5.ge4 (Nat.mul w e.gb5.ge4)⟩
  let gb7' := match lk with
    | .l2 => ⟨bAddW a.gb7.g5 e.gb7.g5 w, bAddW a.gb7.g6 e.gb7.g6 w, bAddW a.gb7.g7 e.gb7.g7 w,
              Nat.add a.gb7.ge5 (Nat.mul w e.gb7.ge5), Nat.add a.gb7.ge6 (Nat.mul w e.gb7.ge6), Nat.add a.gb7.ge7 (Nat.mul w e.gb7.ge7)⟩
    | _ => a.gb7
  let hl1' := match lk with
    | .l0 => a.hl1
    | _ => ⟨bAddW a.hl1.h44 e.hl1.h44 w, Nat.add a.hl1.r44 (Nat.mul w e.hl1.r44),
            bAddW a.hl1.h24 e.hl1.h24 w, bAddW a.hl1.h34 e.hl1.h34 w,
            Nat.add a.hl1.r24 (Nat.mul w e.hl1.r24), Nat.add a.hl1.r34 (Nat.mul w e.hl1.r34),
            bAddW a.hl1.h03 e.hl1.h03 w, bAddW a.hl1.h12 e.hl1.h12 w,
            bAddW a.hl1.h04 e.hl1.h04 w, bAddW a.hl1.h14 e.hl1.h14 w,
            Nat.add a.hl1.r04 (Nat.mul w e.hl1.r04), Nat.add a.hl1.r14 (Nat.mul w e.hl1.r14)⟩
  let hl2' := match lk with
    | .l2 => ⟨bAddW a.hl2.h77 e.hl2.h77 w, Nat.add a.hl2.r77 (Nat.mul w e.hl2.r77),
              bAddW a.hl2.h57 e.hl2.h57 w, bAddW a.hl2.h67 e.hl2.h67 w,
              Nat.add a.hl2.r57 (Nat.mul w e.hl2.r57), Nat.add a.hl2.r67 (Nat.mul w e.hl2.r67),
              bAddW a.hl2.h06 e.hl2.h06 w, bAddW a.hl2.h15 e.hl2.h15 w,
              bAddW a.hl2.h07 e.hl2.h07 w, bAddW a.hl2.h17 e.hl2.h17 w,
              Nat.add a.hl2.r07 (Nat.mul w e.hl2.r07), Nat.add a.hl2.r17 (Nat.mul w e.hl2.r17),
              bAddW a.hl2.h26 e.hl2.h26 w, bAddW a.hl2.h35 e.hl2.h35 w,
              bAddW a.hl2.h27 e.hl2.h27 w, bAddW a.hl2.h37 e.hl2.h37 w,
              Nat.add a.hl2.r27 (Nat.mul w e.hl2.r27), Nat.add a.hl2.r37 (Nat.mul w e.hl2.r37),
              bAddW a.hl2.h45 e.hl2.h45 w, bAddW a.hl2.h46 e.hl2.h46 w,
              bAddW a.hl2.h47 e.hl2.h47 w,
              Nat.add a.hl2.r45 (Nat.mul w e.hl2.r45), Nat.add a.hl2.r46 (Nat.mul w e.hl2.r46),
              Nat.add a.hl2.r47 (Nat.mul w e.hl2.r47)⟩
    | _ => a.hl2
  ⟨a.ok, a.crossings, bAddW a.valLb e.valLb w, gb3', gb5', gb7', hl1', hl2'⟩

def evalComboLoop (P : Pose8) (lk : LeafK) (wsum : Nat) (acc : TayAcc) : List WWit → Bool × Nat × TayAcc
  | [] => (true, wsum, acc)
  | ww :: rest =>
    if Nat.beq ww.w 0 || !(Nat.ble ww.items.length 64) then (false, 0, acc)
    else match ww.items with
    | [] | [_] => (false, 0, acc)
    | first :: _ =>
      let ev := evalWitLoop P lk first emptyTayAcc ww.items
      if !ev.ok || !(Nat.beq ev.crossings 1) then (false, 0, acc)
      else evalComboLoop P lk (Nat.add wsum ww.w) (accumWeighted lk ww.w ev acc) rest

@[inline] def applyDiagTerm (val : Nat) (gk : Nat) (gek hk : Nat) (hkk : Nat) (rkk : Nat) : Nat :=
  if Nat.beq hk 0 then val else
  let Gk := Nat.add (bAbs gk) gek
  let a2Pos := Nat.add ACC_BIAS rkk
  if !(Nat.ble hkk a2Pos) then
    let a2m := Nat.sub hkk a2Pos
    if !(Nat.ble (Nat.mul a2m hk) (Nat.mul Gk W_INT)) then
      Nat.sub val (ceilDivPos (Nat.mul Gk Gk) (Nat.mul 2 a2m))
    else
      let lin := ceilDivPos (Nat.mul Gk hk) W_INT
      let gain := Nat.div (Nat.mul a2m (Nat.mul hk hk)) (Nat.mul 2 W2_INT)
      Nat.sub (Nat.add val gain) lin
  else
    let a2m := Nat.sub a2Pos hkk
    let lin := ceilDivPos (Nat.mul Gk hk) W_INT
    let loss := ceilDivPos (Nat.mul a2m (Nat.mul hk hk)) (Nat.mul 2 W2_INT)
    Nat.sub val (Nat.add lin loss)

@[inline] def offDrop (hkl : Nat) (rkl hk hl : Nat) : Nat :=
  let coef := Nat.add (bAbs hkl) rkl
  if Nat.beq coef 0 || Nat.beq hk 0 || Nat.beq hl 0 then 0
  else ceilDivPos (Nat.mul coef (Nat.mul hk hl)) W2_INT

def finishTaylor (P : Pose8) (lk : LeafK) (wsum : Nat) (c : TayAcc) : Bool :=
  let d0 := ceilDivPos (Nat.mul (Nat.add (bAbs c.gb3.g0) c.gb3.ge0) P.h0) W_INT
  let d1 := ceilDivPos (Nat.mul (Nat.add (bAbs c.gb3.g1) c.gb3.ge1) P.h1) W_INT
  let d2 := match lk with | .l0 => 0 | _ => ceilDivPos (Nat.mul (Nat.add (bAbs c.gb5.g2) c.gb5.ge2) P.h2) W_INT
  let d3 := match lk with | .l0 => 0 | _ => ceilDivPos (Nat.mul (Nat.add (bAbs c.gb5.g3) c.gb5.ge3) P.h3) W_INT
  let d5 := match lk with | .l2 => ceilDivPos (Nat.mul (Nat.add (bAbs c.gb7.g5) c.gb7.ge5) P.h5) W_INT | _ => 0
  let d6 := match lk with | .l2 => ceilDivPos (Nat.mul (Nat.add (bAbs c.gb7.g6) c.gb7.ge6) P.h6) W_INT | _ => 0
  let v1 := match lk with | .l0 => c.valLb | _ => applyDiagTerm c.valLb c.gb5.g4 c.gb5.ge4 P.h4 c.hl1.h44 c.hl1.r44
  let v2 := match lk with | .l2 => applyDiagTerm v1 c.gb7.g7 c.gb7.ge7 P.h7 c.hl2.h77 c.hl2.r77 | _ => v1
  let off1 := match lk with
    | .l0 => 0
    | _ =>
      let h := c.hl1
      Nat.add (Nat.add (offDrop h.h24 h.r24 P.h2 P.h4) (offDrop h.h34 h.r34 P.h3 P.h4))
        (Nat.add (Nat.add (offDrop h.h03 0 P.h0 P.h3) (offDrop h.h12 0 P.h1 P.h2))
          (Nat.add (offDrop h.h04 h.r04 P.h0 P.h4) (offDrop h.h14 h.r14 P.h1 P.h4)))
  let off2 := match lk with
    | .l2 =>
      let h := c.hl2
      let pA := Nat.add (offDrop h.h57 h.r57 P.h5 P.h7) (offDrop h.h67 h.r67 P.h6 P.h7)
      let pB := Nat.add (offDrop h.h06 0 P.h0 P.h6) (offDrop h.h15 0 P.h1 P.h5)
      let pC := Nat.add (offDrop h.h07 h.r07 P.h0 P.h7) (offDrop h.h17 h.r17 P.h1 P.h7)
      let pD := Nat.add (offDrop h.h26 0 P.h2 P.h6) (offDrop h.h35 0 P.h3 P.h5)
      let pE := Nat.add (offDrop h.h27 h.r27 P.h2 P.h7) (offDrop h.h37 h.r37 P.h3 P.h7)
      let pF := Nat.add (offDrop h.h45 h.r45 P.h4 P.h5) (offDrop h.h46 h.r46 P.h4 P.h6)
      Nat.add (Nat.add (Nat.add pA pB) (Nat.add pC pD)) (Nat.add (Nat.add pE pF) (offDrop h.h47 h.r47 P.h4 P.h7))
    | _ => 0
  let dropAll := Nat.add (Nat.add (Nat.add d0 d1) (Nat.add d2 d3)) (Nat.add (Nat.add d5 d6) (Nat.add off1 off2))
  Nat.ble (Nat.add ACC_BIAS (Nat.add (Nat.mul TARGET_2A_W2 wsum) dropAll)) v2

def checkTaylorLeaf (P : Pose8) (lk : LeafK) (ws : List WWit) : Bool :=
  match ws with
  | [] => false
  | [ww] =>
    if Nat.beq ww.w 0 || !(Nat.ble ww.items.length 64) then false
    else match ww.items with
    | [] | [_] => false
    | first :: _ =>
      let ev := evalWitLoop P lk first emptyTayAcc ww.items
      if !ev.ok || !(Nat.beq ev.crossings 1) then false
      else finishTaylor P lk 1 ev
  | _ =>
    let (ok, wsum, c) := evalComboLoop P lk 0 emptyTayAcc ws
    if !ok || Nat.beq wsum 0 || !(Nat.ble wsum 1024) then false
    else finishTaylor P lk wsum c

@[inline] def minAbsBiased (lo hi : Nat) : Nat :=
  if Nat.ble BOX_BIAS lo then Nat.sub lo BOX_BIAS
  else if Nat.ble hi BOX_BIAS then Nat.sub BOX_BIAS hi
  else 0

@[inline] def checkWedgeBox (_l0 l1 h0 _h1 : Nat) : Bool :=
  if Nat.ble l1 BOX_BIAS || !(Nat.ble BOX_BIAS h0) then false
  else
    let x1 := Nat.sub h0 BOX_BIAS
    let y0 := Nat.sub l1 BOX_BIAS
    Nat.ble (Nat.add (Nat.mul 3 (Nat.mul x1 x1)) 1) (Nat.mul y0 y0)

@[inline] def checkCutBox (l0 l1 l2 l3 l5 l6 h0 h1 h2 h3 h5 h6 : Nat) : Bool :=
  let r3 := let mx := minAbsBiased l0 h0; let my := minAbsBiased l1 h1; Nat.add (Nat.mul mx mx) (Nat.mul my my)
  let r5 := let mx := minAbsBiased l2 h2; let my := minAbsBiased l3 h3; Nat.add (Nat.mul mx mx) (Nat.mul my my)
  let r7 := let mx := minAbsBiased l5 h5; let my := minAbsBiased l6 h6; Nat.add (Nat.mul mx mx) (Nat.mul my my)
  Nat.ble (Nat.mul R3_INT R3_INT) r3 ||
  Nat.ble (Nat.mul R5_INT R5_INT) r5 ||
  Nat.ble (Nat.mul R7_INT R7_INT) r7

def checkTree (l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 : Nat) : CertTree → Bool
  | .leaf .wedge _ => checkWedgeBox l0 l1 h0 h1
  | .leaf .cut _   => checkCutBox l0 l1 l2 l3 l5 l6 h0 h1 h2 h3 h5 h6
  | .leaf lk ws    =>
    Nat.beq (Nat.mod (Nat.sub h0 l0) 2) 0 && Nat.beq (Nat.mod (Nat.sub h1 l1) 2) 0 &&
    Nat.beq (Nat.mod (Nat.sub h2 l2) 2) 0 && Nat.beq (Nat.mod (Nat.sub h3 l3) 2) 0 &&
    Nat.beq (Nat.mod (Nat.sub h4 l4) 2) 0 && Nat.beq (Nat.mod (Nat.sub h5 l5) 2) 0 &&
    Nat.beq (Nat.mod (Nat.sub h6 l6) 2) 0 && Nat.beq (Nat.mod (Nat.sub h7 l7) 2) 0 &&
    checkTaylorLeaf (mkPose8 l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7) lk ws
  | .split d left right =>
    match d with
    | .d0 => let m := Nat.div (Nat.add l0 h0) 2
             checkTree l0 l1 l2 l3 l4 l5 l6 l7 m  h1 h2 h3 h4 h5 h6 h7 left &&
             checkTree m  l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 right
    | .d1 => let m := Nat.div (Nat.add l1 h1) 2
             checkTree l0 l1 l2 l3 l4 l5 l6 l7 h0 m  h2 h3 h4 h5 h6 h7 left &&
             checkTree l0 m  l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 right
    | .d2 => let m := Nat.div (Nat.add l2 h2) 2
             checkTree l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 m  h3 h4 h5 h6 h7 left &&
             checkTree l0 l1 m  l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 right
    | .d3 => let m := Nat.div (Nat.add l3 h3) 2
             checkTree l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 m  h4 h5 h6 h7 left &&
             checkTree l0 l1 l2 m  l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 right
    | .d4 => let m := Nat.div (Nat.add l4 h4) 2
             checkTree l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 m  h5 h6 h7 left &&
             checkTree l0 l1 l2 l3 m  l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 right
    | .d5 => let m := Nat.div (Nat.add l5 h5) 2
             checkTree l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 m  h6 h7 left &&
             checkTree l0 l1 l2 l3 l4 m  l6 l7 h0 h1 h2 h3 h4 h5 h6 h7 right
    | .d6 => let m := Nat.div (Nat.add l6 h6) 2
             checkTree l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 m  h7 left &&
             checkTree l0 l1 l2 l3 l4 l5 m  l7 h0 h1 h2 h3 h4 h5 h6 h7 right
    | .d7 => let m := Nat.div (Nat.add l7 h7) 2
             checkTree l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 h6 m  left &&
             checkTree l0 l1 l2 l3 l4 l5 l6 m  h0 h1 h2 h3 h4 h5 h6 h7 right

end C13b
