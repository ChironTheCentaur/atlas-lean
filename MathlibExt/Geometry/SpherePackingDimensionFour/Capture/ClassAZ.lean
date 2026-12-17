/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassAEnc

/-!
# The class A matrix in integer arithmetic

The groups of `RM Bst P D` (`rmGrps`) with every coefficient multiplied by a common `K`, computed
from the encoded row data in integers only (`rmGrpsZ`). The vectors `w = ∑ K cᵢ vᵢ` of the groups
are packed (`grpWZ`), routed by the coordinate vectors of `u` (`VE.keys`) into one accumulator per
coordinate vector (`Acc`), and the rows of `K ∑ c u vᵗ` are read off (`rowsZ`).
-/

@[expose] public section

namespace SpherePackingDimensionFour.Capture

/-- The scale data of a row: `K` and the integer factors `K / (den · …)` of each kind of term. -/
structure SC where
  /-- The common scale `K`. -/
  K : ℕ
  /-- `K / (dP k_F²)`. -/
  qP : ℕ
  /-- `K / (dZ k_F)`. -/
  qZ : ℕ
  /-- `K / dC`. -/
  qC : ℕ
  /-- `K / (16 dL)`. -/
  qL : ℕ
  /-- `K γ`. -/
  zG : ℤ
  /-- `K ŝ`. -/
  zS : ℤ
  /-- `K ŝ / 4`. -/
  zS4 : ℤ

/-- A group with integer coefficients. -/
abbrev GrpZ := VE × List (ℤ × VE)

/-- The items of a `Z̃` term: `(−K Z̃_ij / k_F, X_{p i, p j})`, from the rows of `Z̃` and the list
of `p`. -/
def zsItemsZ (q : ℕ) (rows : List (List ℕ)) (pl : List ℕ) : List (ℤ × VE) :=
  (rows.zip pl).flatMap fun r => (r.1.zip pl).map fun x =>
    (-(zzI x.1 * q), VE.xv (fin24 r.2) (fin24 x.2))

/-- The groups of `−μ · link_{ij}`, scaled (`z = K μ / (16 q)`, `q = qL`). -/
def linkGrpsZ (q : ℕ) (l : ℕ × ℕ × ℕ) : List GrpZ :=
  let i := fin24 l.1; let j := fin24 l.2.1; let z := zzI l.2.2 * q
  if i = j then
    [(VE.al i, [(-(16 * z), VE.e0), (4 * z, VE.al i)])] ++
      (List.finRange 3).map fun a => (VE.cv i a, [(4 * z, VE.cv i a)])
  else
    [(VE.xv i j, [(-(16 * z), VE.e0)]), (VE.al j, [(-z, VE.utau8 j i)]),
      (VE.al i, [(-z, VE.utau8 i j), (z * uu4 i j, VE.al j)])] ++
      (List.finRange 3).map fun a =>
        (VE.cv i a, (List.finRange 3).map fun b => (z * ff4 i a j b, VE.cv j b))

/-- All groups of `K · RM Bst P D`, in integers. -/
def rmGrpsZ (Z : PZ) (C : SC) (E : RowEnc) : List GrpZ :=
  (VE.e0, [(C.zG, VE.e0)]) :: (VE.tg, [(-(C.K : ℤ), VE.e0)]) :: (VE.e0, [(C.zS, VE.e0)]) ::
  ((List.finRange 24).flatMap fun r => (List.finRange 3).map fun a =>
      (VE.cv r a, [(C.zS4, VE.cv r a)])) ++
  ((List.finRange 24).map fun r => (VE.al r, [(C.zS, VE.al r)])) ++
  (pairs24.filterMap fun p =>
    if p.1 < p.2 then some (VE.xv p.1 p.2, [(C.zS, VE.xv p.1 p.2)]) else none) ++
  (E.pg.map fun g => (fVE Z (nameOf g.1),
    g.2.map fun x => (-(zzI x.2 * C.qP), fVE Z (nameOf x.1)))) ++
  (E.zs.map fun z => (fVE Z (nameOf z.1),
    zsItemsZ C.qZ (E.zt.getD z.2.2 []) (g0Tab.getD z.2.1 []))) ++
  (E.cs.flatMap fun w => [(VE.al (fin24 w.1), [(-(zzI w.2.2 * C.qC), VE.al (fin24 w.2.1))]),
      (VE.xv (fin24 w.1) (fin24 w.2.1), [(zzI w.2.2 * C.qC, VE.xv (fin24 w.1) (fin24 w.2.1))])]) ++
  E.lk.flatMap (linkGrpsZ C.qL)

/-- The pair `(z, 0)` or `(0, −z)`. -/
def npOf (z : ℤ) : NP := if 0 ≤ z then (z.toNat, 0) else (0, (-z).toNat)

namespace VE

/-- `z · pk S v`. -/
def pkS (S : ℕ) (z : ℤ) : VE → NP
  | e0 => npOf z
  | al r => (npOf z).shl (S * (67 + r))
  | xv i j => (npOf z).shl (S * xPos i j)
  | v => NP.smul z (v.pkP S)

/-- The coordinate vectors of a combination with their coefficients: `ixToNat` for `1`, `α`, `X`,
and `367 + 3j + a` for the row `(j, a)` of `2·Bst`. -/
def keys : VE → List (ℕ × ℤ)
  | e0 => [(0, 1)]
  | al r => [(67 + r, 1)]
  | xv i j => [(xPos i j, 1)]
  | cv j a => [(367 + 3 * j + a, 1)]
  | add u v => keys u ++ keys v
  | smul c u => (keys u).map fun x => (x.1, c * x.2)

end VE

/-- `pk S (∑ zᵢ vᵢ)`. -/
def grpWZ (S : ℕ) : List (ℤ × VE) → NP
  | [] => (0, 0)
  | x :: xs => (x.2.pkS S x.1).add (grpWZ S xs)

/-- A binary tree of accumulators, one leaf per key. -/
inductive Acc
  /-- A leaf. -/
  | leaf (x : NP)
  /-- A node. -/
  | node (l r : Acc)

namespace Acc

/-- The zero tree of depth `d`. -/
def zero : ℕ → Acc
  | 0 => leaf (0, 0)
  | d + 1 => node (zero d) (zero d)

/-- Add `x` to the leaf of key `k` (bits of `k` from the top, depth `d`). -/
def ins (x : NP) : ℕ → ℕ → Acc → Acc
  | _, _, leaf y => leaf (y.add x)
  | 0, _, t => t
  | d + 1, k, node l r => if k / 2 ^ d % 2 = 0 then node (ins x d k l) r else node l (ins x d k r)

/-- The leaves, in order. -/
def toList : Acc → List NP
  | leaf x => [x]
  | node l r => toList l ++ toList r

end Acc

/-- Route the terms `c · w` of one group. -/
def routeGrp (S : ℕ) (t : Acc) (g : GrpZ) : Acc :=
  let W := grpWZ S g.2
  (g.1.keys).foldl (fun t k => Acc.ins (NP.smul k.2 W) 9 k.1 t) t

/-- The accumulators of all groups: leaf `k` is the pack of `∑ c u_k w` over the groups. -/
def accOf (S : ℕ) (gs : List GrpZ) : List NP :=
  (gs.foldl (routeGrp S) (Acc.zero 9)).toList

end SpherePackingDimensionFour.Capture
