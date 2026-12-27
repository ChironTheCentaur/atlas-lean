/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24B_3.CutTab
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FExSide

/-!
# The all-tight chart of type 000 of `F27_24B_3` in the sums of marks

Every side at its cap and every mark free. With `ū` the mark cap, `y e = (u i + u j) / (2 ū)` for the
side `e = {i, j}` lies in `[0, 1]`, the cosine of the side is `b + 2 ū w · y e`, and the mark at the
vertex common to two sides is `ū (y + y' − y'')`. By symmetry `y 0 ≤ y 1 ≤ y 2`, and four boxes in `y`
cover that part of the domain. On each the tree uses one inequality `g ≥ 0` true on the domain.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2b.Cut.F27_24B_3.SideTab

open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.FastFEx
open D4Packing.CasePairs.T2b.F27_24B_3 D4Packing.CasePairs.T2b.Triples.F27_24B_3.Tab

/-- A box in the scaled sums `y`. -/
structure Box where
  /-- the lower corner -/
  lo : Fin 3 → ℚ
  /-- the upper corner -/
  hi : Fin 3 → ℚ

/-- The affine expression `c + Σ a e · y e` at the point of the box with cube coordinates `v`. -/
def aff (B : Box) (c : ℚ) (a : Fin 3 → ℚ) : QE :=
  .add (.add (.add (.q (c + a 0 * B.lo 0 + a 1 * B.lo 1 + a 2 * B.lo 2))
    (.mul (.q (a 0 * (B.hi 0 - B.lo 0))) (.v 0)))
    (.mul (.q (a 1 * (B.hi 1 - B.lo 1))) (.v 1)))
    (.mul (.q (a 2 * (B.hi 2 - B.lo 2))) (.v 2))

/-- The signs of `y` in the mark at the vertex `a` (the sides are `01, 02, 12`). -/
def sg (a : Fin 3) : Fin 3 → ℚ := ![![1, 1, -1], ![1, -1, 1], ![-1, 1, 1]] a

/-- The marks. -/
def U (B : Box) (a : Fin 3) : QE := aff B 0 fun e => ubar 0 * sg a e

/-- The cosines: every side at its cap. -/
def X (B : Box) (e : Fin 3) : QE :=
  .add (.q (bQ 0 0 + 2 * ubar 0 * wQ 0 0 * B.lo e))
    (.mul (.q (2 * ubar 0 * wQ 0 0 * (B.hi e - B.lo e))) (.v e.val))

/-- `u 0 · u 1 · u 2 / ū ^ 3`, which is `≥ 0` on the domain. -/
def gU (B : Box) : QE := .mul (aff B 0 (sg 0)) (.mul (aff B 0 (sg 1)) (aff B 0 (sg 2)))
/-- `1 − u 2 / ū`. -/
def gV (B : Box) : QE := aff B 1 fun e => - sg 2 e
/-- `1 − u 0 − u 1 − u 2`. -/
def gS (B : Box) : QE := aff B 1 fun _ => - ubar 0

/-- The four boxes. -/
def bx (i : Fin 4) : Box :=
  ![⟨![0, 0, 0], ![1/2, 1/2, 1]⟩, ⟨![0, 1/2, 1/2], ![1/2, 1, 1]⟩,
    ⟨![1/2, 1/2, 1/2], ![3/4, 1, 1]⟩, ⟨![3/4, 3/4, 3/4], ![1, 1, 1]⟩] i

/-- The inequality used on each box. -/
def gg (i : Fin 4) : QE := ![gU (bx 0), gV (bx 1), gV (bx 2), gS (bx 3)] i

/-- The Legendre indices at which the pieces are split. -/
def splits : List ℕ := [8, 4]

/-- The fast pieces of `L − rowT` on a box. -/
def spieces (i : Fin 4) : List FEx :=
  FExSide.piecesS CutTab.P fastTab ubar t000 (CutTab.L t000) (U (bx i)) (X (bx i))

/-- The pieces as bound. -/
def fpieces (i : Fin 4) : List FEx := FExBridge.splitAll splits (spieces i)

/-- The decidable side conditions of a box. -/
def fOK (i : Fin 4) : Bool :=
  FExBridge.chartFExOK CutTab.P fastTab t000 (CutTab.L t000) (fun _ => none) ∅ &&
    FExSide.sideOK CutTab.P ubar t000 (U (bx i)) (X (bx i)) && (spieces i).all FExBridge.g3ok

end D4Packing.CasePairs.T2b.Cut.F27_24B_3.SideTab
