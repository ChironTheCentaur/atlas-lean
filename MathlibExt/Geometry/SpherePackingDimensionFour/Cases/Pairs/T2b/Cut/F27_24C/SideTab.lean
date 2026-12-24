/-
Copyright (c) 2026 ATLAS contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2b.Cut.F27_24C.CutTab
public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.T2a.FExSide

/-!
# The all-tight chart of type 001 of `F27_24C` in sums of marks

Every side at its cap and every mark free. The marks `u 0`, `u 1` are of class 0 and
`u 2` of class 1. With `κ = w 1 0 / w 0 1`, the cosines are affine in one each of
`y 0 = u 0 + u 1`, `y 1 = u 0 + κ u 2`, `y 2 = u 1 + κ u 2`. By symmetry `u 0 ≤ u 1`, that is
`y 1 ≤ y 2`, and four boxes in `y` cover that part of the domain. On each the tree uses one
inequality `g ≥ 0` true on the domain.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.CasePairs.T2b.Cut.F27_24C.SideTab

open D4Packing.CasePairs.Ordinary D4Packing.CasePairs.Ordinary.TripleEx
open D4Packing.CasePairs.T2a D4Packing.CasePairs.T2a.FastFEx
open D4Packing.CasePairs.T2b.F27_24C D4Packing.CasePairs.T2b.Triples.F27_24C.Tab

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

/-- The slope ratio of the two classes. -/
def kap : ℚ := wQ 1 0 / wQ 0 1

/-- The marks as combinations of `y`. -/
def sg (a : Fin 3) : Fin 3 → ℚ :=
  ![![1/2, 1/2, -(1/2)], ![1/2, -(1/2), 1/2], ![-(1/(2 * kap)), 1/(2 * kap), 1/(2 * kap)]] a

/-- The marks. -/
def U (B : Box) (a : Fin 3) : QE := aff B 0 (sg a)

/-- The sides' constants. -/
def sb (e : Fin 3) : ℚ := ![bQ 0 0, bQ 0 1, bQ 0 1] e

/-- The sides' slopes. -/
def sw (e : Fin 3) : ℚ := ![wQ 0 0, wQ 0 1, wQ 0 1] e

/-- The cosines: every side at its cap. -/
def X (B : Box) (e : Fin 3) : QE :=
  .add (.q (sb e + sw e * B.lo e)) (.mul (.q (sw e * (B.hi e - B.lo e))) (.v e.val))

/-- `1 − u 2 / ū 1`. -/
def gV (B : Box) : QE := aff B 1 fun e => - (sg 2 e / ubar 1)
/-- `1 − u 0 − u 1 − u 2`. -/
def gS (B : Box) : QE := aff B 1 fun e => - (sg 0 e + sg 1 e + sg 2 e)

/-- The four boxes. -/
def bx (i : Fin 4) : Box :=
  ![⟨![0, 0, 0], ![1, 1, 27/10]⟩, ⟨![0, 1, 0], ![1, 2, 27/10]⟩,
    ⟨![0, 2, 2], ![2/3, 27/10, 27/10]⟩, ⟨![2/3, 2, 2], ![1, 27/10, 27/10]⟩] i

/-- The inequality used on each box (the first two need none). -/
def gg (i : Fin 4) : QE := ![.q 1, .q 1, gV (bx 2), gS (bx 3)] i

/-- The Legendre indices at which the pieces are split. -/
def splits : List ℕ := [8, 4]

/-- The fast pieces of `L − rowT` on a box. -/
def spieces (i : Fin 4) : List FEx :=
  FExSide.piecesS CutTab.P fastTab ubar t001 (CutTab.L t001) (U (bx i)) (X (bx i))

/-- The pieces as bound. -/
def fpieces (i : Fin 4) : List FEx := FExBridge.splitAll splits (spieces i)

/-- The decidable side conditions of a box. -/
def fOK (i : Fin 4) : Bool :=
  FExBridge.chartFExOK CutTab.P fastTab t001 (CutTab.L t001) (fun _ => none) ∅ &&
    FExSide.sideOK CutTab.P ubar t001 (U (bx i)) (X (bx i)) && (spieces i).all FExBridge.g3ok

end D4Packing.CasePairs.T2b.Cut.F27_24C.SideTab
