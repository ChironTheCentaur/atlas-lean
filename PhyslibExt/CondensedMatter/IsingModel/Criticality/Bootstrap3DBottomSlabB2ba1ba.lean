/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1baCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1baCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1baEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1baOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1baOdd1

/-!
# Mixed Odd Continuum (Final) for `[0.5170, 0.5184] x [1.106250, 1.115625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [23..38]` for `botB2ba1ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2ba1ba_od23_0 :
    botB2ba1ba_odBoxOk 23 ⟨48, 49, 2, 16, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od23_1 :
    botB2ba1ba_odBoxOk 23 ⟨49, 50, 2, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od23_2 :
    botB2ba1ba_odBoxOk 23 ⟨50, 51, 2, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od23_3 :
    botB2ba1ba_odBoxOk 23 ⟨51, 53, 2, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od23_4 :
    botB2ba1ba_odBoxOk 23 ⟨53, 55, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od23_5 :
    botB2ba1ba_odBoxOk 23 ⟨55, 57, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od23_6 :
    botB2ba1ba_odBoxOk 23 ⟨57, 61, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od23_7 :
    botB2ba1ba_odBoxOk 23 ⟨61, 65, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od23_8 :
    botB2ba1ba_odBoxOk 23 ⟨65, 69, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od23_9 :
    botB2ba1ba_odBoxOk 23 ⟨69, 77, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od23_10 :
    botB2ba1ba_odBoxOk 23 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od23_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1ba_pPos botB2ba1ba_pNeg
      botB2ba1ba_pPosCol botB2ba1ba_pNegCol 20680 20736 44250 44625 40000 23
      40 1 24 1 botB2ba1ba_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od23_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1ba_od24_0 :
    botB2ba1ba_odBoxOk 24 ⟨50, 51, 2, 15, 7, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od24_1 :
    botB2ba1ba_odBoxOk 24 ⟨51, 52, 2, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od24_2 :
    botB2ba1ba_odBoxOk 24 ⟨26, 27, 1, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od24_3 :
    botB2ba1ba_odBoxOk 24 ⟨27, 28, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od24_4 :
    botB2ba1ba_odBoxOk 24 ⟨28, 29, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od24_5 :
    botB2ba1ba_odBoxOk 24 ⟨29, 31, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od24_6 :
    botB2ba1ba_odBoxOk 24 ⟨31, 33, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od24_7 :
    botB2ba1ba_odBoxOk 24 ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od24_8 :
    botB2ba1ba_odBoxOk 24 ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od24_9 :
    botB2ba1ba_odBoxOk 24 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od24_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1ba_pPos botB2ba1ba_pNeg
      botB2ba1ba_pPosCol botB2ba1ba_pNegCol 20680 20736 44250 44625 40000 24
      40 1 25 1 botB2ba1ba_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od24_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1ba_od25_0 :
    botB2ba1ba_odBoxOk 25 ⟨52, 53, 2, 14, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od25_1 :
    botB2ba1ba_odBoxOk 25 ⟨53, 54, 2, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od25_2 :
    botB2ba1ba_odBoxOk 25 ⟨54, 55, 2, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od25_3 :
    botB2ba1ba_odBoxOk 25 ⟨55, 57, 2, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od25_4 :
    botB2ba1ba_odBoxOk 25 ⟨57, 59, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od25_5 :
    botB2ba1ba_odBoxOk 25 ⟨59, 61, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od25_6 :
    botB2ba1ba_odBoxOk 25 ⟨61, 65, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od25_7 :
    botB2ba1ba_odBoxOk 25 ⟨65, 69, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od25_8 :
    botB2ba1ba_odBoxOk 25 ⟨69, 73, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od25_9 :
    botB2ba1ba_odBoxOk 25 ⟨73, 80, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od25_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1ba_pPos botB2ba1ba_pNeg
      botB2ba1ba_pPosCol botB2ba1ba_pNegCol 20680 20736 44250 44625 40000 25
      40 1 26 1 botB2ba1ba_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od25_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1ba_od26_0 :
    botB2ba1ba_odBoxOk 26 ⟨54, 55, 2, 13, 7, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od26_1 :
    botB2ba1ba_odBoxOk 26 ⟨55, 56, 2, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od26_2 :
    botB2ba1ba_odBoxOk 26 ⟨28, 29, 1, 12, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od26_3 :
    botB2ba1ba_odBoxOk 26 ⟨29, 30, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od26_4 :
    botB2ba1ba_odBoxOk 26 ⟨30, 31, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od26_5 :
    botB2ba1ba_odBoxOk 26 ⟨31, 33, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od26_6 :
    botB2ba1ba_odBoxOk 26 ⟨33, 35, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od26_7 :
    botB2ba1ba_odBoxOk 26 ⟨35, 37, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od26_8 :
    botB2ba1ba_odBoxOk 26 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od26_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1ba_pPos botB2ba1ba_pNeg
      botB2ba1ba_pPosCol botB2ba1ba_pNegCol 20680 20736 44250 44625 40000 26
      40 1 27 1 botB2ba1ba_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od26_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1ba_od27_0 :
    botB2ba1ba_odBoxOk 27 ⟨56, 57, 2, 12, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od27_1 :
    botB2ba1ba_odBoxOk 27 ⟨57, 58, 2, 12, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od27_2 :
    botB2ba1ba_odBoxOk 27 ⟨58, 59, 2, 11, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od27_3 :
    botB2ba1ba_odBoxOk 27 ⟨59, 61, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od27_4 :
    botB2ba1ba_odBoxOk 27 ⟨61, 63, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od27_5 :
    botB2ba1ba_odBoxOk 27 ⟨63, 65, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od27_6 :
    botB2ba1ba_odBoxOk 27 ⟨65, 69, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od27_7 :
    botB2ba1ba_odBoxOk 27 ⟨69, 73, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od27_8 :
    botB2ba1ba_odBoxOk 27 ⟨73, 80, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od27_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1ba_pPos botB2ba1ba_pNeg
      botB2ba1ba_pPosCol botB2ba1ba_pNegCol 20680 20736 44250 44625 40000 27
      40 1 28 1 botB2ba1ba_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od27_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1ba_od28_0 :
    botB2ba1ba_odBoxOk 28 ⟨58, 59, 2, 11, 8, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od28_1 :
    botB2ba1ba_odBoxOk 28 ⟨59, 60, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od28_2 :
    botB2ba1ba_odBoxOk 28 ⟨30, 31, 1, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od28_3 :
    botB2ba1ba_odBoxOk 28 ⟨31, 32, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od28_4 :
    botB2ba1ba_odBoxOk 28 ⟨32, 33, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od28_5 :
    botB2ba1ba_odBoxOk 28 ⟨33, 35, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od28_6 :
    botB2ba1ba_odBoxOk 28 ⟨35, 37, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od28_7 :
    botB2ba1ba_odBoxOk 28 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od28_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1ba_pPos botB2ba1ba_pNeg
      botB2ba1ba_pPosCol botB2ba1ba_pNegCol 20680 20736 44250 44625 40000 28
      40 1 29 1 botB2ba1ba_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od28_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1ba_od29_0 :
    botB2ba1ba_odBoxOk 29 ⟨60, 61, 2, 10, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od29_1 :
    botB2ba1ba_odBoxOk 29 ⟨61, 62, 2, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od29_2 :
    botB2ba1ba_odBoxOk 29 ⟨62, 63, 2, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od29_3 :
    botB2ba1ba_odBoxOk 29 ⟨63, 65, 2, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od29_4 :
    botB2ba1ba_odBoxOk 29 ⟨65, 67, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od29_5 :
    botB2ba1ba_odBoxOk 29 ⟨67, 71, 2, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od29_6 :
    botB2ba1ba_odBoxOk 29 ⟨71, 75, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od29_7 :
    botB2ba1ba_odBoxOk 29 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od29_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1ba_pPos botB2ba1ba_pNeg
      botB2ba1ba_pPosCol botB2ba1ba_pNegCol 20680 20736 44250 44625 40000 29
      40 1 30 1 botB2ba1ba_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od29_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1ba_od30_0 :
    botB2ba1ba_odBoxOk 30 ⟨62, 63, 2, 9, 8, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od30_1 :
    botB2ba1ba_odBoxOk 30 ⟨63, 64, 2, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od30_2 :
    botB2ba1ba_odBoxOk 30 ⟨32, 33, 1, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od30_3 :
    botB2ba1ba_odBoxOk 30 ⟨33, 34, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od30_4 :
    botB2ba1ba_odBoxOk 30 ⟨34, 35, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od30_5 :
    botB2ba1ba_odBoxOk 30 ⟨35, 37, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od30_6 :
    botB2ba1ba_odBoxOk 30 ⟨74, 77, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od30_7 :
    botB2ba1ba_odBoxOk 30 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od30_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1ba_pPos botB2ba1ba_pNeg
      botB2ba1ba_pPosCol botB2ba1ba_pNegCol 20680 20736 44250 44625 40000 30
      40 1 31 1 botB2ba1ba_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od30_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1ba_od31_0 :
    botB2ba1ba_odBoxOk 31 ⟨64, 65, 2, 8, 6, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od31_1 :
    botB2ba1ba_odBoxOk 31 ⟨65, 66, 2, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od31_2 :
    botB2ba1ba_odBoxOk 31 ⟨33, 34, 1, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od31_3 :
    botB2ba1ba_odBoxOk 31 ⟨34, 35, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od31_4 :
    botB2ba1ba_odBoxOk 31 ⟨35, 36, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od31_5 :
    botB2ba1ba_odBoxOk 31 ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od31_6 :
    botB2ba1ba_odBoxOk 31 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od31_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1ba_pPos botB2ba1ba_pNeg
      botB2ba1ba_pPosCol botB2ba1ba_pNegCol 20680 20736 44250 44625 40000 31
      40 1 32 1 botB2ba1ba_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od31_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1ba_od32_0 :
    botB2ba1ba_odBoxOk 32 ⟨66, 67, 2, 7, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od32_1 :
    botB2ba1ba_odBoxOk 32 ⟨67, 68, 2, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od32_2 :
    botB2ba1ba_odBoxOk 32 ⟨34, 35, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od32_3 :
    botB2ba1ba_odBoxOk 32 ⟨35, 36, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od32_4 :
    botB2ba1ba_odBoxOk 32 ⟨36, 38, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od32_5 :
    botB2ba1ba_odBoxOk 32 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od32_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1ba_pPos botB2ba1ba_pNeg
      botB2ba1ba_pPosCol botB2ba1ba_pNegCol 20680 20736 44250 44625 40000 32
      40 1 33 1 botB2ba1ba_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od32_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1ba_od33_0 :
    botB2ba1ba_odBoxOk 33 ⟨68, 69, 2, 6, 6, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od33_1 :
    botB2ba1ba_odBoxOk 33 ⟨69, 70, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od33_2 :
    botB2ba1ba_odBoxOk 33 ⟨35, 36, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od33_3 :
    botB2ba1ba_odBoxOk 33 ⟨36, 37, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od33_4 :
    botB2ba1ba_odBoxOk 33 ⟨37, 39, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od33_5 :
    botB2ba1ba_odBoxOk 33 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od33_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1ba_pPos botB2ba1ba_pNeg
      botB2ba1ba_pPosCol botB2ba1ba_pNegCol 20680 20736 44250 44625 40000 33
      40 1 34 1 botB2ba1ba_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od33_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1ba_od34_0 :
    botB2ba1ba_odBoxOk 34 ⟨70, 71, 2, 5, 5, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od34_1 :
    botB2ba1ba_odBoxOk 34 ⟨71, 72, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od34_2 :
    botB2ba1ba_odBoxOk 34 ⟨36, 37, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od34_3 :
    botB2ba1ba_odBoxOk 34 ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od34_4 :
    botB2ba1ba_odBoxOk 34 ⟨38, 40, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od34_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1ba_pPos botB2ba1ba_pNeg
      botB2ba1ba_pPosCol botB2ba1ba_pNegCol 20680 20736 44250 44625 40000 34
      40 1 35 1 botB2ba1ba_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od34_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1ba_od35_0 :
    botB2ba1ba_odBoxOk 35 ⟨72, 73, 2, 4, 4, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od35_1 :
    botB2ba1ba_odBoxOk 35 ⟨73, 74, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od35_2 :
    botB2ba1ba_odBoxOk 35 ⟨37, 38, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od35_3 :
    botB2ba1ba_odBoxOk 35 ⟨38, 39, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od35_4 :
    botB2ba1ba_odBoxOk 35 ⟨39, 40, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od35_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1ba_pPos botB2ba1ba_pNeg
      botB2ba1ba_pPosCol botB2ba1ba_pNegCol 20680 20736 44250 44625 40000 35
      40 1 36 1 botB2ba1ba_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od35_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1ba_od36_0 :
    botB2ba1ba_odBoxOk 36 ⟨74, 75, 2, 3, 3, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od36_1 :
    botB2ba1ba_odBoxOk 36 ⟨75, 76, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od36_2 :
    botB2ba1ba_odBoxOk 36 ⟨38, 39, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od36_3 :
    botB2ba1ba_odBoxOk 36 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od36_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1ba_pPos botB2ba1ba_pNeg
      botB2ba1ba_pPosCol botB2ba1ba_pNegCol 20680 20736 44250 44625 40000 36
      40 1 37 1 botB2ba1ba_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od36_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1ba_od37_0 :
    botB2ba1ba_odBoxOk 37 ⟨76, 77, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od37_1 :
    botB2ba1ba_odBoxOk 37 ⟨77, 78, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od37_2 :
    botB2ba1ba_odBoxOk 37 ⟨39, 40, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od37_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1ba_pPos botB2ba1ba_pNeg
      botB2ba1ba_pPosCol botB2ba1ba_pNegCol 20680 20736 44250 44625 40000 37
      40 1 38 1 botB2ba1ba_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od37_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1ba_od38_0 :
    botB2ba1ba_odBoxOk 38 ⟨78, 79, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od38_1 :
    botB2ba1ba_odBoxOk 38 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1ba_od38_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1ba_pPos botB2ba1ba_pNeg
      botB2ba1ba_pPosCol botB2ba1ba_pNegCol 20680 20736 44250 44625 40000 38
      40 1 39 1 botB2ba1ba_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1ba_od38_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1ba_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      botB2ba1ba_pPos botB2ba1ba_pNeg
      botB2ba1ba_pPosCol botB2ba1ba_pNegCol 20680 20736 44250 44625 40000
      40 1 botB2ba1ba_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact botB2ba1ba_od0_ok
  | 1 => exact botB2ba1ba_od1_ok
  | 2 => exact botB2ba1ba_od2_ok
  | 3 => exact botB2ba1ba_od3_ok
  | 4 => exact botB2ba1ba_od4_ok
  | 5 => exact botB2ba1ba_od5_ok
  | 6 => exact botB2ba1ba_od6_ok
  | 7 => exact botB2ba1ba_od7_ok
  | 8 => exact botB2ba1ba_od8_ok
  | 9 => exact botB2ba1ba_od9_ok
  | 10 => exact botB2ba1ba_od10_ok
  | 11 => exact botB2ba1ba_od11_ok
  | 12 => exact botB2ba1ba_od12_ok
  | 13 => exact botB2ba1ba_od13_ok
  | 14 => exact botB2ba1ba_od14_ok
  | 15 => exact botB2ba1ba_od15_ok
  | 16 => exact botB2ba1ba_od16_ok
  | 17 => exact botB2ba1ba_od17_ok
  | 18 => exact botB2ba1ba_od18_ok
  | 19 => exact botB2ba1ba_od19_ok
  | 20 => exact botB2ba1ba_od20_ok
  | 21 => exact botB2ba1ba_od21_ok
  | 22 => exact botB2ba1ba_od22_ok
  | 23 => exact botB2ba1ba_od23_ok
  | 24 => exact botB2ba1ba_od24_ok
  | 25 => exact botB2ba1ba_od25_ok
  | 26 => exact botB2ba1ba_od26_ok
  | 27 => exact botB2ba1ba_od27_ok
  | 28 => exact botB2ba1ba_od28_ok
  | 29 => exact botB2ba1ba_od29_ok
  | 30 => exact botB2ba1ba_od30_ok
  | 31 => exact botB2ba1ba_od31_ok
  | 32 => exact botB2ba1ba_od32_ok
  | 33 => exact botB2ba1ba_od33_ok
  | 34 => exact botB2ba1ba_od34_ok
  | 35 => exact botB2ba1ba_od35_ok
  | 36 => exact botB2ba1ba_od36_ok
  | 37 => exact botB2ba1ba_od37_ok
  | 38 => exact botB2ba1ba_od38_ok
  | _ + 39 => simp [botB2ba1ba_oddSpins] at hℓ

theorem botB2ba1ba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (20680 : ℝ) / 40000 ≤ ds) (hs1 : ds ≤ (20736 : ℝ) / 40000)
    (he0 : (44250 : ℝ) / 40000 ≤ de) (he1 : de ≤ (44625 : ℝ) / 40000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  botB2ba1ba_excluded_of_parts
    botB2ba1ba_coneE_ok botB2ba1ba_coneP_ok botB2ba1ba_coneN_ok
    botB2ba1ba_even_ok
    botB2ba1ba_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
