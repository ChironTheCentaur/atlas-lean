/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a0Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a0Cone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a0Iso
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a0Even
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a0Odd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a0Odd1

/-!
# Mixed Odd Continuum (Final) for `[0.5170, 0.5184] x [0.9000, 0.9500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [20..36]` for `botB2a0` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2a0_od20_0 :
    botB2a0_odBoxOk 20 ⟨42, 43, 2, 17, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a0_od20_1 :
    botB2a0_odBoxOk 20 ⟨43, 44, 2, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od20_2 :
    botB2a0_odBoxOk 20 ⟨22, 23, 1, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od20_3 :
    botB2a0_odBoxOk 20 ⟨23, 24, 1, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od20_4 :
    botB2a0_odBoxOk 20 ⟨24, 25, 1, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od20_5 :
    botB2a0_odBoxOk 20 ⟨25, 27, 1, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od20_6 :
    botB2a0_odBoxOk 20 ⟨27, 29, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od20_7 :
    botB2a0_odBoxOk 20 ⟨29, 31, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od20_8 :
    botB2a0_odBoxOk 20 ⟨31, 33, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od20_9 :
    botB2a0_odBoxOk 20 ⟨33, 37, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od20_10 :
    botB2a0_odBoxOk 20 ⟨37, 38, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od20_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a0_pPos botB2a0_pNeg
      botB2a0_pPosCol botB2a0_pNegCol 2585 2592 4500 4750 5000 20
      38 1 21 1 botB2a0_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od20_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a0_od21_0 :
    botB2a0_odBoxOk 21 ⟨44, 45, 2, 16, 5, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a0_od21_1 :
    botB2a0_odBoxOk 21 ⟨45, 46, 2, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od21_2 :
    botB2a0_odBoxOk 21 ⟨23, 24, 1, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od21_3 :
    botB2a0_odBoxOk 21 ⟨24, 25, 1, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od21_4 :
    botB2a0_odBoxOk 21 ⟨25, 26, 1, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od21_5 :
    botB2a0_odBoxOk 21 ⟨26, 28, 1, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od21_6 :
    botB2a0_odBoxOk 21 ⟨28, 30, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od21_7 :
    botB2a0_odBoxOk 21 ⟨30, 32, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od21_8 :
    botB2a0_odBoxOk 21 ⟨32, 34, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od21_9 :
    botB2a0_odBoxOk 21 ⟨34, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od21_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a0_pPos botB2a0_pNeg
      botB2a0_pPosCol botB2a0_pNegCol 2585 2592 4500 4750 5000 21
      38 1 22 1 botB2a0_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od21_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a0_od22_0 :
    botB2a0_odBoxOk 22 ⟨46, 47, 2, 15, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a0_od22_1 :
    botB2a0_odBoxOk 22 ⟨47, 48, 2, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od22_2 :
    botB2a0_odBoxOk 22 ⟨24, 25, 1, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od22_3 :
    botB2a0_odBoxOk 22 ⟨25, 26, 1, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od22_4 :
    botB2a0_odBoxOk 22 ⟨26, 27, 1, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od22_5 :
    botB2a0_odBoxOk 22 ⟨27, 29, 1, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od22_6 :
    botB2a0_odBoxOk 22 ⟨29, 31, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od22_7 :
    botB2a0_odBoxOk 22 ⟨31, 33, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od22_8 :
    botB2a0_odBoxOk 22 ⟨33, 35, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od22_9 :
    botB2a0_odBoxOk 22 ⟨35, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od22_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a0_pPos botB2a0_pNeg
      botB2a0_pPosCol botB2a0_pNegCol 2585 2592 4500 4750 5000 22
      38 1 23 1 botB2a0_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od22_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a0_od23_0 :
    botB2a0_odBoxOk 23 ⟨48, 49, 2, 14, 5, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a0_od23_1 :
    botB2a0_odBoxOk 23 ⟨49, 50, 2, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od23_2 :
    botB2a0_odBoxOk 23 ⟨25, 26, 1, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od23_3 :
    botB2a0_odBoxOk 23 ⟨26, 27, 1, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od23_4 :
    botB2a0_odBoxOk 23 ⟨27, 28, 1, 11, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od23_5 :
    botB2a0_odBoxOk 23 ⟨28, 30, 1, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od23_6 :
    botB2a0_odBoxOk 23 ⟨30, 32, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od23_7 :
    botB2a0_odBoxOk 23 ⟨32, 34, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od23_8 :
    botB2a0_odBoxOk 23 ⟨34, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od23_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a0_pPos botB2a0_pNeg
      botB2a0_pPosCol botB2a0_pNegCol 2585 2592 4500 4750 5000 23
      38 1 24 1 botB2a0_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od23_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a0_od24_0 :
    botB2a0_odBoxOk 24 ⟨50, 51, 2, 13, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a0_od24_1 :
    botB2a0_odBoxOk 24 ⟨51, 52, 2, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od24_2 :
    botB2a0_odBoxOk 24 ⟨26, 27, 1, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od24_3 :
    botB2a0_odBoxOk 24 ⟨27, 28, 1, 11, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od24_4 :
    botB2a0_odBoxOk 24 ⟨28, 30, 1, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od24_5 :
    botB2a0_odBoxOk 24 ⟨30, 32, 1, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od24_6 :
    botB2a0_odBoxOk 24 ⟨32, 34, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od24_7 :
    botB2a0_odBoxOk 24 ⟨34, 36, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od24_8 :
    botB2a0_odBoxOk 24 ⟨36, 38, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od24_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a0_pPos botB2a0_pNeg
      botB2a0_pPosCol botB2a0_pNegCol 2585 2592 4500 4750 5000 24
      38 1 25 1 botB2a0_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od24_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a0_od25_0 :
    botB2a0_odBoxOk 25 ⟨52, 53, 2, 12, 11, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a0_od25_1 :
    botB2a0_odBoxOk 25 ⟨53, 54, 2, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od25_2 :
    botB2a0_odBoxOk 25 ⟨27, 28, 1, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od25_3 :
    botB2a0_odBoxOk 25 ⟨28, 29, 1, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od25_4 :
    botB2a0_odBoxOk 25 ⟨29, 30, 1, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od25_5 :
    botB2a0_odBoxOk 25 ⟨30, 32, 1, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od25_6 :
    botB2a0_odBoxOk 25 ⟨32, 34, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od25_7 :
    botB2a0_odBoxOk 25 ⟨34, 36, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od25_8 :
    botB2a0_odBoxOk 25 ⟨36, 38, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od25_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a0_pPos botB2a0_pNeg
      botB2a0_pPosCol botB2a0_pNegCol 2585 2592 4500 4750 5000 25
      38 1 26 1 botB2a0_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od25_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a0_od26_0 :
    botB2a0_odBoxOk 26 ⟨54, 55, 2, 11, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a0_od26_1 :
    botB2a0_odBoxOk 26 ⟨55, 56, 2, 11, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od26_2 :
    botB2a0_odBoxOk 26 ⟨28, 29, 1, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od26_3 :
    botB2a0_odBoxOk 26 ⟨29, 30, 1, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od26_4 :
    botB2a0_odBoxOk 26 ⟨30, 32, 1, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od26_5 :
    botB2a0_odBoxOk 26 ⟨32, 34, 1, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od26_6 :
    botB2a0_odBoxOk 26 ⟨34, 36, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od26_7 :
    botB2a0_odBoxOk 26 ⟨36, 38, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od26_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a0_pPos botB2a0_pNeg
      botB2a0_pPosCol botB2a0_pNegCol 2585 2592 4500 4750 5000 26
      38 1 27 1 botB2a0_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od26_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a0_od27_0 :
    botB2a0_odBoxOk 27 ⟨56, 57, 2, 10, 9, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a0_od27_1 :
    botB2a0_odBoxOk 27 ⟨57, 58, 2, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od27_2 :
    botB2a0_odBoxOk 27 ⟨29, 30, 1, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od27_3 :
    botB2a0_odBoxOk 27 ⟨30, 31, 1, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od27_4 :
    botB2a0_odBoxOk 27 ⟨31, 33, 1, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od27_5 :
    botB2a0_odBoxOk 27 ⟨33, 35, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od27_6 :
    botB2a0_odBoxOk 27 ⟨35, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od27_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a0_pPos botB2a0_pNeg
      botB2a0_pPosCol botB2a0_pNegCol 2585 2592 4500 4750 5000 27
      38 1 28 1 botB2a0_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od27_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a0_od28_0 :
    botB2a0_odBoxOk 28 ⟨58, 59, 2, 9, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a0_od28_1 :
    botB2a0_odBoxOk 28 ⟨59, 60, 2, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od28_2 :
    botB2a0_odBoxOk 28 ⟨30, 31, 1, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od28_3 :
    botB2a0_odBoxOk 28 ⟨31, 32, 1, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od28_4 :
    botB2a0_odBoxOk 28 ⟨32, 34, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od28_5 :
    botB2a0_odBoxOk 28 ⟨34, 36, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od28_6 :
    botB2a0_odBoxOk 28 ⟨36, 38, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od28_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a0_pPos botB2a0_pNeg
      botB2a0_pPosCol botB2a0_pNegCol 2585 2592 4500 4750 5000 28
      38 1 29 1 botB2a0_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od28_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a0_od29_0 :
    botB2a0_odBoxOk 29 ⟨60, 61, 2, 8, 8, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a0_od29_1 :
    botB2a0_odBoxOk 29 ⟨61, 62, 2, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od29_2 :
    botB2a0_odBoxOk 29 ⟨31, 32, 1, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od29_3 :
    botB2a0_odBoxOk 29 ⟨32, 33, 1, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od29_4 :
    botB2a0_odBoxOk 29 ⟨33, 35, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od29_5 :
    botB2a0_odBoxOk 29 ⟨70, 73, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od29_6 :
    botB2a0_odBoxOk 29 ⟨73, 76, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od29_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a0_pPos botB2a0_pNeg
      botB2a0_pPosCol botB2a0_pNegCol 2585 2592 4500 4750 5000 29
      38 1 30 1 botB2a0_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od29_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a0_od30_0 :
    botB2a0_odBoxOk 30 ⟨62, 63, 2, 7, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a0_od30_1 :
    botB2a0_odBoxOk 30 ⟨63, 64, 2, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od30_2 :
    botB2a0_odBoxOk 30 ⟨32, 33, 1, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od30_3 :
    botB2a0_odBoxOk 30 ⟨33, 34, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od30_4 :
    botB2a0_odBoxOk 30 ⟨34, 36, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od30_5 :
    botB2a0_odBoxOk 30 ⟨36, 38, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od30_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a0_pPos botB2a0_pNeg
      botB2a0_pPosCol botB2a0_pNegCol 2585 2592 4500 4750 5000 30
      38 1 31 1 botB2a0_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od30_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a0_od31_0 :
    botB2a0_odBoxOk 31 ⟨64, 65, 2, 6, 6, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a0_od31_1 :
    botB2a0_odBoxOk 31 ⟨65, 66, 2, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od31_2 :
    botB2a0_odBoxOk 31 ⟨33, 34, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od31_3 :
    botB2a0_odBoxOk 31 ⟨34, 35, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od31_4 :
    botB2a0_odBoxOk 31 ⟨35, 37, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od31_5 :
    botB2a0_odBoxOk 31 ⟨37, 38, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od31_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a0_pPos botB2a0_pNeg
      botB2a0_pPosCol botB2a0_pNegCol 2585 2592 4500 4750 5000 31
      38 1 32 1 botB2a0_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od31_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a0_od32_0 :
    botB2a0_odBoxOk 32 ⟨66, 67, 2, 5, 5, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a0_od32_1 :
    botB2a0_odBoxOk 32 ⟨67, 68, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od32_2 :
    botB2a0_odBoxOk 32 ⟨34, 35, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od32_3 :
    botB2a0_odBoxOk 32 ⟨35, 37, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od32_4 :
    botB2a0_odBoxOk 32 ⟨37, 38, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od32_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a0_pPos botB2a0_pNeg
      botB2a0_pPosCol botB2a0_pNegCol 2585 2592 4500 4750 5000 32
      38 1 33 1 botB2a0_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od32_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a0_od33_0 :
    botB2a0_odBoxOk 33 ⟨68, 69, 2, 4, 4, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a0_od33_1 :
    botB2a0_odBoxOk 33 ⟨69, 70, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od33_2 :
    botB2a0_odBoxOk 33 ⟨35, 36, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od33_3 :
    botB2a0_odBoxOk 33 ⟨36, 38, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od33_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a0_pPos botB2a0_pNeg
      botB2a0_pPosCol botB2a0_pNegCol 2585 2592 4500 4750 5000 33
      38 1 34 1 botB2a0_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od33_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a0_od34_0 :
    botB2a0_odBoxOk 34 ⟨70, 71, 2, 3, 3, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a0_od34_1 :
    botB2a0_odBoxOk 34 ⟨71, 72, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od34_2 :
    botB2a0_odBoxOk 34 ⟨36, 37, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od34_3 :
    botB2a0_odBoxOk 34 ⟨37, 38, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od34_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a0_pPos botB2a0_pNeg
      botB2a0_pPosCol botB2a0_pNegCol 2585 2592 4500 4750 5000 34
      38 1 35 1 botB2a0_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od34_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a0_od35_0 :
    botB2a0_odBoxOk 35 ⟨72, 73, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a0_od35_1 :
    botB2a0_odBoxOk 35 ⟨73, 74, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od35_2 :
    botB2a0_odBoxOk 35 ⟨37, 38, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od35_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a0_pPos botB2a0_pNeg
      botB2a0_pPosCol botB2a0_pNegCol 2585 2592 4500 4750 5000 35
      38 1 36 1 botB2a0_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od35_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a0_od36_0 :
    botB2a0_odBoxOk 36 ⟨74, 75, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a0_od36_1 :
    botB2a0_odBoxOk 36 ⟨75, 76, 2, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a0_od36_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a0_pPos botB2a0_pNeg
      botB2a0_pPosCol botB2a0_pNegCol 2585 2592 4500 4750 5000 36
      38 1 37 1 botB2a0_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a0_od36_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a0_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      botB2a0_pPos botB2a0_pNeg
      botB2a0_pPosCol botB2a0_pNegCol 2585 2592 4500 4750 5000
      38 1 botB2a0_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact botB2a0_od0_ok
  | 1 => exact botB2a0_od1_ok
  | 2 => exact botB2a0_od2_ok
  | 3 => exact botB2a0_od3_ok
  | 4 => exact botB2a0_od4_ok
  | 5 => exact botB2a0_od5_ok
  | 6 => exact botB2a0_od6_ok
  | 7 => exact botB2a0_od7_ok
  | 8 => exact botB2a0_od8_ok
  | 9 => exact botB2a0_od9_ok
  | 10 => exact botB2a0_od10_ok
  | 11 => exact botB2a0_od11_ok
  | 12 => exact botB2a0_od12_ok
  | 13 => exact botB2a0_od13_ok
  | 14 => exact botB2a0_od14_ok
  | 15 => exact botB2a0_od15_ok
  | 16 => exact botB2a0_od16_ok
  | 17 => exact botB2a0_od17_ok
  | 18 => exact botB2a0_od18_ok
  | 19 => exact botB2a0_od19_ok
  | 20 => exact botB2a0_od20_ok
  | 21 => exact botB2a0_od21_ok
  | 22 => exact botB2a0_od22_ok
  | 23 => exact botB2a0_od23_ok
  | 24 => exact botB2a0_od24_ok
  | 25 => exact botB2a0_od25_ok
  | 26 => exact botB2a0_od26_ok
  | 27 => exact botB2a0_od27_ok
  | 28 => exact botB2a0_od28_ok
  | 29 => exact botB2a0_od29_ok
  | 30 => exact botB2a0_od30_ok
  | 31 => exact botB2a0_od31_ok
  | 32 => exact botB2a0_od32_ok
  | 33 => exact botB2a0_od33_ok
  | 34 => exact botB2a0_od34_ok
  | 35 => exact botB2a0_od35_ok
  | 36 => exact botB2a0_od36_ok
  | _ + 37 => simp [botB2a0_oddSpins] at hℓ

theorem botB2a0_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2585 : ℝ) / 5000 ≤ ds) (hs1 : ds ≤ (2592 : ℝ) / 5000)
    (he0 : (4500 : ℝ) / 5000 ≤ de) (he1 : de ≤ (4750 : ℝ) / 5000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  botB2a0_excluded_of_parts
    botB2a0_coneE_ok botB2a0_coneP_ok botB2a0_coneN_ok
    botB2a0_iso_ok
    botB2a0_even_ok
    botB2a0_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
