/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba0Core

/-!
# Mixed Odd Continuum Chunk 2 for `[0.5170, 0.5184] x [1.0500, 1.0875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [15..25]` for `botB2ba0` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2ba0_od15_0 :
    botB2ba0_odBoxOk 15 ⟨32, 33, 2, 24, 11, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba0_od15_1 :
    botB2ba0_odBoxOk 15 ⟨66, 67, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od15_2 :
    botB2ba0_odBoxOk 15 ⟨67, 69, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od15_3 :
    botB2ba0_odBoxOk 15 ⟨69, 71, 4, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od15_4 :
    botB2ba0_odBoxOk 15 ⟨71, 75, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od15_5 :
    botB2ba0_odBoxOk 15 ⟨75, 79, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od15_6 :
    botB2ba0_odBoxOk 15 ⟨79, 83, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od15_7 :
    botB2ba0_odBoxOk 15 ⟨83, 91, 4, 20, 10, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od15_8 :
    botB2ba0_odBoxOk 15 ⟨91, 99, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od15_9 :
    botB2ba0_odBoxOk 15 ⟨99, 107, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od15_10 :
    botB2ba0_odBoxOk 15 ⟨107, 115, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od15_11 :
    botB2ba0_odBoxOk 15 ⟨115, 131, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od15_12 :
    botB2ba0_odBoxOk 15 ⟨131, 147, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od15_13 :
    botB2ba0_odBoxOk 15 ⟨147, 160, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba0_od15_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_pPos botB2ba0_pNeg
      botB2ba0_pPosCol botB2ba0_pNegCol 5170 5184 10500 10875 10000 15
      40 1 16 1 botB2ba0_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od15_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba0_od16_0 :
    botB2ba0_odBoxOk 16 ⟨34, 35, 2, 23, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2ba0_od16_1 :
    botB2ba0_odBoxOk 16 ⟨35, 36, 2, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od16_2 :
    botB2ba0_odBoxOk 16 ⟨36, 37, 2, 22, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od16_3 :
    botB2ba0_odBoxOk 16 ⟨37, 39, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od16_4 :
    botB2ba0_odBoxOk 16 ⟨39, 41, 2, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od16_5 :
    botB2ba0_odBoxOk 16 ⟨41, 43, 2, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od16_6 :
    botB2ba0_odBoxOk 16 ⟨43, 47, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od16_7 :
    botB2ba0_odBoxOk 16 ⟨47, 51, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od16_8 :
    botB2ba0_odBoxOk 16 ⟨51, 55, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od16_9 :
    botB2ba0_odBoxOk 16 ⟨55, 59, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od16_10 :
    botB2ba0_odBoxOk 16 ⟨59, 63, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od16_11 :
    botB2ba0_odBoxOk 16 ⟨63, 71, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od16_12 :
    botB2ba0_odBoxOk 16 ⟨71, 79, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od16_13 :
    botB2ba0_odBoxOk 16 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba0_od16_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_pPos botB2ba0_pNeg
      botB2ba0_pPosCol botB2ba0_pNegCol 5170 5184 10500 10875 10000 16
      40 1 17 1 botB2ba0_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od16_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba0_od17_0 :
    botB2ba0_odBoxOk 17 ⟨36, 37, 2, 22, 8, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba0_od17_1 :
    botB2ba0_odBoxOk 17 ⟨74, 75, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od17_2 :
    botB2ba0_odBoxOk 17 ⟨75, 77, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od17_3 :
    botB2ba0_odBoxOk 17 ⟨77, 79, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od17_4 :
    botB2ba0_odBoxOk 17 ⟨79, 83, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od17_5 :
    botB2ba0_odBoxOk 17 ⟨83, 87, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od17_6 :
    botB2ba0_odBoxOk 17 ⟨87, 91, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od17_7 :
    botB2ba0_odBoxOk 17 ⟨91, 99, 4, 18, 14, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od17_8 :
    botB2ba0_odBoxOk 17 ⟨99, 107, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od17_9 :
    botB2ba0_odBoxOk 17 ⟨107, 115, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od17_10 :
    botB2ba0_odBoxOk 17 ⟨115, 123, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od17_11 :
    botB2ba0_odBoxOk 17 ⟨123, 139, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od17_12 :
    botB2ba0_odBoxOk 17 ⟨139, 155, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od17_13 :
    botB2ba0_odBoxOk 17 ⟨155, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba0_od17_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_pPos botB2ba0_pNeg
      botB2ba0_pPosCol botB2ba0_pNegCol 5170 5184 10500 10875 10000 17
      40 1 18 1 botB2ba0_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od17_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba0_od18_0 :
    botB2ba0_odBoxOk 18 ⟨38, 39, 2, 21, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2ba0_od18_1 :
    botB2ba0_odBoxOk 18 ⟨39, 40, 2, 21, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od18_2 :
    botB2ba0_odBoxOk 18 ⟨20, 21, 1, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od18_3 :
    botB2ba0_odBoxOk 18 ⟨21, 22, 1, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od18_4 :
    botB2ba0_odBoxOk 18 ⟨22, 23, 1, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od18_5 :
    botB2ba0_odBoxOk 18 ⟨23, 24, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od18_6 :
    botB2ba0_odBoxOk 18 ⟨24, 26, 1, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od18_7 :
    botB2ba0_odBoxOk 18 ⟨26, 28, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od18_8 :
    botB2ba0_odBoxOk 18 ⟨28, 30, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od18_9 :
    botB2ba0_odBoxOk 18 ⟨30, 32, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od18_10 :
    botB2ba0_odBoxOk 18 ⟨32, 36, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od18_11 :
    botB2ba0_odBoxOk 18 ⟨36, 40, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba0_od18_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_pPos botB2ba0_pNeg
      botB2ba0_pPosCol botB2ba0_pNegCol 5170 5184 10500 10875 10000 18
      40 1 19 1 botB2ba0_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od18_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba0_od19_0 :
    botB2ba0_odBoxOk 19 ⟨40, 41, 2, 20, 8, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba0_od19_1 :
    botB2ba0_odBoxOk 19 ⟨82, 83, 4, 20, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od19_2 :
    botB2ba0_odBoxOk 19 ⟨83, 85, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od19_3 :
    botB2ba0_odBoxOk 19 ⟨85, 87, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od19_4 :
    botB2ba0_odBoxOk 19 ⟨87, 91, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od19_5 :
    botB2ba0_odBoxOk 19 ⟨91, 95, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od19_6 :
    botB2ba0_odBoxOk 19 ⟨95, 99, 4, 17, 9, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od19_7 :
    botB2ba0_odBoxOk 19 ⟨99, 107, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od19_8 :
    botB2ba0_odBoxOk 19 ⟨107, 115, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od19_9 :
    botB2ba0_odBoxOk 19 ⟨115, 123, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od19_10 :
    botB2ba0_odBoxOk 19 ⟨123, 131, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od19_11 :
    botB2ba0_odBoxOk 19 ⟨131, 147, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od19_12 :
    botB2ba0_odBoxOk 19 ⟨147, 160, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba0_od19_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_pPos botB2ba0_pNeg
      botB2ba0_pPosCol botB2ba0_pNegCol 5170 5184 10500 10875 10000 19
      40 1 20 1 botB2ba0_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od19_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba0_od20_0 :
    botB2ba0_odBoxOk 20 ⟨42, 43, 2, 19, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2ba0_od20_1 :
    botB2ba0_odBoxOk 20 ⟨43, 44, 2, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od20_2 :
    botB2ba0_odBoxOk 20 ⟨22, 23, 1, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od20_3 :
    botB2ba0_odBoxOk 20 ⟨23, 24, 1, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od20_4 :
    botB2ba0_odBoxOk 20 ⟨24, 25, 1, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od20_5 :
    botB2ba0_odBoxOk 20 ⟨25, 27, 1, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od20_6 :
    botB2ba0_odBoxOk 20 ⟨27, 29, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od20_7 :
    botB2ba0_odBoxOk 20 ⟨29, 31, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od20_8 :
    botB2ba0_odBoxOk 20 ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od20_9 :
    botB2ba0_odBoxOk 20 ⟨33, 37, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od20_10 :
    botB2ba0_odBoxOk 20 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba0_od20_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_pPos botB2ba0_pNeg
      botB2ba0_pPosCol botB2ba0_pNegCol 5170 5184 10500 10875 10000 20
      40 1 21 1 botB2ba0_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od20_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba0_od21_0 :
    botB2ba0_odBoxOk 21 ⟨44, 45, 2, 18, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba0_od21_1 :
    botB2ba0_odBoxOk 21 ⟨45, 46, 2, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od21_2 :
    botB2ba0_odBoxOk 21 ⟨46, 47, 2, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od21_3 :
    botB2ba0_odBoxOk 21 ⟨47, 49, 2, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od21_4 :
    botB2ba0_odBoxOk 21 ⟨49, 51, 2, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od21_5 :
    botB2ba0_odBoxOk 21 ⟨51, 53, 2, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od21_6 :
    botB2ba0_odBoxOk 21 ⟨53, 57, 2, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od21_7 :
    botB2ba0_odBoxOk 21 ⟨57, 61, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od21_8 :
    botB2ba0_odBoxOk 21 ⟨61, 65, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od21_9 :
    botB2ba0_odBoxOk 21 ⟨65, 73, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od21_10 :
    botB2ba0_odBoxOk 21 ⟨73, 80, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba0_od21_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_pPos botB2ba0_pNeg
      botB2ba0_pPosCol botB2ba0_pNegCol 5170 5184 10500 10875 10000 21
      40 1 22 1 botB2ba0_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od21_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba0_od22_0 :
    botB2ba0_odBoxOk 22 ⟨46, 47, 2, 17, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2ba0_od22_1 :
    botB2ba0_odBoxOk 22 ⟨47, 48, 2, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od22_2 :
    botB2ba0_odBoxOk 22 ⟨24, 25, 1, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od22_3 :
    botB2ba0_odBoxOk 22 ⟨25, 26, 1, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od22_4 :
    botB2ba0_odBoxOk 22 ⟨26, 27, 1, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od22_5 :
    botB2ba0_odBoxOk 22 ⟨27, 29, 1, 13, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od22_6 :
    botB2ba0_odBoxOk 22 ⟨29, 31, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od22_7 :
    botB2ba0_odBoxOk 22 ⟨31, 33, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od22_8 :
    botB2ba0_odBoxOk 22 ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od22_9 :
    botB2ba0_odBoxOk 22 ⟨35, 39, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od22_10 :
    botB2ba0_odBoxOk 22 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba0_od22_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_pPos botB2ba0_pNeg
      botB2ba0_pPosCol botB2ba0_pNegCol 5170 5184 10500 10875 10000 22
      40 1 23 1 botB2ba0_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od22_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba0_od23_0 :
    botB2ba0_odBoxOk 23 ⟨48, 49, 2, 16, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba0_od23_1 :
    botB2ba0_odBoxOk 23 ⟨49, 50, 2, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od23_2 :
    botB2ba0_odBoxOk 23 ⟨50, 51, 2, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od23_3 :
    botB2ba0_odBoxOk 23 ⟨51, 53, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od23_4 :
    botB2ba0_odBoxOk 23 ⟨53, 55, 2, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od23_5 :
    botB2ba0_odBoxOk 23 ⟨55, 57, 2, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od23_6 :
    botB2ba0_odBoxOk 23 ⟨57, 61, 2, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od23_7 :
    botB2ba0_odBoxOk 23 ⟨61, 65, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od23_8 :
    botB2ba0_odBoxOk 23 ⟨65, 69, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od23_9 :
    botB2ba0_odBoxOk 23 ⟨69, 77, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od23_10 :
    botB2ba0_odBoxOk 23 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba0_od23_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_pPos botB2ba0_pNeg
      botB2ba0_pPosCol botB2ba0_pNegCol 5170 5184 10500 10875 10000 23
      40 1 24 1 botB2ba0_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od23_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba0_od24_0 :
    botB2ba0_odBoxOk 24 ⟨50, 51, 2, 15, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2ba0_od24_1 :
    botB2ba0_odBoxOk 24 ⟨51, 52, 2, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od24_2 :
    botB2ba0_odBoxOk 24 ⟨26, 27, 1, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od24_3 :
    botB2ba0_odBoxOk 24 ⟨27, 28, 1, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od24_4 :
    botB2ba0_odBoxOk 24 ⟨28, 29, 1, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od24_5 :
    botB2ba0_odBoxOk 24 ⟨29, 31, 1, 11, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od24_6 :
    botB2ba0_odBoxOk 24 ⟨31, 33, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od24_7 :
    botB2ba0_odBoxOk 24 ⟨33, 35, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od24_8 :
    botB2ba0_odBoxOk 24 ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od24_9 :
    botB2ba0_odBoxOk 24 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba0_od24_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_pPos botB2ba0_pNeg
      botB2ba0_pPosCol botB2ba0_pNegCol 5170 5184 10500 10875 10000 24
      40 1 25 1 botB2ba0_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od24_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba0_od25_0 :
    botB2ba0_odBoxOk 25 ⟨52, 53, 2, 14, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba0_od25_1 :
    botB2ba0_odBoxOk 25 ⟨53, 54, 2, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od25_2 :
    botB2ba0_odBoxOk 25 ⟨54, 55, 2, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od25_3 :
    botB2ba0_odBoxOk 25 ⟨55, 57, 2, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od25_4 :
    botB2ba0_odBoxOk 25 ⟨57, 59, 2, 12, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od25_5 :
    botB2ba0_odBoxOk 25 ⟨59, 61, 2, 11, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od25_6 :
    botB2ba0_odBoxOk 25 ⟨61, 65, 2, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od25_7 :
    botB2ba0_odBoxOk 25 ⟨65, 69, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od25_8 :
    botB2ba0_odBoxOk 25 ⟨69, 73, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba0_od25_9 :
    botB2ba0_odBoxOk 25 ⟨73, 80, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba0_od25_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba0_pPos botB2ba0_pNeg
      botB2ba0_pPosCol botB2ba0_pNegCol 5170 5184 10500 10875 10000 25
      40 1 26 1 botB2ba0_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba0_od25_9 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
