/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb0Core

/-!
# Mixed Odd Continuum Chunk 2 for `[0.5170, 0.5184] x [1.125000, 1.162500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [14..25]` for `botB2bb0` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2bb0_od14_0 :
    botB2bb0_odBoxOk 14 ⟨30, 31, 2, 21, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2bb0_od14_1 :
    botB2bb0_odBoxOk 14 ⟨31, 32, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od14_2 :
    botB2bb0_odBoxOk 14 ⟨32, 33, 2, 20, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od14_3 :
    botB2bb0_odBoxOk 14 ⟨33, 35, 2, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od14_4 :
    botB2bb0_odBoxOk 14 ⟨35, 37, 2, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od14_5 :
    botB2bb0_odBoxOk 14 ⟨37, 39, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od14_6 :
    botB2bb0_odBoxOk 14 ⟨39, 43, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od14_7 :
    botB2bb0_odBoxOk 14 ⟨43, 47, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od14_8 :
    botB2bb0_odBoxOk 14 ⟨47, 51, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od14_9 :
    botB2bb0_odBoxOk 14 ⟨51, 55, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od14_10 :
    botB2bb0_odBoxOk 14 ⟨55, 63, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od14_11 :
    botB2bb0_odBoxOk 14 ⟨63, 71, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od14_12 :
    botB2bb0_odBoxOk 14 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb0_od14_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_pPos botB2bb0_pNeg
      botB2bb0_pPosCol botB2bb0_pNegCol 5170 5184 11250 11625 10000 14
      36 1 15 1 botB2bb0_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od14_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb0_od15_0 :
    botB2bb0_odBoxOk 15 ⟨32, 33, 2, 20, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb0_od15_1 :
    botB2bb0_odBoxOk 15 ⟨66, 67, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od15_2 :
    botB2bb0_odBoxOk 15 ⟨67, 69, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od15_3 :
    botB2bb0_odBoxOk 15 ⟨69, 71, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od15_4 :
    botB2bb0_odBoxOk 15 ⟨71, 73, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od15_5 :
    botB2bb0_odBoxOk 15 ⟨73, 77, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od15_6 :
    botB2bb0_odBoxOk 15 ⟨77, 81, 4, 17, 10, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od15_7 :
    botB2bb0_odBoxOk 15 ⟨81, 89, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od15_8 :
    botB2bb0_odBoxOk 15 ⟨89, 97, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od15_9 :
    botB2bb0_odBoxOk 15 ⟨97, 105, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od15_10 :
    botB2bb0_odBoxOk 15 ⟨105, 113, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od15_11 :
    botB2bb0_odBoxOk 15 ⟨113, 129, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od15_12 :
    botB2bb0_odBoxOk 15 ⟨129, 144, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb0_od15_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_pPos botB2bb0_pNeg
      botB2bb0_pPosCol botB2bb0_pNegCol 5170 5184 11250 11625 10000 15
      36 1 16 1 botB2bb0_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od15_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb0_od16_0 :
    botB2bb0_odBoxOk 16 ⟨34, 35, 2, 19, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2bb0_od16_1 :
    botB2bb0_odBoxOk 16 ⟨35, 36, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od16_2 :
    botB2bb0_odBoxOk 16 ⟨36, 37, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od16_3 :
    botB2bb0_odBoxOk 16 ⟨37, 39, 2, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od16_4 :
    botB2bb0_odBoxOk 16 ⟨39, 41, 2, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od16_5 :
    botB2bb0_odBoxOk 16 ⟨41, 43, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od16_6 :
    botB2bb0_odBoxOk 16 ⟨43, 47, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od16_7 :
    botB2bb0_odBoxOk 16 ⟨47, 51, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od16_8 :
    botB2bb0_odBoxOk 16 ⟨51, 55, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od16_9 :
    botB2bb0_odBoxOk 16 ⟨55, 59, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od16_10 :
    botB2bb0_odBoxOk 16 ⟨59, 67, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od16_11 :
    botB2bb0_odBoxOk 16 ⟨67, 72, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb0_od16_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_pPos botB2bb0_pNeg
      botB2bb0_pPosCol botB2bb0_pNegCol 5170 5184 11250 11625 10000 16
      36 1 17 1 botB2bb0_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od16_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb0_od17_0 :
    botB2bb0_odBoxOk 17 ⟨36, 37, 2, 18, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb0_od17_1 :
    botB2bb0_odBoxOk 17 ⟨74, 75, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od17_2 :
    botB2bb0_odBoxOk 17 ⟨75, 77, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od17_3 :
    botB2bb0_odBoxOk 17 ⟨77, 79, 4, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od17_4 :
    botB2bb0_odBoxOk 17 ⟨79, 83, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od17_5 :
    botB2bb0_odBoxOk 17 ⟨83, 87, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od17_6 :
    botB2bb0_odBoxOk 17 ⟨87, 91, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od17_7 :
    botB2bb0_odBoxOk 17 ⟨91, 99, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od17_8 :
    botB2bb0_odBoxOk 17 ⟨99, 107, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od17_9 :
    botB2bb0_odBoxOk 17 ⟨107, 115, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od17_10 :
    botB2bb0_odBoxOk 17 ⟨115, 131, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od17_11 :
    botB2bb0_odBoxOk 17 ⟨131, 144, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb0_od17_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_pPos botB2bb0_pNeg
      botB2bb0_pPosCol botB2bb0_pNegCol 5170 5184 11250 11625 10000 17
      36 1 18 1 botB2bb0_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od17_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb0_od18_0 :
    botB2bb0_odBoxOk 18 ⟨38, 39, 2, 17, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2bb0_od18_1 :
    botB2bb0_odBoxOk 18 ⟨39, 40, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od18_2 :
    botB2bb0_odBoxOk 18 ⟨40, 41, 2, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od18_3 :
    botB2bb0_odBoxOk 18 ⟨41, 43, 2, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od18_4 :
    botB2bb0_odBoxOk 18 ⟨43, 45, 2, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od18_5 :
    botB2bb0_odBoxOk 18 ⟨45, 47, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od18_6 :
    botB2bb0_odBoxOk 18 ⟨47, 51, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od18_7 :
    botB2bb0_odBoxOk 18 ⟨51, 55, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od18_8 :
    botB2bb0_odBoxOk 18 ⟨55, 59, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od18_9 :
    botB2bb0_odBoxOk 18 ⟨59, 63, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od18_10 :
    botB2bb0_odBoxOk 18 ⟨63, 71, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od18_11 :
    botB2bb0_odBoxOk 18 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb0_od18_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_pPos botB2bb0_pNeg
      botB2bb0_pPosCol botB2bb0_pNegCol 5170 5184 11250 11625 10000 18
      36 1 19 1 botB2bb0_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od18_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb0_od19_0 :
    botB2bb0_odBoxOk 19 ⟨40, 41, 2, 16, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb0_od19_1 :
    botB2bb0_odBoxOk 19 ⟨82, 83, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od19_2 :
    botB2bb0_odBoxOk 19 ⟨83, 85, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od19_3 :
    botB2bb0_odBoxOk 19 ⟨85, 87, 4, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od19_4 :
    botB2bb0_odBoxOk 19 ⟨87, 91, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od19_5 :
    botB2bb0_odBoxOk 19 ⟨91, 95, 4, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od19_6 :
    botB2bb0_odBoxOk 19 ⟨95, 99, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od19_7 :
    botB2bb0_odBoxOk 19 ⟨99, 107, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od19_8 :
    botB2bb0_odBoxOk 19 ⟨107, 115, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od19_9 :
    botB2bb0_odBoxOk 19 ⟨115, 123, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od19_10 :
    botB2bb0_odBoxOk 19 ⟨123, 139, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od19_11 :
    botB2bb0_odBoxOk 19 ⟨139, 144, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb0_od19_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_pPos botB2bb0_pNeg
      botB2bb0_pPosCol botB2bb0_pNegCol 5170 5184 11250 11625 10000 19
      36 1 20 1 botB2bb0_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od19_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb0_od20_0 :
    botB2bb0_odBoxOk 20 ⟨42, 43, 2, 15, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2bb0_od20_1 :
    botB2bb0_odBoxOk 20 ⟨43, 44, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od20_2 :
    botB2bb0_odBoxOk 20 ⟨44, 45, 2, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od20_3 :
    botB2bb0_odBoxOk 20 ⟨45, 47, 2, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od20_4 :
    botB2bb0_odBoxOk 20 ⟨47, 49, 2, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od20_5 :
    botB2bb0_odBoxOk 20 ⟨49, 51, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od20_6 :
    botB2bb0_odBoxOk 20 ⟨51, 55, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od20_7 :
    botB2bb0_odBoxOk 20 ⟨55, 59, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od20_8 :
    botB2bb0_odBoxOk 20 ⟨59, 63, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od20_9 :
    botB2bb0_odBoxOk 20 ⟨63, 71, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od20_10 :
    botB2bb0_odBoxOk 20 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb0_od20_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_pPos botB2bb0_pNeg
      botB2bb0_pPosCol botB2bb0_pNegCol 5170 5184 11250 11625 10000 20
      36 1 21 1 botB2bb0_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od20_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb0_od21_0 :
    botB2bb0_odBoxOk 21 ⟨44, 45, 2, 14, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb0_od21_1 :
    botB2bb0_odBoxOk 21 ⟨90, 91, 4, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od21_2 :
    botB2bb0_odBoxOk 21 ⟨91, 93, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od21_3 :
    botB2bb0_odBoxOk 21 ⟨93, 95, 4, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od21_4 :
    botB2bb0_odBoxOk 21 ⟨95, 99, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od21_5 :
    botB2bb0_odBoxOk 21 ⟨99, 103, 4, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od21_6 :
    botB2bb0_odBoxOk 21 ⟨103, 111, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od21_7 :
    botB2bb0_odBoxOk 21 ⟨111, 119, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od21_8 :
    botB2bb0_odBoxOk 21 ⟨119, 127, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od21_9 :
    botB2bb0_odBoxOk 21 ⟨127, 143, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od21_10 :
    botB2bb0_odBoxOk 21 ⟨143, 144, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb0_od21_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_pPos botB2bb0_pNeg
      botB2bb0_pPosCol botB2bb0_pNegCol 5170 5184 11250 11625 10000 21
      36 1 22 1 botB2bb0_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od21_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb0_od22_0 :
    botB2bb0_odBoxOk 22 ⟨46, 47, 2, 13, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2bb0_od22_1 :
    botB2bb0_odBoxOk 22 ⟨47, 48, 2, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od22_2 :
    botB2bb0_odBoxOk 22 ⟨24, 25, 1, 12, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od22_3 :
    botB2bb0_odBoxOk 22 ⟨25, 26, 1, 11, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od22_4 :
    botB2bb0_odBoxOk 22 ⟨26, 27, 1, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od22_5 :
    botB2bb0_odBoxOk 22 ⟨27, 29, 1, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od22_6 :
    botB2bb0_odBoxOk 22 ⟨29, 31, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od22_7 :
    botB2bb0_odBoxOk 22 ⟨31, 33, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od22_8 :
    botB2bb0_odBoxOk 22 ⟨33, 36, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb0_od22_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_pPos botB2bb0_pNeg
      botB2bb0_pPosCol botB2bb0_pNegCol 5170 5184 11250 11625 10000 22
      36 1 23 1 botB2bb0_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od22_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb0_od23_0 :
    botB2bb0_odBoxOk 23 ⟨48, 49, 2, 12, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb0_od23_1 :
    botB2bb0_odBoxOk 23 ⟨98, 99, 4, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od23_2 :
    botB2bb0_odBoxOk 23 ⟨99, 101, 4, 12, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od23_3 :
    botB2bb0_odBoxOk 23 ⟨101, 103, 4, 11, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od23_4 :
    botB2bb0_odBoxOk 23 ⟨103, 107, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od23_5 :
    botB2bb0_odBoxOk 23 ⟨107, 111, 4, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od23_6 :
    botB2bb0_odBoxOk 23 ⟨111, 119, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od23_7 :
    botB2bb0_odBoxOk 23 ⟨119, 127, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od23_8 :
    botB2bb0_odBoxOk 23 ⟨127, 135, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od23_9 :
    botB2bb0_odBoxOk 23 ⟨135, 144, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb0_od23_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_pPos botB2bb0_pNeg
      botB2bb0_pPosCol botB2bb0_pNegCol 5170 5184 11250 11625 10000 23
      36 1 24 1 botB2bb0_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od23_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb0_od24_0 :
    botB2bb0_odBoxOk 24 ⟨50, 51, 2, 11, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2bb0_od24_1 :
    botB2bb0_odBoxOk 24 ⟨51, 52, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od24_2 :
    botB2bb0_odBoxOk 24 ⟨26, 27, 1, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od24_3 :
    botB2bb0_odBoxOk 24 ⟨27, 28, 1, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od24_4 :
    botB2bb0_odBoxOk 24 ⟨28, 29, 1, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od24_5 :
    botB2bb0_odBoxOk 24 ⟨29, 31, 1, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od24_6 :
    botB2bb0_odBoxOk 24 ⟨31, 33, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od24_7 :
    botB2bb0_odBoxOk 24 ⟨33, 36, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb0_od24_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_pPos botB2bb0_pNeg
      botB2bb0_pPosCol botB2bb0_pNegCol 5170 5184 11250 11625 10000 24
      36 1 25 1 botB2bb0_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od24_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb0_od25_0 :
    botB2bb0_odBoxOk 25 ⟨52, 53, 2, 10, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb0_od25_1 :
    botB2bb0_odBoxOk 25 ⟨106, 107, 4, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od25_2 :
    botB2bb0_odBoxOk 25 ⟨107, 109, 4, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od25_3 :
    botB2bb0_odBoxOk 25 ⟨109, 113, 4, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od25_4 :
    botB2bb0_odBoxOk 25 ⟨113, 117, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od25_5 :
    botB2bb0_odBoxOk 25 ⟨117, 121, 4, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od25_6 :
    botB2bb0_odBoxOk 25 ⟨121, 129, 4, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od25_7 :
    botB2bb0_odBoxOk 25 ⟨258, 273, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od25_8 :
    botB2bb0_odBoxOk 25 ⟨273, 288, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb0_od25_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_pPos botB2bb0_pNeg
      botB2bb0_pPosCol botB2bb0_pNegCol 5170 5184 11250 11625 10000 25
      36 1 26 1 botB2bb0_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od25_8 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
