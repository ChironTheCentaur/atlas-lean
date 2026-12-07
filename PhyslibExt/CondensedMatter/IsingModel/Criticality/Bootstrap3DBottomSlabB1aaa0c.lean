/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aaa0cCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aaa0cEven

/-!
# Mixed Odd Continuum (Final) for `[0.5170, 0.5184] x [0.5150, 0.5250]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..10]` for `botB1aaa0c` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB1aaa0c_od0_0 :
    botB1aaa0c_odBoxOk 0 ⟨12, 13, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od0_1 :
    botB1aaa0c_odBoxOk 0 ⟨13, 14, 4, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od0_2 :
    botB1aaa0c_odBoxOk 0 ⟨14, 15, 4, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od0_3 :
    botB1aaa0c_odBoxOk 0 ⟨15, 16, 4, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od0_4 :
    botB1aaa0c_odBoxOk 0 ⟨16, 17, 4, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od0_5 :
    botB1aaa0c_odBoxOk 0 ⟨17, 18, 4, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od0_6 :
    botB1aaa0c_odBoxOk 0 ⟨9, 10, 2, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od0_7 :
    botB1aaa0c_odBoxOk 0 ⟨10, 11, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od0_8 :
    botB1aaa0c_odBoxOk 0 ⟨11, 12, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od0_9 :
    botB1aaa0c_odBoxOk 0 ⟨12, 13, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od0_10 :
    botB1aaa0c_odBoxOk 0 ⟨13, 14, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od0_11 :
    botB1aaa0c_odBoxOk 0 ⟨7, 8, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od0_12 :
    botB1aaa0c_odBoxOk 0 ⟨8, 9, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od0_13 :
    botB1aaa0c_odBoxOk 0 ⟨9, 10, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od0_14 :
    botB1aaa0c_odBoxOk 0 ⟨10, 11, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od0_15 :
    botB1aaa0c_odBoxOk 0 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od0_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I botB1aaa0c_pPos botB1aaa0c_pNeg
      botB1aaa0c_pPosCol botB1aaa0c_pNegCol 2585 2592 2575 2625 5000 0
      12 1 3 1 botB1aaa0c_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od0_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1aaa0c_od1_0 :
    botB1aaa0c_odBoxOk 1 ⟨16, 17, 8, 10, 8, 4, true⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_1 :
    botB1aaa0c_odBoxOk 1 ⟨17, 18, 8, 10, 7, 4, true⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_2 :
    botB1aaa0c_odBoxOk 1 ⟨18, 19, 8, 10, 9, 1, true⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_3 :
    botB1aaa0c_odBoxOk 1 ⟨19, 20, 8, 10, 9, 1, true⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_4 :
    botB1aaa0c_odBoxOk 1 ⟨20, 21, 8, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_5 :
    botB1aaa0c_odBoxOk 1 ⟨21, 22, 8, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_6 :
    botB1aaa0c_odBoxOk 1 ⟨22, 23, 8, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_7 :
    botB1aaa0c_odBoxOk 1 ⟨23, 24, 8, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_8 :
    botB1aaa0c_odBoxOk 1 ⟨24, 25, 8, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_9 :
    botB1aaa0c_odBoxOk 1 ⟨25, 26, 8, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_10 :
    botB1aaa0c_odBoxOk 1 ⟨26, 27, 8, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_11 :
    botB1aaa0c_odBoxOk 1 ⟨27, 28, 8, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_12 :
    botB1aaa0c_odBoxOk 1 ⟨14, 15, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_13 :
    botB1aaa0c_odBoxOk 1 ⟨15, 16, 4, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_14 :
    botB1aaa0c_odBoxOk 1 ⟨16, 17, 4, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_15 :
    botB1aaa0c_odBoxOk 1 ⟨17, 18, 4, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_16 :
    botB1aaa0c_odBoxOk 1 ⟨9, 10, 2, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_17 :
    botB1aaa0c_odBoxOk 1 ⟨10, 11, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_18 :
    botB1aaa0c_odBoxOk 1 ⟨11, 12, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_19 :
    botB1aaa0c_odBoxOk 1 ⟨12, 13, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_20 :
    botB1aaa0c_odBoxOk 1 ⟨13, 14, 2, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_21 :
    botB1aaa0c_odBoxOk 1 ⟨7, 8, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_22 :
    botB1aaa0c_odBoxOk 1 ⟨8, 9, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_23 :
    botB1aaa0c_odBoxOk 1 ⟨9, 10, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_24 :
    botB1aaa0c_odBoxOk 1 ⟨10, 11, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_25 :
    botB1aaa0c_odBoxOk 1 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od1_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I botB1aaa0c_pPos botB1aaa0c_pNeg
      botB1aaa0c_pPosCol botB1aaa0c_pNegCol 2585 2592 2575 2625 5000 1
      12 1 2 1 botB1aaa0c_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od1_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1aaa0c_od2_0 :
    botB1aaa0c_odBoxOk 2 ⟨48, 49, 16, 9, 7, 4, true⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od2_1 :
    botB1aaa0c_odBoxOk 2 ⟨49, 51, 16, 9, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od2_2 :
    botB1aaa0c_odBoxOk 2 ⟨51, 55, 16, 9, 7, 4, true⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od2_3 :
    botB1aaa0c_odBoxOk 2 ⟨55, 59, 16, 9, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od2_4 :
    botB1aaa0c_odBoxOk 2 ⟨59, 63, 16, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od2_5 :
    botB1aaa0c_odBoxOk 2 ⟨63, 67, 16, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od2_6 :
    botB1aaa0c_odBoxOk 2 ⟨67, 71, 16, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od2_7 :
    botB1aaa0c_odBoxOk 2 ⟨71, 79, 16, 8, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od2_8 :
    botB1aaa0c_odBoxOk 2 ⟨79, 87, 16, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od2_9 :
    botB1aaa0c_odBoxOk 2 ⟨87, 95, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od2_10 :
    botB1aaa0c_odBoxOk 2 ⟨95, 103, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od2_11 :
    botB1aaa0c_odBoxOk 2 ⟨103, 111, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od2_12 :
    botB1aaa0c_odBoxOk 2 ⟨111, 127, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od2_13 :
    botB1aaa0c_odBoxOk 2 ⟨127, 143, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od2_14 :
    botB1aaa0c_odBoxOk 2 ⟨143, 159, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od2_15 :
    botB1aaa0c_odBoxOk 2 ⟨159, 175, 16, 3, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od2_16 :
    botB1aaa0c_odBoxOk 2 ⟨175, 192, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od2_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I botB1aaa0c_pPos botB1aaa0c_pNeg
      botB1aaa0c_pPosCol botB1aaa0c_pNegCol 2585 2592 2575 2625 5000 2
      12 1 3 1 botB1aaa0c_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od2_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1aaa0c_od3_0 :
    botB1aaa0c_odBoxOk 3 ⟨32, 33, 8, 8, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od3_1 :
    botB1aaa0c_odBoxOk 3 ⟨33, 34, 8, 8, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od3_2 :
    botB1aaa0c_odBoxOk 3 ⟨17, 18, 4, 8, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od3_3 :
    botB1aaa0c_odBoxOk 3 ⟨18, 19, 4, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od3_4 :
    botB1aaa0c_odBoxOk 3 ⟨19, 20, 4, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od3_5 :
    botB1aaa0c_odBoxOk 3 ⟨20, 21, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od3_6 :
    botB1aaa0c_odBoxOk 3 ⟨21, 23, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od3_7 :
    botB1aaa0c_odBoxOk 3 ⟨23, 25, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od3_8 :
    botB1aaa0c_odBoxOk 3 ⟨25, 27, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od3_9 :
    botB1aaa0c_odBoxOk 3 ⟨27, 29, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od3_10 :
    botB1aaa0c_odBoxOk 3 ⟨29, 33, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od3_11 :
    botB1aaa0c_odBoxOk 3 ⟨33, 37, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od3_12 :
    botB1aaa0c_odBoxOk 3 ⟨37, 41, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od3_13 :
    botB1aaa0c_odBoxOk 3 ⟨82, 89, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od3_14 :
    botB1aaa0c_odBoxOk 3 ⟨89, 96, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od3_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I botB1aaa0c_pPos botB1aaa0c_pNeg
      botB1aaa0c_pPosCol botB1aaa0c_pNegCol 2585 2592 2575 2625 5000 3
      12 1 4 1 botB1aaa0c_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od3_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1aaa0c_od4_0 :
    botB1aaa0c_odBoxOk 4 ⟨20, 21, 4, 7, 5, 3, true⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od4_1 :
    botB1aaa0c_odBoxOk 4 ⟨21, 23, 4, 7, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od4_2 :
    botB1aaa0c_odBoxOk 4 ⟨23, 25, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od4_3 :
    botB1aaa0c_odBoxOk 4 ⟨25, 27, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od4_4 :
    botB1aaa0c_odBoxOk 4 ⟨27, 29, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od4_5 :
    botB1aaa0c_odBoxOk 4 ⟨29, 33, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od4_6 :
    botB1aaa0c_odBoxOk 4 ⟨33, 37, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od4_7 :
    botB1aaa0c_odBoxOk 4 ⟨37, 41, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od4_8 :
    botB1aaa0c_odBoxOk 4 ⟨41, 48, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od4_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I botB1aaa0c_pPos botB1aaa0c_pNeg
      botB1aaa0c_pPosCol botB1aaa0c_pNegCol 2585 2592 2575 2625 5000 4
      12 1 5 1 botB1aaa0c_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od4_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1aaa0c_od5_0 :
    botB1aaa0c_odBoxOk 5 ⟨12, 13, 2, 6, 5, 3, true⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od5_1 :
    botB1aaa0c_odBoxOk 5 ⟨13, 14, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od5_2 :
    botB1aaa0c_odBoxOk 5 ⟨14, 15, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od5_3 :
    botB1aaa0c_odBoxOk 5 ⟨15, 16, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od5_4 :
    botB1aaa0c_odBoxOk 5 ⟨8, 9, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od5_5 :
    botB1aaa0c_odBoxOk 5 ⟨9, 10, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od5_6 :
    botB1aaa0c_odBoxOk 5 ⟨10, 11, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od5_7 :
    botB1aaa0c_odBoxOk 5 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od5_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I botB1aaa0c_pPos botB1aaa0c_pNeg
      botB1aaa0c_pPosCol botB1aaa0c_pNegCol 2585 2592 2575 2625 5000 5
      12 1 6 1 botB1aaa0c_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od5_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1aaa0c_od6_0 :
    botB1aaa0c_odBoxOk 6 ⟨14, 15, 2, 5, 4, 3, true⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od6_1 :
    botB1aaa0c_odBoxOk 6 ⟨15, 16, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od6_2 :
    botB1aaa0c_odBoxOk 6 ⟨16, 17, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od6_3 :
    botB1aaa0c_odBoxOk 6 ⟨17, 19, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od6_4 :
    botB1aaa0c_odBoxOk 6 ⟨19, 21, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od6_5 :
    botB1aaa0c_odBoxOk 6 ⟨21, 24, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od6_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I botB1aaa0c_pPos botB1aaa0c_pNeg
      botB1aaa0c_pPosCol botB1aaa0c_pNegCol 2585 2592 2575 2625 5000 6
      12 1 7 1 botB1aaa0c_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od6_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1aaa0c_od7_0 :
    botB1aaa0c_odBoxOk 7 ⟨16, 17, 2, 4, 4, 3, true⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od7_1 :
    botB1aaa0c_odBoxOk 7 ⟨17, 18, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od7_2 :
    botB1aaa0c_odBoxOk 7 ⟨18, 19, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od7_3 :
    botB1aaa0c_odBoxOk 7 ⟨19, 21, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od7_4 :
    botB1aaa0c_odBoxOk 7 ⟨42, 45, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od7_5 :
    botB1aaa0c_odBoxOk 7 ⟨45, 48, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od7_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I botB1aaa0c_pPos botB1aaa0c_pNeg
      botB1aaa0c_pPosCol botB1aaa0c_pNegCol 2585 2592 2575 2625 5000 7
      12 1 8 1 botB1aaa0c_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od7_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1aaa0c_od8_0 :
    botB1aaa0c_odBoxOk 8 ⟨18, 19, 2, 3, 3, 3, true⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od8_1 :
    botB1aaa0c_odBoxOk 8 ⟨19, 20, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od8_2 :
    botB1aaa0c_odBoxOk 8 ⟨10, 11, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od8_3 :
    botB1aaa0c_odBoxOk 8 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od8_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I botB1aaa0c_pPos botB1aaa0c_pNeg
      botB1aaa0c_pPosCol botB1aaa0c_pNegCol 2585 2592 2575 2625 5000 8
      12 1 9 1 botB1aaa0c_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od8_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1aaa0c_od9_0 :
    botB1aaa0c_odBoxOk 9 ⟨20, 21, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od9_1 :
    botB1aaa0c_odBoxOk 9 ⟨21, 22, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od9_2 :
    botB1aaa0c_odBoxOk 9 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od9_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I botB1aaa0c_pPos botB1aaa0c_pNeg
      botB1aaa0c_pPosCol botB1aaa0c_pNegCol 2585 2592 2575 2625 5000 9
      12 1 10 1 botB1aaa0c_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od9_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1aaa0c_od10_0 :
    botB1aaa0c_odBoxOk 10 ⟨22, 23, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od10_1 :
    botB1aaa0c_odBoxOk 10 ⟨23, 24, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa0c_od10_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I botB1aaa0c_pPos botB1aaa0c_pNeg
      botB1aaa0c_pPosCol botB1aaa0c_pNegCol 2585 2592 2575 2625 5000 10
      12 1 11 1 botB1aaa0c_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa0c_od10_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1aaa0c_odd_ok :
    checkOddContinuumFast s20_scale 9 s20_sqrt2I botB1aaa0c_pPos botB1aaa0c_pNeg
      botB1aaa0c_pPosCol botB1aaa0c_pNegCol 2585 2592 2575 2625 5000
      12 1 botB1aaa0c_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact botB1aaa0c_od0_ok
  | 1 => exact botB1aaa0c_od1_ok
  | 2 => exact botB1aaa0c_od2_ok
  | 3 => exact botB1aaa0c_od3_ok
  | 4 => exact botB1aaa0c_od4_ok
  | 5 => exact botB1aaa0c_od5_ok
  | 6 => exact botB1aaa0c_od6_ok
  | 7 => exact botB1aaa0c_od7_ok
  | 8 => exact botB1aaa0c_od8_ok
  | 9 => exact botB1aaa0c_od9_ok
  | 10 => exact botB1aaa0c_od10_ok
  | _ + 11 => simp [botB1aaa0c_oddSpins] at hℓ

theorem botB1aaa0c_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2585 : ℝ) / 5000 ≤ ds) (hs1 : ds ≤ (2592 : ℝ) / 5000)
    (he0 : (2575 : ℝ) / 5000 ≤ de) (he1 : de ≤ (2625 : ℝ) / 5000) :
    ¬ isingMixedODE.{u, v} 9 (by decide) ds de :=
  botB1aaa0c_excluded_of_cont botB1aaa0c_even_ok botB1aaa0c_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
