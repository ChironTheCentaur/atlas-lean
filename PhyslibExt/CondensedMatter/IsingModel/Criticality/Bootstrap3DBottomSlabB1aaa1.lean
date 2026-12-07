/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aaa1Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aaa1Even
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aaa1Odd0

/-!
# Mixed Odd Continuum (Final) for `[0.5170, 0.5184] x [0.5250, 0.5500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..10]` for `botB1aaa1` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB1aaa1_od2_0 :
    botB1aaa1_odBoxOk 2 ⟨384, 385, 128, 9, 9, 5, true⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od2_1 :
    botB1aaa1_odBoxOk 2 ⟨385, 386, 128, 11, 11, 5, true⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od2_2 :
    botB1aaa1_odBoxOk 2 ⟨193, 194, 64, 9, 9, 5, true⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od2_3 :
    botB1aaa1_odBoxOk 2 ⟨97, 98, 32, 9, 7, 4, true⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od2_4 :
    botB1aaa1_odBoxOk 2 ⟨49, 50, 16, 9, 9, 1, true⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od2_5 :
    botB1aaa1_odBoxOk 2 ⟨25, 26, 8, 9, 8, 1, true⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od2_6 :
    botB1aaa1_odBoxOk 2 ⟨13, 14, 4, 9, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od2_7 :
    botB1aaa1_odBoxOk 2 ⟨14, 15, 4, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od2_8 :
    botB1aaa1_odBoxOk 2 ⟨15, 16, 4, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od2_9 :
    botB1aaa1_odBoxOk 2 ⟨16, 17, 4, 8, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od2_10 :
    botB1aaa1_odBoxOk 2 ⟨17, 18, 4, 8, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od2_11 :
    botB1aaa1_odBoxOk 2 ⟨9, 10, 2, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od2_12 :
    botB1aaa1_odBoxOk 2 ⟨10, 11, 2, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od2_13 :
    botB1aaa1_odBoxOk 2 ⟨11, 12, 2, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od2_14 :
    botB1aaa1_odBoxOk 2 ⟨12, 13, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od2_15 :
    botB1aaa1_odBoxOk 2 ⟨13, 14, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od2_16 :
    botB1aaa1_odBoxOk 2 ⟨7, 8, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od2_17 :
    botB1aaa1_odBoxOk 2 ⟨8, 9, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od2_18 :
    botB1aaa1_odBoxOk 2 ⟨9, 10, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od2_19 :
    botB1aaa1_odBoxOk 2 ⟨10, 11, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od2_20 :
    botB1aaa1_odBoxOk 2 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od2_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I botB1aaa1_pPos botB1aaa1_pNeg
      botB1aaa1_pPosCol botB1aaa1_pNegCol 2585 2592 2625 2750 5000 2
      12 1 3 1 botB1aaa1_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od2_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1aaa1_od3_0 :
    botB1aaa1_odBoxOk 3 ⟨64, 65, 16, 8, 7, 4, true⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od3_1 :
    botB1aaa1_odBoxOk 3 ⟨65, 67, 16, 8, 7, 4, true⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od3_2 :
    botB1aaa1_odBoxOk 3 ⟨67, 69, 16, 8, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od3_3 :
    botB1aaa1_odBoxOk 3 ⟨69, 73, 16, 8, 7, 4, true⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od3_4 :
    botB1aaa1_odBoxOk 3 ⟨73, 77, 16, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od3_5 :
    botB1aaa1_odBoxOk 3 ⟨77, 81, 16, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od3_6 :
    botB1aaa1_odBoxOk 3 ⟨81, 85, 16, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od3_7 :
    botB1aaa1_odBoxOk 3 ⟨85, 93, 16, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od3_8 :
    botB1aaa1_odBoxOk 3 ⟨93, 101, 16, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od3_9 :
    botB1aaa1_odBoxOk 3 ⟨101, 109, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od3_10 :
    botB1aaa1_odBoxOk 3 ⟨109, 117, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od3_11 :
    botB1aaa1_odBoxOk 3 ⟨117, 133, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od3_12 :
    botB1aaa1_odBoxOk 3 ⟨133, 149, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od3_13 :
    botB1aaa1_odBoxOk 3 ⟨149, 165, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od3_14 :
    botB1aaa1_odBoxOk 3 ⟨165, 192, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od3_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I botB1aaa1_pPos botB1aaa1_pNeg
      botB1aaa1_pPosCol botB1aaa1_pNegCol 2585 2592 2625 2750 5000 3
      12 1 4 1 botB1aaa1_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od3_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1aaa1_od4_0 :
    botB1aaa1_odBoxOk 4 ⟨20, 21, 4, 7, 4, 4, true⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od4_1 :
    botB1aaa1_odBoxOk 4 ⟨21, 23, 4, 7, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od4_2 :
    botB1aaa1_odBoxOk 4 ⟨23, 25, 4, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od4_3 :
    botB1aaa1_odBoxOk 4 ⟨25, 27, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od4_4 :
    botB1aaa1_odBoxOk 4 ⟨27, 29, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od4_5 :
    botB1aaa1_odBoxOk 4 ⟨29, 33, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od4_6 :
    botB1aaa1_odBoxOk 4 ⟨33, 37, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od4_7 :
    botB1aaa1_odBoxOk 4 ⟨37, 41, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od4_8 :
    botB1aaa1_odBoxOk 4 ⟨41, 48, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od4_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I botB1aaa1_pPos botB1aaa1_pNeg
      botB1aaa1_pPosCol botB1aaa1_pNegCol 2585 2592 2625 2750 5000 4
      12 1 5 1 botB1aaa1_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od4_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1aaa1_od5_0 :
    botB1aaa1_odBoxOk 5 ⟨12, 13, 2, 6, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od5_1 :
    botB1aaa1_odBoxOk 5 ⟨13, 14, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od5_2 :
    botB1aaa1_odBoxOk 5 ⟨14, 15, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od5_3 :
    botB1aaa1_odBoxOk 5 ⟨15, 16, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od5_4 :
    botB1aaa1_odBoxOk 5 ⟨8, 9, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od5_5 :
    botB1aaa1_odBoxOk 5 ⟨9, 10, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od5_6 :
    botB1aaa1_odBoxOk 5 ⟨10, 11, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od5_7 :
    botB1aaa1_odBoxOk 5 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od5_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I botB1aaa1_pPos botB1aaa1_pNeg
      botB1aaa1_pPosCol botB1aaa1_pNegCol 2585 2592 2625 2750 5000 5
      12 1 6 1 botB1aaa1_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od5_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1aaa1_od6_0 :
    botB1aaa1_odBoxOk 6 ⟨14, 15, 2, 5, 4, 3, true⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od6_1 :
    botB1aaa1_odBoxOk 6 ⟨15, 16, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od6_2 :
    botB1aaa1_odBoxOk 6 ⟨16, 17, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od6_3 :
    botB1aaa1_odBoxOk 6 ⟨17, 19, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od6_4 :
    botB1aaa1_odBoxOk 6 ⟨19, 21, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od6_5 :
    botB1aaa1_odBoxOk 6 ⟨21, 24, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od6_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I botB1aaa1_pPos botB1aaa1_pNeg
      botB1aaa1_pPosCol botB1aaa1_pNegCol 2585 2592 2625 2750 5000 6
      12 1 7 1 botB1aaa1_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od6_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1aaa1_od7_0 :
    botB1aaa1_odBoxOk 7 ⟨16, 17, 2, 4, 4, 3, true⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od7_1 :
    botB1aaa1_odBoxOk 7 ⟨17, 18, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od7_2 :
    botB1aaa1_odBoxOk 7 ⟨18, 19, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od7_3 :
    botB1aaa1_odBoxOk 7 ⟨19, 21, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od7_4 :
    botB1aaa1_odBoxOk 7 ⟨42, 45, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od7_5 :
    botB1aaa1_odBoxOk 7 ⟨45, 48, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od7_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I botB1aaa1_pPos botB1aaa1_pNeg
      botB1aaa1_pPosCol botB1aaa1_pNegCol 2585 2592 2625 2750 5000 7
      12 1 8 1 botB1aaa1_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od7_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1aaa1_od8_0 :
    botB1aaa1_odBoxOk 8 ⟨18, 19, 2, 3, 3, 3, true⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od8_1 :
    botB1aaa1_odBoxOk 8 ⟨19, 20, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od8_2 :
    botB1aaa1_odBoxOk 8 ⟨10, 11, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od8_3 :
    botB1aaa1_odBoxOk 8 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od8_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I botB1aaa1_pPos botB1aaa1_pNeg
      botB1aaa1_pPosCol botB1aaa1_pNegCol 2585 2592 2625 2750 5000 8
      12 1 9 1 botB1aaa1_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od8_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1aaa1_od9_0 :
    botB1aaa1_odBoxOk 9 ⟨20, 21, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od9_1 :
    botB1aaa1_odBoxOk 9 ⟨21, 22, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od9_2 :
    botB1aaa1_odBoxOk 9 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od9_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I botB1aaa1_pPos botB1aaa1_pNeg
      botB1aaa1_pPosCol botB1aaa1_pNegCol 2585 2592 2625 2750 5000 9
      12 1 10 1 botB1aaa1_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od9_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1aaa1_od10_0 :
    botB1aaa1_odBoxOk 10 ⟨22, 23, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od10_1 :
    botB1aaa1_odBoxOk 10 ⟨23, 24, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB1aaa1_od10_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I botB1aaa1_pPos botB1aaa1_pNeg
      botB1aaa1_pPosCol botB1aaa1_pNegCol 2585 2592 2625 2750 5000 10
      12 1 11 1 botB1aaa1_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1aaa1_od10_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1aaa1_odd_ok :
    checkOddContinuumFast s20_scale 9 s20_sqrt2I botB1aaa1_pPos botB1aaa1_pNeg
      botB1aaa1_pPosCol botB1aaa1_pNegCol 2585 2592 2625 2750 5000
      12 1 botB1aaa1_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact botB1aaa1_od0_ok
  | 1 => exact botB1aaa1_od1_ok
  | 2 => exact botB1aaa1_od2_ok
  | 3 => exact botB1aaa1_od3_ok
  | 4 => exact botB1aaa1_od4_ok
  | 5 => exact botB1aaa1_od5_ok
  | 6 => exact botB1aaa1_od6_ok
  | 7 => exact botB1aaa1_od7_ok
  | 8 => exact botB1aaa1_od8_ok
  | 9 => exact botB1aaa1_od9_ok
  | 10 => exact botB1aaa1_od10_ok
  | _ + 11 => simp [botB1aaa1_oddSpins] at hℓ

theorem botB1aaa1_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2585 : ℝ) / 5000 ≤ ds) (hs1 : ds ≤ (2592 : ℝ) / 5000)
    (he0 : (2625 : ℝ) / 5000 ≤ de) (he1 : de ≤ (2750 : ℝ) / 5000) :
    ¬ isingMixedODE.{u, v} 9 (by decide) ds de :=
  botB1aaa1_excluded_of_cont botB1aaa1_even_ok botB1aaa1_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
