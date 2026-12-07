/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1b0Core

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5170, 0.5184] x [0.7000, 0.7500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..3]` for `botB1b0` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB1b0_od0_0 :
    botB1b0_odBoxOk 0 ⟨24, 25, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od0_1 :
    botB1b0_odBoxOk 0 ⟨25, 26, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od0_2 :
    botB1b0_odBoxOk 0 ⟨13, 14, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od0_3 :
    botB1b0_odBoxOk 0 ⟨14, 15, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od0_4 :
    botB1b0_odBoxOk 0 ⟨15, 16, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od0_5 :
    botB1b0_odBoxOk 0 ⟨16, 17, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od0_6 :
    botB1b0_odBoxOk 0 ⟨17, 18, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od0_7 :
    botB1b0_odBoxOk 0 ⟨18, 19, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od0_8 :
    botB1b0_odBoxOk 0 ⟨19, 20, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od0_9 :
    botB1b0_odBoxOk 0 ⟨20, 21, 4, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od0_10 :
    botB1b0_odBoxOk 0 ⟨21, 22, 4, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od0_11 :
    botB1b0_odBoxOk 0 ⟨11, 12, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od0_12 :
    botB1b0_odBoxOk 0 ⟨12, 13, 2, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od0_13 :
    botB1b0_odBoxOk 0 ⟨13, 14, 2, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od0_14 :
    botB1b0_odBoxOk 0 ⟨14, 15, 2, 13, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od0_15 :
    botB1b0_odBoxOk 0 ⟨15, 17, 2, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od0_16 :
    botB1b0_odBoxOk 0 ⟨17, 19, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od0_17 :
    botB1b0_odBoxOk 0 ⟨19, 21, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od0_18 :
    botB1b0_odBoxOk 0 ⟨21, 23, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od0_19 :
    botB1b0_odBoxOk 0 ⟨23, 27, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od0_20 :
    botB1b0_odBoxOk 0 ⟨27, 31, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od0_21 :
    botB1b0_odBoxOk 0 ⟨31, 35, 2, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od0_22 :
    botB1b0_odBoxOk 0 ⟨35, 40, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB1b0_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b0_pPos botB1b0_pNeg
      botB1b0_pPosCol botB1b0_pNegCol 2585 2592 3500 3750 5000 0
      20 1 3 1 botB1b0_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od0_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1b0_od1_0 :
    botB1b0_odBoxOk 1 ⟨16, 17, 8, 18, 9, 4, true⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_1 :
    botB1b0_odBoxOk 1 ⟨17, 18, 8, 18, 8, 4, true⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_2 :
    botB1b0_odBoxOk 1 ⟨18, 19, 8, 18, 8, 4, true⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_3 :
    botB1b0_odBoxOk 1 ⟨19, 20, 8, 18, 12, 1, true⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_4 :
    botB1b0_odBoxOk 1 ⟨20, 21, 8, 18, 9, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_5 :
    botB1b0_odBoxOk 1 ⟨21, 22, 8, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_6 :
    botB1b0_odBoxOk 1 ⟨22, 23, 8, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_7 :
    botB1b0_odBoxOk 1 ⟨23, 24, 8, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_8 :
    botB1b0_odBoxOk 1 ⟨24, 25, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_9 :
    botB1b0_odBoxOk 1 ⟨25, 26, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_10 :
    botB1b0_odBoxOk 1 ⟨26, 27, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_11 :
    botB1b0_odBoxOk 1 ⟨27, 28, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_12 :
    botB1b0_odBoxOk 1 ⟨28, 29, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_13 :
    botB1b0_odBoxOk 1 ⟨29, 31, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_14 :
    botB1b0_odBoxOk 1 ⟨31, 33, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_15 :
    botB1b0_odBoxOk 1 ⟨33, 35, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_16 :
    botB1b0_odBoxOk 1 ⟨35, 37, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_17 :
    botB1b0_odBoxOk 1 ⟨37, 39, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_18 :
    botB1b0_odBoxOk 1 ⟨39, 43, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_19 :
    botB1b0_odBoxOk 1 ⟨43, 47, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_20 :
    botB1b0_odBoxOk 1 ⟨47, 51, 8, 15, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_21 :
    botB1b0_odBoxOk 1 ⟨51, 55, 8, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_22 :
    botB1b0_odBoxOk 1 ⟨55, 63, 8, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_23 :
    botB1b0_odBoxOk 1 ⟨63, 71, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_24 :
    botB1b0_odBoxOk 1 ⟨71, 79, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_25 :
    botB1b0_odBoxOk 1 ⟨79, 87, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_26 :
    botB1b0_odBoxOk 1 ⟨87, 95, 8, 10, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_27 :
    botB1b0_odBoxOk 1 ⟨95, 111, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_28 :
    botB1b0_odBoxOk 1 ⟨111, 127, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_29 :
    botB1b0_odBoxOk 1 ⟨127, 143, 8, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od1_30 :
    botB1b0_odBoxOk 1 ⟨143, 160, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB1b0_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b0_pPos botB1b0_pNeg
      botB1b0_pPosCol botB1b0_pNegCol 2585 2592 3500 3750 5000 1
      20 1 2 1 botB1b0_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od1_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1b0_od2_0 :
    botB1b0_odBoxOk 2 ⟨48, 49, 16, 17, 7, 4, true⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_1 :
    botB1b0_odBoxOk 2 ⟨49, 50, 16, 17, 8, 4, true⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_2 :
    botB1b0_odBoxOk 2 ⟨50, 51, 16, 17, 9, 1, true⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_3 :
    botB1b0_odBoxOk 2 ⟨51, 53, 16, 17, 8, 4, true⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_4 :
    botB1b0_odBoxOk 2 ⟨53, 55, 16, 17, 8, 1, true⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_5 :
    botB1b0_odBoxOk 2 ⟨55, 57, 16, 17, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_6 :
    botB1b0_odBoxOk 2 ⟨57, 59, 16, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_7 :
    botB1b0_odBoxOk 2 ⟨59, 63, 16, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_8 :
    botB1b0_odBoxOk 2 ⟨63, 67, 16, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_9 :
    botB1b0_odBoxOk 2 ⟨67, 71, 16, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_10 :
    botB1b0_odBoxOk 2 ⟨71, 75, 16, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_11 :
    botB1b0_odBoxOk 2 ⟨75, 79, 16, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_12 :
    botB1b0_odBoxOk 2 ⟨79, 83, 16, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_13 :
    botB1b0_odBoxOk 2 ⟨83, 87, 16, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_14 :
    botB1b0_odBoxOk 2 ⟨87, 91, 16, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_15 :
    botB1b0_odBoxOk 2 ⟨91, 99, 16, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_16 :
    botB1b0_odBoxOk 2 ⟨99, 107, 16, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_17 :
    botB1b0_odBoxOk 2 ⟨107, 115, 16, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_18 :
    botB1b0_odBoxOk 2 ⟨115, 123, 16, 13, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_19 :
    botB1b0_odBoxOk 2 ⟨123, 139, 16, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_20 :
    botB1b0_odBoxOk 2 ⟨139, 155, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_21 :
    botB1b0_odBoxOk 2 ⟨155, 171, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_22 :
    botB1b0_odBoxOk 2 ⟨171, 187, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_23 :
    botB1b0_odBoxOk 2 ⟨187, 219, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_24 :
    botB1b0_odBoxOk 2 ⟨219, 251, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_25 :
    botB1b0_odBoxOk 2 ⟨251, 283, 16, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od2_26 :
    botB1b0_odBoxOk 2 ⟨283, 320, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB1b0_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b0_pPos botB1b0_pNeg
      botB1b0_pPosCol botB1b0_pNegCol 2585 2592 3500 3750 5000 2
      20 1 3 1 botB1b0_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od2_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1b0_od3_0 :
    botB1b0_odBoxOk 3 ⟨32, 33, 8, 16, 8, 4, true⟩ = true := by
  decide +kernel
private theorem botB1b0_od3_1 :
    botB1b0_odBoxOk 3 ⟨33, 34, 8, 16, 8, 4, true⟩ = true := by
  decide +kernel
private theorem botB1b0_od3_2 :
    botB1b0_odBoxOk 3 ⟨34, 35, 8, 16, 8, 1, true⟩ = true := by
  decide +kernel
private theorem botB1b0_od3_3 :
    botB1b0_odBoxOk 3 ⟨35, 36, 8, 16, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB1b0_od3_4 :
    botB1b0_odBoxOk 3 ⟨36, 37, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od3_5 :
    botB1b0_odBoxOk 3 ⟨37, 39, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od3_6 :
    botB1b0_odBoxOk 3 ⟨39, 41, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od3_7 :
    botB1b0_odBoxOk 3 ⟨41, 43, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od3_8 :
    botB1b0_odBoxOk 3 ⟨43, 47, 8, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od3_9 :
    botB1b0_odBoxOk 3 ⟨47, 51, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od3_10 :
    botB1b0_odBoxOk 3 ⟨51, 55, 8, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od3_11 :
    botB1b0_odBoxOk 3 ⟨55, 59, 8, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od3_12 :
    botB1b0_odBoxOk 3 ⟨59, 67, 8, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od3_13 :
    botB1b0_odBoxOk 3 ⟨67, 75, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od3_14 :
    botB1b0_odBoxOk 3 ⟨75, 83, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od3_15 :
    botB1b0_odBoxOk 3 ⟨83, 91, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od3_16 :
    botB1b0_odBoxOk 3 ⟨91, 99, 8, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od3_17 :
    botB1b0_odBoxOk 3 ⟨99, 115, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od3_18 :
    botB1b0_odBoxOk 3 ⟨115, 131, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od3_19 :
    botB1b0_odBoxOk 3 ⟨262, 291, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b0_od3_20 :
    botB1b0_odBoxOk 3 ⟨291, 320, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB1b0_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b0_pPos botB1b0_pNeg
      botB1b0_pPosCol botB1b0_pNegCol 2585 2592 3500 3750 5000 3
      20 1 4 1 botB1b0_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b0_od3_20 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
