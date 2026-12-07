/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1LoAT1aCore

/-!
# Mixed Odd Continuum (Final) for `[0.5030, 0.5060] x [0.6250, 0.6625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..10]` for `lm1LoAT1a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1LoAT1a_od0_0 :
    lm1LoAT1a_odBoxOk 0 ⟨12, 13, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od0_1 :
    lm1LoAT1a_odBoxOk 0 ⟨13, 15, 4, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od0_2 :
    lm1LoAT1a_odBoxOk 0 ⟨15, 17, 4, 9, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od0_3 :
    lm1LoAT1a_odBoxOk 0 ⟨17, 19, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od0_4 :
    lm1LoAT1a_odBoxOk 0 ⟨19, 21, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od0_5 :
    lm1LoAT1a_odBoxOk 0 ⟨21, 23, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od0_6 :
    lm1LoAT1a_odBoxOk 0 ⟨23, 25, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od0_7 :
    lm1LoAT1a_odBoxOk 0 ⟨25, 29, 4, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od0_8 :
    lm1LoAT1a_odBoxOk 0 ⟨29, 33, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od0_9 :
    lm1LoAT1a_odBoxOk 0 ⟨33, 37, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od0_10 :
    lm1LoAT1a_odBoxOk 0 ⟨37, 41, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od0_11 :
    lm1LoAT1a_odBoxOk 0 ⟨41, 48, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I lm1LoAT1a_pPos lm1LoAT1a_pNeg
      lm1LoAT1a_pPosCol lm1LoAT1a_pNegCol 1006 1012 1250 1325 2000 0
      12 1 3 1 lm1LoAT1a_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od0_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1LoAT1a_od1_0 :
    lm1LoAT1a_odBoxOk 1 ⟨32, 33, 16, 10, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od1_1 :
    lm1LoAT1a_odBoxOk 1 ⟨33, 34, 16, 10, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od1_2 :
    lm1LoAT1a_odBoxOk 1 ⟨34, 35, 16, 10, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od1_3 :
    lm1LoAT1a_odBoxOk 1 ⟨35, 37, 16, 10, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od1_4 :
    lm1LoAT1a_odBoxOk 1 ⟨37, 39, 16, 10, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od1_5 :
    lm1LoAT1a_odBoxOk 1 ⟨39, 41, 16, 10, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od1_6 :
    lm1LoAT1a_odBoxOk 1 ⟨41, 43, 16, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od1_7 :
    lm1LoAT1a_odBoxOk 1 ⟨43, 45, 16, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od1_8 :
    lm1LoAT1a_odBoxOk 1 ⟨45, 47, 16, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od1_9 :
    lm1LoAT1a_odBoxOk 1 ⟨47, 49, 16, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od1_10 :
    lm1LoAT1a_odBoxOk 1 ⟨49, 51, 16, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od1_11 :
    lm1LoAT1a_odBoxOk 1 ⟨51, 53, 16, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od1_12 :
    lm1LoAT1a_odBoxOk 1 ⟨53, 55, 16, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od1_13 :
    lm1LoAT1a_odBoxOk 1 ⟨55, 59, 16, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od1_14 :
    lm1LoAT1a_odBoxOk 1 ⟨59, 63, 16, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od1_15 :
    lm1LoAT1a_odBoxOk 1 ⟨63, 67, 16, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od1_16 :
    lm1LoAT1a_odBoxOk 1 ⟨67, 75, 16, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od1_17 :
    lm1LoAT1a_odBoxOk 1 ⟨75, 83, 16, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od1_18 :
    lm1LoAT1a_odBoxOk 1 ⟨83, 91, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od1_19 :
    lm1LoAT1a_odBoxOk 1 ⟨91, 99, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od1_20 :
    lm1LoAT1a_odBoxOk 1 ⟨99, 115, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od1_21 :
    lm1LoAT1a_odBoxOk 1 ⟨115, 131, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od1_22 :
    lm1LoAT1a_odBoxOk 1 ⟨131, 147, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od1_23 :
    lm1LoAT1a_odBoxOk 1 ⟨147, 179, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od1_24 :
    lm1LoAT1a_odBoxOk 1 ⟨179, 192, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I lm1LoAT1a_pPos lm1LoAT1a_pNeg
      lm1LoAT1a_pPosCol lm1LoAT1a_pNegCol 1006 1012 1250 1325 2000 1
      12 1 2 1 lm1LoAT1a_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od1_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1LoAT1a_od2_0 :
    lm1LoAT1a_odBoxOk 2 ⟨48, 49, 16, 9, 9, 5, true⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od2_1 :
    lm1LoAT1a_odBoxOk 2 ⟨49, 51, 16, 9, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od2_2 :
    lm1LoAT1a_odBoxOk 2 ⟨51, 55, 16, 9, 5, 4, true⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od2_3 :
    lm1LoAT1a_odBoxOk 2 ⟨55, 59, 16, 9, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od2_4 :
    lm1LoAT1a_odBoxOk 2 ⟨59, 63, 16, 9, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od2_5 :
    lm1LoAT1a_odBoxOk 2 ⟨63, 71, 16, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od2_6 :
    lm1LoAT1a_odBoxOk 2 ⟨71, 79, 16, 8, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od2_7 :
    lm1LoAT1a_odBoxOk 2 ⟨79, 87, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od2_8 :
    lm1LoAT1a_odBoxOk 2 ⟨87, 95, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od2_9 :
    lm1LoAT1a_odBoxOk 2 ⟨95, 103, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od2_10 :
    lm1LoAT1a_odBoxOk 2 ⟨103, 119, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od2_11 :
    lm1LoAT1a_odBoxOk 2 ⟨119, 135, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od2_12 :
    lm1LoAT1a_odBoxOk 2 ⟨135, 151, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od2_13 :
    lm1LoAT1a_odBoxOk 2 ⟨151, 167, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od2_14 :
    lm1LoAT1a_odBoxOk 2 ⟨167, 192, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I lm1LoAT1a_pPos lm1LoAT1a_pNeg
      lm1LoAT1a_pPosCol lm1LoAT1a_pNegCol 1006 1012 1250 1325 2000 2
      12 1 3 1 lm1LoAT1a_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od2_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1LoAT1a_od3_0 :
    lm1LoAT1a_odBoxOk 3 ⟨16, 17, 4, 8, 5, 4, true⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od3_1 :
    lm1LoAT1a_odBoxOk 3 ⟨17, 18, 4, 8, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od3_2 :
    lm1LoAT1a_odBoxOk 3 ⟨18, 19, 4, 8, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od3_3 :
    lm1LoAT1a_odBoxOk 3 ⟨19, 20, 4, 8, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od3_4 :
    lm1LoAT1a_odBoxOk 3 ⟨10, 11, 2, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od3_5 :
    lm1LoAT1a_odBoxOk 3 ⟨11, 12, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od3_6 :
    lm1LoAT1a_odBoxOk 3 ⟨12, 13, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od3_7 :
    lm1LoAT1a_odBoxOk 3 ⟨13, 15, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od3_8 :
    lm1LoAT1a_odBoxOk 3 ⟨15, 17, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od3_9 :
    lm1LoAT1a_odBoxOk 3 ⟨17, 19, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od3_10 :
    lm1LoAT1a_odBoxOk 3 ⟨19, 23, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od3_11 :
    lm1LoAT1a_odBoxOk 3 ⟨23, 24, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I lm1LoAT1a_pPos lm1LoAT1a_pNeg
      lm1LoAT1a_pPosCol lm1LoAT1a_pNegCol 1006 1012 1250 1325 2000 3
      12 1 4 1 lm1LoAT1a_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od3_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1LoAT1a_od4_0 :
    lm1LoAT1a_odBoxOk 4 ⟨10, 11, 2, 7, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od4_1 :
    lm1LoAT1a_odBoxOk 4 ⟨11, 12, 2, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od4_2 :
    lm1LoAT1a_odBoxOk 4 ⟨12, 13, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od4_3 :
    lm1LoAT1a_odBoxOk 4 ⟨13, 14, 2, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od4_4 :
    lm1LoAT1a_odBoxOk 4 ⟨7, 8, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od4_5 :
    lm1LoAT1a_odBoxOk 4 ⟨8, 9, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od4_6 :
    lm1LoAT1a_odBoxOk 4 ⟨9, 10, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od4_7 :
    lm1LoAT1a_odBoxOk 4 ⟨10, 12, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I lm1LoAT1a_pPos lm1LoAT1a_pNeg
      lm1LoAT1a_pPosCol lm1LoAT1a_pNegCol 1006 1012 1250 1325 2000 4
      12 1 5 1 lm1LoAT1a_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od4_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1LoAT1a_od5_0 :
    lm1LoAT1a_odBoxOk 5 ⟨12, 13, 2, 6, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od5_1 :
    lm1LoAT1a_odBoxOk 5 ⟨13, 14, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od5_2 :
    lm1LoAT1a_odBoxOk 5 ⟨14, 15, 2, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od5_3 :
    lm1LoAT1a_odBoxOk 5 ⟨15, 17, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od5_4 :
    lm1LoAT1a_odBoxOk 5 ⟨17, 19, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od5_5 :
    lm1LoAT1a_odBoxOk 5 ⟨19, 21, 2, 3, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od5_6 :
    lm1LoAT1a_odBoxOk 5 ⟨21, 24, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I lm1LoAT1a_pPos lm1LoAT1a_pNeg
      lm1LoAT1a_pPosCol lm1LoAT1a_pNegCol 1006 1012 1250 1325 2000 5
      12 1 6 1 lm1LoAT1a_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od5_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1LoAT1a_od6_0 :
    lm1LoAT1a_odBoxOk 6 ⟨14, 15, 2, 5, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od6_1 :
    lm1LoAT1a_odBoxOk 6 ⟨15, 16, 2, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od6_2 :
    lm1LoAT1a_odBoxOk 6 ⟨8, 9, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od6_3 :
    lm1LoAT1a_odBoxOk 6 ⟨9, 10, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od6_4 :
    lm1LoAT1a_odBoxOk 6 ⟨10, 11, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od6_5 :
    lm1LoAT1a_odBoxOk 6 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I lm1LoAT1a_pPos lm1LoAT1a_pNeg
      lm1LoAT1a_pPosCol lm1LoAT1a_pNegCol 1006 1012 1250 1325 2000 6
      12 1 7 1 lm1LoAT1a_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od6_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1LoAT1a_od7_0 :
    lm1LoAT1a_odBoxOk 7 ⟨16, 17, 2, 4, 3, 3, true⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od7_1 :
    lm1LoAT1a_odBoxOk 7 ⟨17, 18, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od7_2 :
    lm1LoAT1a_odBoxOk 7 ⟨9, 10, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od7_3 :
    lm1LoAT1a_odBoxOk 7 ⟨10, 11, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od7_4 :
    lm1LoAT1a_odBoxOk 7 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I lm1LoAT1a_pPos lm1LoAT1a_pNeg
      lm1LoAT1a_pPosCol lm1LoAT1a_pNegCol 1006 1012 1250 1325 2000 7
      12 1 8 1 lm1LoAT1a_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od7_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1LoAT1a_od8_0 :
    lm1LoAT1a_odBoxOk 8 ⟨18, 19, 2, 3, 3, 3, true⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od8_1 :
    lm1LoAT1a_odBoxOk 8 ⟨19, 20, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od8_2 :
    lm1LoAT1a_odBoxOk 8 ⟨10, 11, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od8_3 :
    lm1LoAT1a_odBoxOk 8 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I lm1LoAT1a_pPos lm1LoAT1a_pNeg
      lm1LoAT1a_pPosCol lm1LoAT1a_pNegCol 1006 1012 1250 1325 2000 8
      12 1 9 1 lm1LoAT1a_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od8_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1LoAT1a_od9_0 :
    lm1LoAT1a_odBoxOk 9 ⟨20, 21, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od9_1 :
    lm1LoAT1a_odBoxOk 9 ⟨21, 22, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od9_2 :
    lm1LoAT1a_odBoxOk 9 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I lm1LoAT1a_pPos lm1LoAT1a_pNeg
      lm1LoAT1a_pPosCol lm1LoAT1a_pNegCol 1006 1012 1250 1325 2000 9
      12 1 10 1 lm1LoAT1a_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od9_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1LoAT1a_od10_0 :
    lm1LoAT1a_odBoxOk 10 ⟨22, 23, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od10_1 :
    lm1LoAT1a_odBoxOk 10 ⟨23, 24, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm1LoAT1a_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I lm1LoAT1a_pPos lm1LoAT1a_pNeg
      lm1LoAT1a_pPosCol lm1LoAT1a_pNegCol 1006 1012 1250 1325 2000 10
      12 1 11 1 lm1LoAT1a_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1LoAT1a_od10_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1LoAT1a_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I lm1LoAT1a_pPos lm1LoAT1a_pNeg
      lm1LoAT1a_pPosCol lm1LoAT1a_pNegCol 1006 1012 1250 1325 2000
      12 1 lm1LoAT1a_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm1LoAT1a_od0_ok
  | 1 => exact lm1LoAT1a_od1_ok
  | 2 => exact lm1LoAT1a_od2_ok
  | 3 => exact lm1LoAT1a_od3_ok
  | 4 => exact lm1LoAT1a_od4_ok
  | 5 => exact lm1LoAT1a_od5_ok
  | 6 => exact lm1LoAT1a_od6_ok
  | 7 => exact lm1LoAT1a_od7_ok
  | 8 => exact lm1LoAT1a_od8_ok
  | 9 => exact lm1LoAT1a_od9_ok
  | 10 => exact lm1LoAT1a_od10_ok
  | _ + 11 => simp [lm1LoAT1a_oddSpins] at hℓ

theorem lm1LoAT1a_excluded.{u, v} {ds de : ℝ}
    (hs0 : (1006 : ℝ) / 2000 ≤ ds) (hs1 : ds ≤ (1012 : ℝ) / 2000)
    (he0 : (1250 : ℝ) / 2000 ≤ de) (he1 : de ≤ (1325 : ℝ) / 2000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  lm1LoAT1a_excluded_of_odd lm1LoAT1a_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
