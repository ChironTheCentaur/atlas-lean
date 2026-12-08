/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13abCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5030, 0.5045] x [1.05625, 1.0900]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..5]` for `lm1Hi13ab` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi13ab_od0_0 :
    lm1Hi13ab_odBoxOk 0 ⟨24, 25, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od0_1 :
    lm1Hi13ab_odBoxOk 0 ⟨25, 27, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od0_2 :
    lm1Hi13ab_odBoxOk 0 ⟨27, 29, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od0_3 :
    lm1Hi13ab_odBoxOk 0 ⟨29, 31, 8, 33, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od0_4 :
    lm1Hi13ab_odBoxOk 0 ⟨31, 35, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od0_5 :
    lm1Hi13ab_odBoxOk 0 ⟨35, 39, 8, 32, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od0_6 :
    lm1Hi13ab_odBoxOk 0 ⟨39, 43, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od0_7 :
    lm1Hi13ab_odBoxOk 0 ⟨43, 47, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od0_8 :
    lm1Hi13ab_odBoxOk 0 ⟨47, 55, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od0_9 :
    lm1Hi13ab_odBoxOk 0 ⟨55, 63, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od0_10 :
    lm1Hi13ab_odBoxOk 0 ⟨63, 71, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od0_11 :
    lm1Hi13ab_odBoxOk 0 ⟨71, 79, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od0_12 :
    lm1Hi13ab_odBoxOk 0 ⟨79, 87, 8, 27, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od0_13 :
    lm1Hi13ab_odBoxOk 0 ⟨87, 103, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od0_14 :
    lm1Hi13ab_odBoxOk 0 ⟨103, 119, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od0_15 :
    lm1Hi13ab_odBoxOk 0 ⟨119, 135, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od0_16 :
    lm1Hi13ab_odBoxOk 0 ⟨135, 151, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od0_17 :
    lm1Hi13ab_odBoxOk 0 ⟨151, 167, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od0_18 :
    lm1Hi13ab_odBoxOk 0 ⟨167, 183, 8, 16, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od0_19 :
    lm1Hi13ab_odBoxOk 0 ⟨183, 215, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od0_20 :
    lm1Hi13ab_odBoxOk 0 ⟨215, 247, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od0_21 :
    lm1Hi13ab_odBoxOk 0 ⟨247, 279, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od0_22 :
    lm1Hi13ab_odBoxOk 0 ⟨279, 288, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 0
      36 1 3 1 lm1Hi13ab_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od0_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od1_0 :
    lm1Hi13ab_odBoxOk 1 ⟨16, 17, 8, 34, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_1 :
    lm1Hi13ab_odBoxOk 1 ⟨17, 18, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_2 :
    lm1Hi13ab_odBoxOk 1 ⟨18, 19, 8, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_3 :
    lm1Hi13ab_odBoxOk 1 ⟨19, 21, 8, 34, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_4 :
    lm1Hi13ab_odBoxOk 1 ⟨21, 22, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_5 :
    lm1Hi13ab_odBoxOk 1 ⟨22, 23, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_6 :
    lm1Hi13ab_odBoxOk 1 ⟨23, 25, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_7 :
    lm1Hi13ab_odBoxOk 1 ⟨25, 27, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_8 :
    lm1Hi13ab_odBoxOk 1 ⟨27, 29, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_9 :
    lm1Hi13ab_odBoxOk 1 ⟨29, 31, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_10 :
    lm1Hi13ab_odBoxOk 1 ⟨31, 33, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_11 :
    lm1Hi13ab_odBoxOk 1 ⟨33, 35, 8, 32, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_12 :
    lm1Hi13ab_odBoxOk 1 ⟨35, 39, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_13 :
    lm1Hi13ab_odBoxOk 1 ⟨39, 43, 8, 32, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_14 :
    lm1Hi13ab_odBoxOk 1 ⟨43, 47, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_15 :
    lm1Hi13ab_odBoxOk 1 ⟨47, 51, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_16 :
    lm1Hi13ab_odBoxOk 1 ⟨51, 59, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_17 :
    lm1Hi13ab_odBoxOk 1 ⟨59, 67, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_18 :
    lm1Hi13ab_odBoxOk 1 ⟨67, 75, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_19 :
    lm1Hi13ab_odBoxOk 1 ⟨75, 83, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_20 :
    lm1Hi13ab_odBoxOk 1 ⟨83, 91, 8, 26, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_21 :
    lm1Hi13ab_odBoxOk 1 ⟨91, 107, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_22 :
    lm1Hi13ab_odBoxOk 1 ⟨107, 123, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_23 :
    lm1Hi13ab_odBoxOk 1 ⟨123, 139, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_24 :
    lm1Hi13ab_odBoxOk 1 ⟨139, 155, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_25 :
    lm1Hi13ab_odBoxOk 1 ⟨155, 171, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_26 :
    lm1Hi13ab_odBoxOk 1 ⟨171, 203, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_27 :
    lm1Hi13ab_odBoxOk 1 ⟨203, 235, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_28 :
    lm1Hi13ab_odBoxOk 1 ⟨235, 267, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od1_29 :
    lm1Hi13ab_odBoxOk 1 ⟨267, 288, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 1
      36 1 2 1 lm1Hi13ab_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od1_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od2_0 :
    lm1Hi13ab_odBoxOk 2 ⟨24, 25, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_1 :
    lm1Hi13ab_odBoxOk 2 ⟨25, 26, 8, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_2 :
    lm1Hi13ab_odBoxOk 2 ⟨26, 27, 8, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_3 :
    lm1Hi13ab_odBoxOk 2 ⟨27, 28, 8, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_4 :
    lm1Hi13ab_odBoxOk 2 ⟨28, 29, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_5 :
    lm1Hi13ab_odBoxOk 2 ⟨29, 30, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_6 :
    lm1Hi13ab_odBoxOk 2 ⟨15, 16, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_7 :
    lm1Hi13ab_odBoxOk 2 ⟨16, 17, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_8 :
    lm1Hi13ab_odBoxOk 2 ⟨17, 18, 4, 32, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_9 :
    lm1Hi13ab_odBoxOk 2 ⟨9, 10, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_10 :
    lm1Hi13ab_odBoxOk 2 ⟨10, 11, 2, 31, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_11 :
    lm1Hi13ab_odBoxOk 2 ⟨11, 12, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_12 :
    lm1Hi13ab_odBoxOk 2 ⟨12, 13, 2, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_13 :
    lm1Hi13ab_odBoxOk 2 ⟨13, 15, 2, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_14 :
    lm1Hi13ab_odBoxOk 2 ⟨15, 17, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_15 :
    lm1Hi13ab_odBoxOk 2 ⟨17, 19, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_16 :
    lm1Hi13ab_odBoxOk 2 ⟨19, 21, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_17 :
    lm1Hi13ab_odBoxOk 2 ⟨21, 23, 2, 26, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_18 :
    lm1Hi13ab_odBoxOk 2 ⟨23, 27, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_19 :
    lm1Hi13ab_odBoxOk 2 ⟨27, 31, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_20 :
    lm1Hi13ab_odBoxOk 2 ⟨31, 35, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_21 :
    lm1Hi13ab_odBoxOk 2 ⟨35, 39, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_22 :
    lm1Hi13ab_odBoxOk 2 ⟨39, 43, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_23 :
    lm1Hi13ab_odBoxOk 2 ⟨43, 47, 2, 15, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_24 :
    lm1Hi13ab_odBoxOk 2 ⟨47, 55, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_25 :
    lm1Hi13ab_odBoxOk 2 ⟨55, 63, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_26 :
    lm1Hi13ab_odBoxOk 2 ⟨63, 71, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od2_27 :
    lm1Hi13ab_odBoxOk 2 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 2
      36 1 3 1 lm1Hi13ab_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od2_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od3_0 :
    lm1Hi13ab_odBoxOk 3 ⟨16, 17, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_1 :
    lm1Hi13ab_odBoxOk 3 ⟨17, 18, 4, 32, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_2 :
    lm1Hi13ab_odBoxOk 3 ⟨36, 37, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_3 :
    lm1Hi13ab_odBoxOk 3 ⟨37, 38, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_4 :
    lm1Hi13ab_odBoxOk 3 ⟨38, 39, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_5 :
    lm1Hi13ab_odBoxOk 3 ⟨39, 40, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_6 :
    lm1Hi13ab_odBoxOk 3 ⟨40, 41, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_7 :
    lm1Hi13ab_odBoxOk 3 ⟨41, 43, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_8 :
    lm1Hi13ab_odBoxOk 3 ⟨43, 45, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_9 :
    lm1Hi13ab_odBoxOk 3 ⟨45, 47, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_10 :
    lm1Hi13ab_odBoxOk 3 ⟨47, 51, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_11 :
    lm1Hi13ab_odBoxOk 3 ⟨51, 55, 8, 30, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_12 :
    lm1Hi13ab_odBoxOk 3 ⟨55, 59, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_13 :
    lm1Hi13ab_odBoxOk 3 ⟨59, 67, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_14 :
    lm1Hi13ab_odBoxOk 3 ⟨67, 75, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_15 :
    lm1Hi13ab_odBoxOk 3 ⟨75, 83, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_16 :
    lm1Hi13ab_odBoxOk 3 ⟨83, 91, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_17 :
    lm1Hi13ab_odBoxOk 3 ⟨91, 99, 8, 25, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_18 :
    lm1Hi13ab_odBoxOk 3 ⟨99, 115, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_19 :
    lm1Hi13ab_odBoxOk 3 ⟨115, 131, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_20 :
    lm1Hi13ab_odBoxOk 3 ⟨131, 147, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_21 :
    lm1Hi13ab_odBoxOk 3 ⟨147, 163, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_22 :
    lm1Hi13ab_odBoxOk 3 ⟨163, 179, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_23 :
    lm1Hi13ab_odBoxOk 3 ⟨179, 211, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_24 :
    lm1Hi13ab_odBoxOk 3 ⟨211, 243, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_25 :
    lm1Hi13ab_odBoxOk 3 ⟨243, 275, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od3_26 :
    lm1Hi13ab_odBoxOk 3 ⟨275, 288, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 3
      36 1 4 1 lm1Hi13ab_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od3_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od4_0 :
    lm1Hi13ab_odBoxOk 4 ⟨20, 21, 4, 31, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od4_1 :
    lm1Hi13ab_odBoxOk 4 ⟨21, 22, 4, 31, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od4_2 :
    lm1Hi13ab_odBoxOk 4 ⟨22, 23, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od4_3 :
    lm1Hi13ab_odBoxOk 4 ⟨23, 24, 4, 31, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od4_4 :
    lm1Hi13ab_odBoxOk 4 ⟨12, 13, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od4_5 :
    lm1Hi13ab_odBoxOk 4 ⟨13, 14, 2, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od4_6 :
    lm1Hi13ab_odBoxOk 4 ⟨14, 15, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od4_7 :
    lm1Hi13ab_odBoxOk 4 ⟨15, 16, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od4_8 :
    lm1Hi13ab_odBoxOk 4 ⟨8, 9, 1, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od4_9 :
    lm1Hi13ab_odBoxOk 4 ⟨9, 10, 1, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od4_10 :
    lm1Hi13ab_odBoxOk 4 ⟨10, 11, 1, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od4_11 :
    lm1Hi13ab_odBoxOk 4 ⟨11, 12, 1, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od4_12 :
    lm1Hi13ab_odBoxOk 4 ⟨12, 14, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od4_13 :
    lm1Hi13ab_odBoxOk 4 ⟨14, 16, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od4_14 :
    lm1Hi13ab_odBoxOk 4 ⟨16, 18, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od4_15 :
    lm1Hi13ab_odBoxOk 4 ⟨18, 20, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od4_16 :
    lm1Hi13ab_odBoxOk 4 ⟨20, 22, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od4_17 :
    lm1Hi13ab_odBoxOk 4 ⟨22, 24, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od4_18 :
    lm1Hi13ab_odBoxOk 4 ⟨24, 28, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od4_19 :
    lm1Hi13ab_odBoxOk 4 ⟨28, 32, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od4_20 :
    lm1Hi13ab_odBoxOk 4 ⟨32, 36, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 4
      36 1 5 1 lm1Hi13ab_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od4_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od5_0 :
    lm1Hi13ab_odBoxOk 5 ⟨24, 25, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od5_1 :
    lm1Hi13ab_odBoxOk 5 ⟨25, 26, 4, 30, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od5_2 :
    lm1Hi13ab_odBoxOk 5 ⟨52, 53, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od5_3 :
    lm1Hi13ab_odBoxOk 5 ⟨53, 54, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od5_4 :
    lm1Hi13ab_odBoxOk 5 ⟨54, 55, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od5_5 :
    lm1Hi13ab_odBoxOk 5 ⟨55, 56, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od5_6 :
    lm1Hi13ab_odBoxOk 5 ⟨28, 29, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od5_7 :
    lm1Hi13ab_odBoxOk 5 ⟨29, 30, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od5_8 :
    lm1Hi13ab_odBoxOk 5 ⟨30, 31, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od5_9 :
    lm1Hi13ab_odBoxOk 5 ⟨31, 33, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od5_10 :
    lm1Hi13ab_odBoxOk 5 ⟨33, 35, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od5_11 :
    lm1Hi13ab_odBoxOk 5 ⟨35, 37, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od5_12 :
    lm1Hi13ab_odBoxOk 5 ⟨37, 41, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od5_13 :
    lm1Hi13ab_odBoxOk 5 ⟨41, 45, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od5_14 :
    lm1Hi13ab_odBoxOk 5 ⟨45, 49, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od5_15 :
    lm1Hi13ab_odBoxOk 5 ⟨49, 53, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od5_16 :
    lm1Hi13ab_odBoxOk 5 ⟨53, 61, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od5_17 :
    lm1Hi13ab_odBoxOk 5 ⟨61, 69, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od5_18 :
    lm1Hi13ab_odBoxOk 5 ⟨69, 77, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od5_19 :
    lm1Hi13ab_odBoxOk 5 ⟨77, 85, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od5_20 :
    lm1Hi13ab_odBoxOk 5 ⟨85, 93, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od5_21 :
    lm1Hi13ab_odBoxOk 5 ⟨93, 109, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od5_22 :
    lm1Hi13ab_odBoxOk 5 ⟨109, 125, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od5_23 :
    lm1Hi13ab_odBoxOk 5 ⟨125, 141, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od5_24 :
    lm1Hi13ab_odBoxOk 5 ⟨141, 144, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13ab_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 5
      36 1 6 1 lm1Hi13ab_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od5_24 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
