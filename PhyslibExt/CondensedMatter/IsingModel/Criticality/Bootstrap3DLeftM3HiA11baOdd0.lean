/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA11baCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5090, 0.5120] x [0.9938, 1.0094]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..10]` for `lm3HiA11ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiA11ba_od0_0 :
    lm3HiA11ba_odBoxOk 0 ⟨24, 25, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od0_1 :
    lm3HiA11ba_odBoxOk 0 ⟨25, 27, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od0_2 :
    lm3HiA11ba_odBoxOk 0 ⟨27, 29, 8, 33, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od0_3 :
    lm3HiA11ba_odBoxOk 0 ⟨29, 33, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od0_4 :
    lm3HiA11ba_odBoxOk 0 ⟨33, 37, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od0_5 :
    lm3HiA11ba_odBoxOk 0 ⟨37, 41, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od0_6 :
    lm3HiA11ba_odBoxOk 0 ⟨41, 45, 8, 31, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od0_7 :
    lm3HiA11ba_odBoxOk 0 ⟨45, 49, 8, 31, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od0_8 :
    lm3HiA11ba_odBoxOk 0 ⟨49, 57, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od0_9 :
    lm3HiA11ba_odBoxOk 0 ⟨57, 65, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od0_10 :
    lm3HiA11ba_odBoxOk 0 ⟨65, 73, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od0_11 :
    lm3HiA11ba_odBoxOk 0 ⟨73, 81, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od0_12 :
    lm3HiA11ba_odBoxOk 0 ⟨81, 89, 8, 26, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od0_13 :
    lm3HiA11ba_odBoxOk 0 ⟨89, 105, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od0_14 :
    lm3HiA11ba_odBoxOk 0 ⟨105, 121, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od0_15 :
    lm3HiA11ba_odBoxOk 0 ⟨121, 137, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od0_16 :
    lm3HiA11ba_odBoxOk 0 ⟨137, 153, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od0_17 :
    lm3HiA11ba_odBoxOk 0 ⟨153, 169, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od0_18 :
    lm3HiA11ba_odBoxOk 0 ⟨169, 185, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od0_19 :
    lm3HiA11ba_odBoxOk 0 ⟨185, 217, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od0_20 :
    lm3HiA11ba_odBoxOk 0 ⟨217, 249, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od0_21 :
    lm3HiA11ba_odBoxOk 0 ⟨249, 281, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od0_22 :
    lm3HiA11ba_odBoxOk 0 ⟨281, 288, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiA11ba_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA11ba_pPos lm3HiA11ba_pNeg
      lm3HiA11ba_pPosCol lm3HiA11ba_pNegCol 4072 4096 7950 8075 8000 0
      36 1 3 1 lm3HiA11ba_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od0_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA11ba_od1_0 :
    lm3HiA11ba_odBoxOk 1 ⟨32, 33, 16, 34, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_1 :
    lm3HiA11ba_odBoxOk 1 ⟨33, 35, 16, 34, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_2 :
    lm3HiA11ba_odBoxOk 1 ⟨35, 37, 16, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_3 :
    lm3HiA11ba_odBoxOk 1 ⟨37, 39, 16, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_4 :
    lm3HiA11ba_odBoxOk 1 ⟨39, 41, 16, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_5 :
    lm3HiA11ba_odBoxOk 1 ⟨41, 43, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_6 :
    lm3HiA11ba_odBoxOk 1 ⟨43, 45, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_7 :
    lm3HiA11ba_odBoxOk 1 ⟨45, 47, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_8 :
    lm3HiA11ba_odBoxOk 1 ⟨47, 49, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_9 :
    lm3HiA11ba_odBoxOk 1 ⟨49, 51, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_10 :
    lm3HiA11ba_odBoxOk 1 ⟨51, 55, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_11 :
    lm3HiA11ba_odBoxOk 1 ⟨55, 59, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_12 :
    lm3HiA11ba_odBoxOk 1 ⟨59, 63, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_13 :
    lm3HiA11ba_odBoxOk 1 ⟨63, 67, 16, 33, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_14 :
    lm3HiA11ba_odBoxOk 1 ⟨67, 75, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_15 :
    lm3HiA11ba_odBoxOk 1 ⟨75, 83, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_16 :
    lm3HiA11ba_odBoxOk 1 ⟨83, 91, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_17 :
    lm3HiA11ba_odBoxOk 1 ⟨91, 99, 16, 31, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_18 :
    lm3HiA11ba_odBoxOk 1 ⟨99, 115, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_19 :
    lm3HiA11ba_odBoxOk 1 ⟨115, 131, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_20 :
    lm3HiA11ba_odBoxOk 1 ⟨131, 147, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_21 :
    lm3HiA11ba_odBoxOk 1 ⟨147, 163, 16, 27, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_22 :
    lm3HiA11ba_odBoxOk 1 ⟨163, 179, 16, 26, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_23 :
    lm3HiA11ba_odBoxOk 1 ⟨179, 211, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_24 :
    lm3HiA11ba_odBoxOk 1 ⟨211, 243, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_25 :
    lm3HiA11ba_odBoxOk 1 ⟨243, 275, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_26 :
    lm3HiA11ba_odBoxOk 1 ⟨275, 307, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_27 :
    lm3HiA11ba_odBoxOk 1 ⟨307, 339, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_28 :
    lm3HiA11ba_odBoxOk 1 ⟨339, 403, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_29 :
    lm3HiA11ba_odBoxOk 1 ⟨403, 467, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_30 :
    lm3HiA11ba_odBoxOk 1 ⟨467, 531, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od1_31 :
    lm3HiA11ba_odBoxOk 1 ⟨531, 576, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiA11ba_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA11ba_pPos lm3HiA11ba_pNeg
      lm3HiA11ba_pPosCol lm3HiA11ba_pNegCol 4072 4096 7950 8075 8000 1
      36 1 2 1 lm3HiA11ba_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od1_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA11ba_od2_0 :
    lm3HiA11ba_odBoxOk 2 ⟨24, 25, 8, 33, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_1 :
    lm3HiA11ba_odBoxOk 2 ⟨50, 51, 16, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_2 :
    lm3HiA11ba_odBoxOk 2 ⟨51, 52, 16, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_3 :
    lm3HiA11ba_odBoxOk 2 ⟨26, 27, 8, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_4 :
    lm3HiA11ba_odBoxOk 2 ⟨27, 28, 8, 33, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_5 :
    lm3HiA11ba_odBoxOk 2 ⟨28, 29, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_6 :
    lm3HiA11ba_odBoxOk 2 ⟨29, 31, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_7 :
    lm3HiA11ba_odBoxOk 2 ⟨31, 33, 8, 33, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_8 :
    lm3HiA11ba_odBoxOk 2 ⟨33, 35, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_9 :
    lm3HiA11ba_odBoxOk 2 ⟨35, 39, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_10 :
    lm3HiA11ba_odBoxOk 2 ⟨39, 43, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_11 :
    lm3HiA11ba_odBoxOk 2 ⟨43, 47, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_12 :
    lm3HiA11ba_odBoxOk 2 ⟨47, 51, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_13 :
    lm3HiA11ba_odBoxOk 2 ⟨51, 59, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_14 :
    lm3HiA11ba_odBoxOk 2 ⟨59, 67, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_15 :
    lm3HiA11ba_odBoxOk 2 ⟨67, 75, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_16 :
    lm3HiA11ba_odBoxOk 2 ⟨75, 83, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_17 :
    lm3HiA11ba_odBoxOk 2 ⟨83, 91, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_18 :
    lm3HiA11ba_odBoxOk 2 ⟨91, 99, 8, 25, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_19 :
    lm3HiA11ba_odBoxOk 2 ⟨99, 115, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_20 :
    lm3HiA11ba_odBoxOk 2 ⟨115, 131, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_21 :
    lm3HiA11ba_odBoxOk 2 ⟨131, 147, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_22 :
    lm3HiA11ba_odBoxOk 2 ⟨147, 163, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_23 :
    lm3HiA11ba_odBoxOk 2 ⟨163, 179, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_24 :
    lm3HiA11ba_odBoxOk 2 ⟨179, 195, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_25 :
    lm3HiA11ba_odBoxOk 2 ⟨195, 227, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_26 :
    lm3HiA11ba_odBoxOk 2 ⟨227, 259, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od2_27 :
    lm3HiA11ba_odBoxOk 2 ⟨259, 288, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiA11ba_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA11ba_pPos lm3HiA11ba_pNeg
      lm3HiA11ba_pPosCol lm3HiA11ba_pNegCol 4072 4096 7950 8075 8000 2
      36 1 3 1 lm3HiA11ba_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od2_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA11ba_od3_0 :
    lm3HiA11ba_odBoxOk 3 ⟨16, 17, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od3_1 :
    lm3HiA11ba_odBoxOk 3 ⟨17, 18, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od3_2 :
    lm3HiA11ba_odBoxOk 3 ⟨36, 37, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od3_3 :
    lm3HiA11ba_odBoxOk 3 ⟨37, 38, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od3_4 :
    lm3HiA11ba_odBoxOk 3 ⟨19, 20, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od3_5 :
    lm3HiA11ba_odBoxOk 3 ⟨20, 21, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od3_6 :
    lm3HiA11ba_odBoxOk 3 ⟨21, 22, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od3_7 :
    lm3HiA11ba_odBoxOk 3 ⟨11, 12, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od3_8 :
    lm3HiA11ba_odBoxOk 3 ⟨12, 13, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od3_9 :
    lm3HiA11ba_odBoxOk 3 ⟨13, 14, 2, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od3_10 :
    lm3HiA11ba_odBoxOk 3 ⟨14, 15, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od3_11 :
    lm3HiA11ba_odBoxOk 3 ⟨15, 17, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od3_12 :
    lm3HiA11ba_odBoxOk 3 ⟨17, 19, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od3_13 :
    lm3HiA11ba_odBoxOk 3 ⟨19, 21, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od3_14 :
    lm3HiA11ba_odBoxOk 3 ⟨21, 23, 2, 26, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od3_15 :
    lm3HiA11ba_odBoxOk 3 ⟨23, 27, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od3_16 :
    lm3HiA11ba_odBoxOk 3 ⟨27, 31, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od3_17 :
    lm3HiA11ba_odBoxOk 3 ⟨31, 35, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od3_18 :
    lm3HiA11ba_odBoxOk 3 ⟨35, 39, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od3_19 :
    lm3HiA11ba_odBoxOk 3 ⟨39, 43, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od3_20 :
    lm3HiA11ba_odBoxOk 3 ⟨43, 51, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od3_21 :
    lm3HiA11ba_odBoxOk 3 ⟨51, 59, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od3_22 :
    lm3HiA11ba_odBoxOk 3 ⟨59, 67, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od3_23 :
    lm3HiA11ba_odBoxOk 3 ⟨67, 72, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiA11ba_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA11ba_pPos lm3HiA11ba_pNeg
      lm3HiA11ba_pPosCol lm3HiA11ba_pNegCol 4072 4096 7950 8075 8000 3
      36 1 4 1 lm3HiA11ba_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od3_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA11ba_od4_0 :
    lm3HiA11ba_odBoxOk 4 ⟨20, 21, 4, 31, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od4_1 :
    lm3HiA11ba_odBoxOk 4 ⟨21, 23, 4, 31, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od4_2 :
    lm3HiA11ba_odBoxOk 4 ⟨23, 25, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od4_3 :
    lm3HiA11ba_odBoxOk 4 ⟨25, 27, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od4_4 :
    lm3HiA11ba_odBoxOk 4 ⟨27, 29, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od4_5 :
    lm3HiA11ba_odBoxOk 4 ⟨29, 31, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od4_6 :
    lm3HiA11ba_odBoxOk 4 ⟨31, 35, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od4_7 :
    lm3HiA11ba_odBoxOk 4 ⟨35, 39, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od4_8 :
    lm3HiA11ba_odBoxOk 4 ⟨39, 43, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od4_9 :
    lm3HiA11ba_odBoxOk 4 ⟨43, 47, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od4_10 :
    lm3HiA11ba_odBoxOk 4 ⟨47, 51, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od4_11 :
    lm3HiA11ba_odBoxOk 4 ⟨51, 59, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od4_12 :
    lm3HiA11ba_odBoxOk 4 ⟨59, 67, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od4_13 :
    lm3HiA11ba_odBoxOk 4 ⟨67, 75, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od4_14 :
    lm3HiA11ba_odBoxOk 4 ⟨75, 83, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od4_15 :
    lm3HiA11ba_odBoxOk 4 ⟨83, 91, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od4_16 :
    lm3HiA11ba_odBoxOk 4 ⟨91, 99, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od4_17 :
    lm3HiA11ba_odBoxOk 4 ⟨99, 115, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od4_18 :
    lm3HiA11ba_odBoxOk 4 ⟨115, 131, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od4_19 :
    lm3HiA11ba_odBoxOk 4 ⟨131, 144, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiA11ba_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA11ba_pPos lm3HiA11ba_pNeg
      lm3HiA11ba_pPosCol lm3HiA11ba_pNegCol 4072 4096 7950 8075 8000 4
      36 1 5 1 lm3HiA11ba_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od4_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA11ba_od5_0 :
    lm3HiA11ba_odBoxOk 5 ⟨24, 25, 4, 30, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od5_1 :
    lm3HiA11ba_odBoxOk 5 ⟨25, 26, 4, 30, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od5_2 :
    lm3HiA11ba_odBoxOk 5 ⟨26, 27, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od5_3 :
    lm3HiA11ba_odBoxOk 5 ⟨27, 28, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od5_4 :
    lm3HiA11ba_odBoxOk 5 ⟨14, 15, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od5_5 :
    lm3HiA11ba_odBoxOk 5 ⟨15, 16, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od5_6 :
    lm3HiA11ba_odBoxOk 5 ⟨16, 17, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od5_7 :
    lm3HiA11ba_odBoxOk 5 ⟨17, 19, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od5_8 :
    lm3HiA11ba_odBoxOk 5 ⟨19, 21, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od5_9 :
    lm3HiA11ba_odBoxOk 5 ⟨21, 23, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od5_10 :
    lm3HiA11ba_odBoxOk 5 ⟨23, 25, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od5_11 :
    lm3HiA11ba_odBoxOk 5 ⟨25, 29, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od5_12 :
    lm3HiA11ba_odBoxOk 5 ⟨29, 33, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od5_13 :
    lm3HiA11ba_odBoxOk 5 ⟨33, 37, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od5_14 :
    lm3HiA11ba_odBoxOk 5 ⟨37, 41, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od5_15 :
    lm3HiA11ba_odBoxOk 5 ⟨41, 45, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od5_16 :
    lm3HiA11ba_odBoxOk 5 ⟨45, 53, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od5_17 :
    lm3HiA11ba_odBoxOk 5 ⟨53, 61, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od5_18 :
    lm3HiA11ba_odBoxOk 5 ⟨61, 69, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od5_19 :
    lm3HiA11ba_odBoxOk 5 ⟨69, 72, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiA11ba_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA11ba_pPos lm3HiA11ba_pNeg
      lm3HiA11ba_pPosCol lm3HiA11ba_pNegCol 4072 4096 7950 8075 8000 5
      36 1 6 1 lm3HiA11ba_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od5_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA11ba_od6_0 :
    lm3HiA11ba_odBoxOk 6 ⟨14, 15, 2, 29, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od6_1 :
    lm3HiA11ba_odBoxOk 6 ⟨30, 31, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od6_2 :
    lm3HiA11ba_odBoxOk 6 ⟨31, 33, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od6_3 :
    lm3HiA11ba_odBoxOk 6 ⟨33, 35, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od6_4 :
    lm3HiA11ba_odBoxOk 6 ⟨35, 39, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od6_5 :
    lm3HiA11ba_odBoxOk 6 ⟨39, 43, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od6_6 :
    lm3HiA11ba_odBoxOk 6 ⟨43, 47, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od6_7 :
    lm3HiA11ba_odBoxOk 6 ⟨47, 51, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od6_8 :
    lm3HiA11ba_odBoxOk 6 ⟨51, 55, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od6_9 :
    lm3HiA11ba_odBoxOk 6 ⟨55, 63, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od6_10 :
    lm3HiA11ba_odBoxOk 6 ⟨63, 71, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od6_11 :
    lm3HiA11ba_odBoxOk 6 ⟨71, 79, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od6_12 :
    lm3HiA11ba_odBoxOk 6 ⟨79, 87, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od6_13 :
    lm3HiA11ba_odBoxOk 6 ⟨87, 95, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od6_14 :
    lm3HiA11ba_odBoxOk 6 ⟨95, 111, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od6_15 :
    lm3HiA11ba_odBoxOk 6 ⟨111, 127, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od6_16 :
    lm3HiA11ba_odBoxOk 6 ⟨127, 143, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od6_17 :
    lm3HiA11ba_odBoxOk 6 ⟨143, 144, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiA11ba_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA11ba_pPos lm3HiA11ba_pNeg
      lm3HiA11ba_pPosCol lm3HiA11ba_pNegCol 4072 4096 7950 8075 8000 6
      36 1 7 1 lm3HiA11ba_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od6_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA11ba_od7_0 :
    lm3HiA11ba_odBoxOk 7 ⟨32, 33, 4, 28, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od7_1 :
    lm3HiA11ba_odBoxOk 7 ⟨33, 34, 4, 28, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od7_2 :
    lm3HiA11ba_odBoxOk 7 ⟨34, 35, 4, 28, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od7_3 :
    lm3HiA11ba_odBoxOk 7 ⟨35, 37, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od7_4 :
    lm3HiA11ba_odBoxOk 7 ⟨37, 39, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od7_5 :
    lm3HiA11ba_odBoxOk 7 ⟨39, 41, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od7_6 :
    lm3HiA11ba_odBoxOk 7 ⟨41, 45, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od7_7 :
    lm3HiA11ba_odBoxOk 7 ⟨45, 49, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od7_8 :
    lm3HiA11ba_odBoxOk 7 ⟨49, 53, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od7_9 :
    lm3HiA11ba_odBoxOk 7 ⟨53, 57, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od7_10 :
    lm3HiA11ba_odBoxOk 7 ⟨57, 65, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od7_11 :
    lm3HiA11ba_odBoxOk 7 ⟨65, 73, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od7_12 :
    lm3HiA11ba_odBoxOk 7 ⟨73, 81, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od7_13 :
    lm3HiA11ba_odBoxOk 7 ⟨81, 89, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od7_14 :
    lm3HiA11ba_odBoxOk 7 ⟨89, 97, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od7_15 :
    lm3HiA11ba_odBoxOk 7 ⟨97, 113, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od7_16 :
    lm3HiA11ba_odBoxOk 7 ⟨113, 129, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od7_17 :
    lm3HiA11ba_odBoxOk 7 ⟨129, 144, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiA11ba_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA11ba_pPos lm3HiA11ba_pNeg
      lm3HiA11ba_pPosCol lm3HiA11ba_pNegCol 4072 4096 7950 8075 8000 7
      36 1 8 1 lm3HiA11ba_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od7_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA11ba_od8_0 :
    lm3HiA11ba_odBoxOk 8 ⟨18, 19, 2, 27, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od8_1 :
    lm3HiA11ba_odBoxOk 8 ⟨19, 20, 2, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od8_2 :
    lm3HiA11ba_odBoxOk 8 ⟨20, 21, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od8_3 :
    lm3HiA11ba_odBoxOk 8 ⟨21, 23, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od8_4 :
    lm3HiA11ba_odBoxOk 8 ⟨23, 25, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od8_5 :
    lm3HiA11ba_odBoxOk 8 ⟨25, 27, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od8_6 :
    lm3HiA11ba_odBoxOk 8 ⟨27, 29, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od8_7 :
    lm3HiA11ba_odBoxOk 8 ⟨29, 31, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od8_8 :
    lm3HiA11ba_odBoxOk 8 ⟨31, 35, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od8_9 :
    lm3HiA11ba_odBoxOk 8 ⟨35, 39, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od8_10 :
    lm3HiA11ba_odBoxOk 8 ⟨39, 43, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od8_11 :
    lm3HiA11ba_odBoxOk 8 ⟨43, 47, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od8_12 :
    lm3HiA11ba_odBoxOk 8 ⟨47, 51, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od8_13 :
    lm3HiA11ba_odBoxOk 8 ⟨51, 59, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od8_14 :
    lm3HiA11ba_odBoxOk 8 ⟨59, 67, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od8_15 :
    lm3HiA11ba_odBoxOk 8 ⟨67, 72, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiA11ba_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA11ba_pPos lm3HiA11ba_pNeg
      lm3HiA11ba_pPosCol lm3HiA11ba_pNegCol 4072 4096 7950 8075 8000 8
      36 1 9 1 lm3HiA11ba_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od8_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA11ba_od9_0 :
    lm3HiA11ba_odBoxOk 9 ⟨20, 21, 2, 26, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od9_1 :
    lm3HiA11ba_odBoxOk 9 ⟨42, 43, 4, 26, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od9_2 :
    lm3HiA11ba_odBoxOk 9 ⟨43, 45, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od9_3 :
    lm3HiA11ba_odBoxOk 9 ⟨45, 47, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od9_4 :
    lm3HiA11ba_odBoxOk 9 ⟨47, 51, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od9_5 :
    lm3HiA11ba_odBoxOk 9 ⟨51, 55, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od9_6 :
    lm3HiA11ba_odBoxOk 9 ⟨55, 59, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od9_7 :
    lm3HiA11ba_odBoxOk 9 ⟨59, 63, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od9_8 :
    lm3HiA11ba_odBoxOk 9 ⟨63, 71, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od9_9 :
    lm3HiA11ba_odBoxOk 9 ⟨71, 79, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od9_10 :
    lm3HiA11ba_odBoxOk 9 ⟨79, 87, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od9_11 :
    lm3HiA11ba_odBoxOk 9 ⟨87, 95, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od9_12 :
    lm3HiA11ba_odBoxOk 9 ⟨95, 111, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od9_13 :
    lm3HiA11ba_odBoxOk 9 ⟨111, 127, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od9_14 :
    lm3HiA11ba_odBoxOk 9 ⟨127, 143, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od9_15 :
    lm3HiA11ba_odBoxOk 9 ⟨143, 144, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiA11ba_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA11ba_pPos lm3HiA11ba_pNeg
      lm3HiA11ba_pPosCol lm3HiA11ba_pNegCol 4072 4096 7950 8075 8000 9
      36 1 10 1 lm3HiA11ba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od9_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA11ba_od10_0 :
    lm3HiA11ba_odBoxOk 10 ⟨22, 23, 2, 25, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od10_1 :
    lm3HiA11ba_odBoxOk 10 ⟨23, 24, 2, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od10_2 :
    lm3HiA11ba_odBoxOk 10 ⟨24, 25, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od10_3 :
    lm3HiA11ba_odBoxOk 10 ⟨25, 27, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od10_4 :
    lm3HiA11ba_odBoxOk 10 ⟨27, 29, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od10_5 :
    lm3HiA11ba_odBoxOk 10 ⟨29, 31, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od10_6 :
    lm3HiA11ba_odBoxOk 10 ⟨31, 33, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od10_7 :
    lm3HiA11ba_odBoxOk 10 ⟨33, 37, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od10_8 :
    lm3HiA11ba_odBoxOk 10 ⟨37, 41, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od10_9 :
    lm3HiA11ba_odBoxOk 10 ⟨41, 45, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od10_10 :
    lm3HiA11ba_odBoxOk 10 ⟨45, 49, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od10_11 :
    lm3HiA11ba_odBoxOk 10 ⟨49, 53, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od10_12 :
    lm3HiA11ba_odBoxOk 10 ⟨53, 61, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od10_13 :
    lm3HiA11ba_odBoxOk 10 ⟨61, 69, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od10_14 :
    lm3HiA11ba_odBoxOk 10 ⟨69, 72, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiA11ba_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA11ba_pPos lm3HiA11ba_pNeg
      lm3HiA11ba_pPosCol lm3HiA11ba_pNegCol 4072 4096 7950 8075 8000 10
      36 1 11 1 lm3HiA11ba_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od10_14 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
