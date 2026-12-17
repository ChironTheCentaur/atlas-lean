/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaCore

/-!
# Mixed Odd Continuum Chunk 2 for `[0.5170, 0.5184] x [1.115625, 1.120313]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..3]` for `botB2ba1bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2ba1bba_od2_0 :
    botB2ba1bba_odBoxOk 2 ⟨48, 49, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_1 :
    botB2ba1bba_odBoxOk 2 ⟨49, 50, 16, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_2 :
    botB2ba1bba_odBoxOk 2 ⟨50, 51, 16, 41, 14, 4, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_3 :
    botB2ba1bba_odBoxOk 2 ⟨102, 103, 32, 41, 15, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_4 :
    botB2ba1bba_odBoxOk 2 ⟨103, 104, 32, 41, 16, 4, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_5 :
    botB2ba1bba_odBoxOk 2 ⟨208, 209, 64, 41, 17, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_6 :
    botB2ba1bba_odBoxOk 2 ⟨209, 210, 64, 41, 16, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_7 :
    botB2ba1bba_odBoxOk 2 ⟨105, 106, 32, 41, 16, 4, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_8 :
    botB2ba1bba_odBoxOk 2 ⟨106, 107, 32, 41, 14, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_9 :
    botB2ba1bba_odBoxOk 2 ⟨107, 109, 32, 41, 14, 4, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_10 :
    botB2ba1bba_odBoxOk 2 ⟨109, 111, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_11 :
    botB2ba1bba_odBoxOk 2 ⟨111, 113, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_12 :
    botB2ba1bba_odBoxOk 2 ⟨113, 115, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_13 :
    botB2ba1bba_odBoxOk 2 ⟨115, 117, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_14 :
    botB2ba1bba_odBoxOk 2 ⟨117, 119, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_15 :
    botB2ba1bba_odBoxOk 2 ⟨119, 121, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_16 :
    botB2ba1bba_odBoxOk 2 ⟨121, 125, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_17 :
    botB2ba1bba_odBoxOk 2 ⟨125, 129, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_18 :
    botB2ba1bba_odBoxOk 2 ⟨129, 133, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_19 :
    botB2ba1bba_odBoxOk 2 ⟨133, 141, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_20 :
    botB2ba1bba_odBoxOk 2 ⟨141, 149, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_21 :
    botB2ba1bba_odBoxOk 2 ⟨149, 157, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_22 :
    botB2ba1bba_odBoxOk 2 ⟨157, 165, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_23 :
    botB2ba1bba_odBoxOk 2 ⟨165, 181, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_24 :
    botB2ba1bba_odBoxOk 2 ⟨181, 197, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_25 :
    botB2ba1bba_odBoxOk 2 ⟨197, 213, 32, 38, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_26 :
    botB2ba1bba_odBoxOk 2 ⟨213, 229, 32, 38, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_27 :
    botB2ba1bba_odBoxOk 2 ⟨229, 261, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_28 :
    botB2ba1bba_odBoxOk 2 ⟨261, 293, 32, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_29 :
    botB2ba1bba_odBoxOk 2 ⟨293, 325, 32, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_30 :
    botB2ba1bba_odBoxOk 2 ⟨325, 357, 32, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_31 :
    botB2ba1bba_odBoxOk 2 ⟨357, 389, 32, 33, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_32 :
    botB2ba1bba_odBoxOk 2 ⟨389, 453, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_33 :
    botB2ba1bba_odBoxOk 2 ⟨453, 517, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_34 :
    botB2ba1bba_odBoxOk 2 ⟨517, 581, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_35 :
    botB2ba1bba_odBoxOk 2 ⟨581, 645, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_36 :
    botB2ba1bba_odBoxOk 2 ⟨645, 709, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_37 :
    botB2ba1bba_odBoxOk 2 ⟨709, 773, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_38 :
    botB2ba1bba_odBoxOk 2 ⟨773, 901, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_39 :
    botB2ba1bba_odBoxOk 2 ⟨901, 1029, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_40 :
    botB2ba1bba_odBoxOk 2 ⟨1029, 1157, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_41 :
    botB2ba1bba_odBoxOk 2 ⟨1157, 1285, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od2_42 :
    botB2ba1bba_odBoxOk 2 ⟨1285, 1408, 32, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bba_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 2
      44 1 3 1 botB2ba1bba_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od2_42 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od3_0 :
    botB2ba1bba_odBoxOk 3 ⟨32, 33, 8, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_1 :
    botB2ba1bba_odBoxOk 3 ⟨33, 34, 8, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_2 :
    botB2ba1bba_odBoxOk 3 ⟨34, 35, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_3 :
    botB2ba1bba_odBoxOk 3 ⟨35, 36, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_4 :
    botB2ba1bba_odBoxOk 3 ⟨72, 73, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_5 :
    botB2ba1bba_odBoxOk 3 ⟨73, 74, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_6 :
    botB2ba1bba_odBoxOk 3 ⟨74, 75, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_7 :
    botB2ba1bba_odBoxOk 3 ⟨75, 76, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_8 :
    botB2ba1bba_odBoxOk 3 ⟨76, 77, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_9 :
    botB2ba1bba_odBoxOk 3 ⟨77, 78, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_10 :
    botB2ba1bba_odBoxOk 3 ⟨39, 40, 8, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_11 :
    botB2ba1bba_odBoxOk 3 ⟨40, 41, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_12 :
    botB2ba1bba_odBoxOk 3 ⟨41, 42, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_13 :
    botB2ba1bba_odBoxOk 3 ⟨21, 22, 4, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_14 :
    botB2ba1bba_odBoxOk 3 ⟨22, 23, 4, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_15 :
    botB2ba1bba_odBoxOk 3 ⟨23, 24, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_16 :
    botB2ba1bba_odBoxOk 3 ⟨12, 13, 2, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_17 :
    botB2ba1bba_odBoxOk 3 ⟨13, 14, 2, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_18 :
    botB2ba1bba_odBoxOk 3 ⟨14, 15, 2, 37, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_19 :
    botB2ba1bba_odBoxOk 3 ⟨15, 17, 2, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_20 :
    botB2ba1bba_odBoxOk 3 ⟨17, 19, 2, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_21 :
    botB2ba1bba_odBoxOk 3 ⟨19, 21, 2, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_22 :
    botB2ba1bba_odBoxOk 3 ⟨21, 23, 2, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_23 :
    botB2ba1bba_odBoxOk 3 ⟨23, 27, 2, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_24 :
    botB2ba1bba_odBoxOk 3 ⟨27, 31, 2, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_25 :
    botB2ba1bba_odBoxOk 3 ⟨31, 35, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_26 :
    botB2ba1bba_odBoxOk 3 ⟨35, 39, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_27 :
    botB2ba1bba_odBoxOk 3 ⟨39, 43, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_28 :
    botB2ba1bba_odBoxOk 3 ⟨43, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_29 :
    botB2ba1bba_odBoxOk 3 ⟨51, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_30 :
    botB2ba1bba_odBoxOk 3 ⟨59, 67, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_31 :
    botB2ba1bba_odBoxOk 3 ⟨67, 75, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_32 :
    botB2ba1bba_odBoxOk 3 ⟨75, 83, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od3_33 :
    botB2ba1bba_odBoxOk 3 ⟨83, 88, 2, 3, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bba_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 3
      44 1 4 1 botB2ba1bba_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od3_33 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
