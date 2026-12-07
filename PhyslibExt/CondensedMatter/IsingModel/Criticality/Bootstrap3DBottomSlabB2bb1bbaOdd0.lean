/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbaCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5170, 0.5184] x [1.190625, 1.195312]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..8]` for `botB2bb1bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2bb1bba_od0_0 :
    botB2bb1bba_odBoxOk 0 ⟨48, 49, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od0_1 :
    botB2bb1bba_odBoxOk 0 ⟨49, 51, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od0_2 :
    botB2bb1bba_odBoxOk 0 ⟨51, 55, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od0_3 :
    botB2bb1bba_odBoxOk 0 ⟨55, 59, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od0_4 :
    botB2bb1bba_odBoxOk 0 ⟨59, 63, 16, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od0_5 :
    botB2bb1bba_odBoxOk 0 ⟨63, 71, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od0_6 :
    botB2bb1bba_odBoxOk 0 ⟨71, 79, 16, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od0_7 :
    botB2bb1bba_odBoxOk 0 ⟨79, 87, 16, 32, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od0_8 :
    botB2bb1bba_odBoxOk 0 ⟨87, 95, 16, 31, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od0_9 :
    botB2bb1bba_odBoxOk 0 ⟨95, 111, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od0_10 :
    botB2bb1bba_odBoxOk 0 ⟨111, 127, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od0_11 :
    botB2bb1bba_odBoxOk 0 ⟨127, 143, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od0_12 :
    botB2bb1bba_odBoxOk 0 ⟨143, 159, 16, 28, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od0_13 :
    botB2bb1bba_odBoxOk 0 ⟨159, 175, 16, 27, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od0_14 :
    botB2bb1bba_odBoxOk 0 ⟨175, 207, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od0_15 :
    botB2bb1bba_odBoxOk 0 ⟨207, 239, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od0_16 :
    botB2bb1bba_odBoxOk 0 ⟨239, 271, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od0_17 :
    botB2bb1bba_odBoxOk 0 ⟨271, 303, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od0_18 :
    botB2bb1bba_odBoxOk 0 ⟨303, 335, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od0_19 :
    botB2bb1bba_odBoxOk 0 ⟨335, 367, 16, 16, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od0_20 :
    botB2bb1bba_odBoxOk 0 ⟨367, 431, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od0_21 :
    botB2bb1bba_odBoxOk 0 ⟨431, 495, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od0_22 :
    botB2bb1bba_odBoxOk 0 ⟨495, 559, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od0_23 :
    botB2bb1bba_odBoxOk 0 ⟨559, 576, 16, 2, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1bba_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 0
      36 1 3 1 botB2bb1bba_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od0_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od1_0 :
    botB2bb1bba_odBoxOk 1 ⟨32, 33, 16, 34, 10, 4, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_1 :
    botB2bb1bba_odBoxOk 1 ⟨33, 35, 16, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_2 :
    botB2bb1bba_odBoxOk 1 ⟨35, 37, 16, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_3 :
    botB2bb1bba_odBoxOk 1 ⟨37, 41, 16, 34, 7, 4, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_4 :
    botB2bb1bba_odBoxOk 1 ⟨41, 43, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_5 :
    botB2bb1bba_odBoxOk 1 ⟨43, 45, 16, 34, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_6 :
    botB2bb1bba_odBoxOk 1 ⟨45, 49, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_7 :
    botB2bb1bba_odBoxOk 1 ⟨49, 53, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_8 :
    botB2bb1bba_odBoxOk 1 ⟨53, 57, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_9 :
    botB2bb1bba_odBoxOk 1 ⟨57, 61, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_10 :
    botB2bb1bba_odBoxOk 1 ⟨61, 65, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_11 :
    botB2bb1bba_odBoxOk 1 ⟨65, 73, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_12 :
    botB2bb1bba_odBoxOk 1 ⟨73, 81, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_13 :
    botB2bb1bba_odBoxOk 1 ⟨81, 89, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_14 :
    botB2bb1bba_odBoxOk 1 ⟨89, 97, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_15 :
    botB2bb1bba_odBoxOk 1 ⟨97, 105, 16, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_16 :
    botB2bb1bba_odBoxOk 1 ⟨105, 121, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_17 :
    botB2bb1bba_odBoxOk 1 ⟨121, 137, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_18 :
    botB2bb1bba_odBoxOk 1 ⟨137, 153, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_19 :
    botB2bb1bba_odBoxOk 1 ⟨153, 169, 16, 27, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_20 :
    botB2bb1bba_odBoxOk 1 ⟨169, 201, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_21 :
    botB2bb1bba_odBoxOk 1 ⟨201, 233, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_22 :
    botB2bb1bba_odBoxOk 1 ⟨233, 265, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_23 :
    botB2bb1bba_odBoxOk 1 ⟨265, 297, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_24 :
    botB2bb1bba_odBoxOk 1 ⟨297, 329, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_25 :
    botB2bb1bba_odBoxOk 1 ⟨329, 361, 16, 16, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_26 :
    botB2bb1bba_odBoxOk 1 ⟨361, 425, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_27 :
    botB2bb1bba_odBoxOk 1 ⟨425, 489, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_28 :
    botB2bb1bba_odBoxOk 1 ⟨489, 553, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od1_29 :
    botB2bb1bba_odBoxOk 1 ⟨553, 576, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1bba_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 1
      36 1 2 1 botB2bb1bba_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od1_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od2_0 :
    botB2bb1bba_odBoxOk 2 ⟨24, 25, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_1 :
    botB2bb1bba_odBoxOk 2 ⟨25, 26, 8, 33, 10, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_2 :
    botB2bb1bba_odBoxOk 2 ⟨52, 53, 16, 33, 10, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_3 :
    botB2bb1bba_odBoxOk 2 ⟨106, 107, 32, 33, 10, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_4 :
    botB2bb1bba_odBoxOk 2 ⟨107, 109, 32, 33, 10, 4, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_5 :
    botB2bb1bba_odBoxOk 2 ⟨109, 111, 32, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_6 :
    botB2bb1bba_odBoxOk 2 ⟨111, 115, 32, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_7 :
    botB2bb1bba_odBoxOk 2 ⟨115, 119, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_8 :
    botB2bb1bba_odBoxOk 2 ⟨119, 123, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_9 :
    botB2bb1bba_odBoxOk 2 ⟨123, 131, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_10 :
    botB2bb1bba_odBoxOk 2 ⟨131, 139, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_11 :
    botB2bb1bba_odBoxOk 2 ⟨139, 147, 32, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_12 :
    botB2bb1bba_odBoxOk 2 ⟨147, 163, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_13 :
    botB2bb1bba_odBoxOk 2 ⟨163, 179, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_14 :
    botB2bb1bba_odBoxOk 2 ⟨179, 195, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_15 :
    botB2bb1bba_odBoxOk 2 ⟨195, 211, 32, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_16 :
    botB2bb1bba_odBoxOk 2 ⟨211, 243, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_17 :
    botB2bb1bba_odBoxOk 2 ⟨243, 275, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_18 :
    botB2bb1bba_odBoxOk 2 ⟨275, 307, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_19 :
    botB2bb1bba_odBoxOk 2 ⟨307, 339, 32, 27, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_20 :
    botB2bb1bba_odBoxOk 2 ⟨339, 371, 32, 26, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_21 :
    botB2bb1bba_odBoxOk 2 ⟨371, 435, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_22 :
    botB2bb1bba_odBoxOk 2 ⟨435, 499, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_23 :
    botB2bb1bba_odBoxOk 2 ⟨499, 563, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_24 :
    botB2bb1bba_odBoxOk 2 ⟨563, 627, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_25 :
    botB2bb1bba_odBoxOk 2 ⟨627, 691, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_26 :
    botB2bb1bba_odBoxOk 2 ⟨691, 819, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_27 :
    botB2bb1bba_odBoxOk 2 ⟨819, 947, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_28 :
    botB2bb1bba_odBoxOk 2 ⟨947, 1075, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od2_29 :
    botB2bb1bba_odBoxOk 2 ⟨1075, 1152, 32, 3, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1bba_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 2
      36 1 3 1 botB2bb1bba_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od2_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od3_0 :
    botB2bb1bba_odBoxOk 3 ⟨16, 17, 4, 32, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od3_1 :
    botB2bb1bba_odBoxOk 3 ⟨17, 18, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od3_2 :
    botB2bb1bba_odBoxOk 3 ⟨36, 37, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od3_3 :
    botB2bb1bba_odBoxOk 3 ⟨37, 38, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od3_4 :
    botB2bb1bba_odBoxOk 3 ⟨38, 39, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od3_5 :
    botB2bb1bba_odBoxOk 3 ⟨39, 40, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od3_6 :
    botB2bb1bba_odBoxOk 3 ⟨40, 41, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od3_7 :
    botB2bb1bba_odBoxOk 3 ⟨41, 43, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od3_8 :
    botB2bb1bba_odBoxOk 3 ⟨43, 45, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od3_9 :
    botB2bb1bba_odBoxOk 3 ⟨45, 47, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od3_10 :
    botB2bb1bba_odBoxOk 3 ⟨47, 51, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od3_11 :
    botB2bb1bba_odBoxOk 3 ⟨51, 55, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od3_12 :
    botB2bb1bba_odBoxOk 3 ⟨55, 59, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od3_13 :
    botB2bb1bba_odBoxOk 3 ⟨59, 67, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od3_14 :
    botB2bb1bba_odBoxOk 3 ⟨67, 75, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od3_15 :
    botB2bb1bba_odBoxOk 3 ⟨75, 83, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od3_16 :
    botB2bb1bba_odBoxOk 3 ⟨83, 91, 8, 26, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od3_17 :
    botB2bb1bba_odBoxOk 3 ⟨91, 107, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od3_18 :
    botB2bb1bba_odBoxOk 3 ⟨107, 123, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od3_19 :
    botB2bb1bba_odBoxOk 3 ⟨123, 139, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od3_20 :
    botB2bb1bba_odBoxOk 3 ⟨139, 155, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od3_21 :
    botB2bb1bba_odBoxOk 3 ⟨155, 171, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od3_22 :
    botB2bb1bba_odBoxOk 3 ⟨171, 203, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od3_23 :
    botB2bb1bba_odBoxOk 3 ⟨203, 235, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od3_24 :
    botB2bb1bba_odBoxOk 3 ⟨235, 267, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od3_25 :
    botB2bb1bba_odBoxOk 3 ⟨267, 288, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1bba_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 3
      36 1 4 1 botB2bb1bba_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od3_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od4_0 :
    botB2bb1bba_odBoxOk 4 ⟨20, 21, 4, 31, 5, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od4_1 :
    botB2bb1bba_odBoxOk 4 ⟨21, 22, 4, 31, 5, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od4_2 :
    botB2bb1bba_odBoxOk 4 ⟨22, 23, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od4_3 :
    botB2bb1bba_odBoxOk 4 ⟨23, 24, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od4_4 :
    botB2bb1bba_odBoxOk 4 ⟨12, 13, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od4_5 :
    botB2bb1bba_odBoxOk 4 ⟨13, 14, 2, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od4_6 :
    botB2bb1bba_odBoxOk 4 ⟨14, 15, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od4_7 :
    botB2bb1bba_odBoxOk 4 ⟨15, 16, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od4_8 :
    botB2bb1bba_odBoxOk 4 ⟨8, 9, 1, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od4_9 :
    botB2bb1bba_odBoxOk 4 ⟨9, 10, 1, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od4_10 :
    botB2bb1bba_odBoxOk 4 ⟨10, 11, 1, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od4_11 :
    botB2bb1bba_odBoxOk 4 ⟨11, 12, 1, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od4_12 :
    botB2bb1bba_odBoxOk 4 ⟨12, 14, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od4_13 :
    botB2bb1bba_odBoxOk 4 ⟨14, 16, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od4_14 :
    botB2bb1bba_odBoxOk 4 ⟨16, 18, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od4_15 :
    botB2bb1bba_odBoxOk 4 ⟨18, 20, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od4_16 :
    botB2bb1bba_odBoxOk 4 ⟨20, 22, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od4_17 :
    botB2bb1bba_odBoxOk 4 ⟨22, 26, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od4_18 :
    botB2bb1bba_odBoxOk 4 ⟨26, 30, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od4_19 :
    botB2bb1bba_odBoxOk 4 ⟨30, 34, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od4_20 :
    botB2bb1bba_odBoxOk 4 ⟨34, 36, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1bba_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 4
      36 1 5 1 botB2bb1bba_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od4_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od5_0 :
    botB2bb1bba_odBoxOk 5 ⟨24, 25, 4, 30, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od5_1 :
    botB2bb1bba_odBoxOk 5 ⟨25, 26, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od5_2 :
    botB2bb1bba_odBoxOk 5 ⟨52, 53, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od5_3 :
    botB2bb1bba_odBoxOk 5 ⟨53, 54, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od5_4 :
    botB2bb1bba_odBoxOk 5 ⟨54, 55, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od5_5 :
    botB2bb1bba_odBoxOk 5 ⟨55, 56, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od5_6 :
    botB2bb1bba_odBoxOk 5 ⟨56, 57, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od5_7 :
    botB2bb1bba_odBoxOk 5 ⟨57, 59, 8, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od5_8 :
    botB2bb1bba_odBoxOk 5 ⟨59, 61, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od5_9 :
    botB2bb1bba_odBoxOk 5 ⟨61, 65, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od5_10 :
    botB2bb1bba_odBoxOk 5 ⟨65, 69, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od5_11 :
    botB2bb1bba_odBoxOk 5 ⟨69, 73, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od5_12 :
    botB2bb1bba_odBoxOk 5 ⟨73, 81, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od5_13 :
    botB2bb1bba_odBoxOk 5 ⟨81, 89, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od5_14 :
    botB2bb1bba_odBoxOk 5 ⟨89, 97, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od5_15 :
    botB2bb1bba_odBoxOk 5 ⟨97, 105, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od5_16 :
    botB2bb1bba_odBoxOk 5 ⟨105, 121, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od5_17 :
    botB2bb1bba_odBoxOk 5 ⟨121, 137, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od5_18 :
    botB2bb1bba_odBoxOk 5 ⟨137, 153, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od5_19 :
    botB2bb1bba_odBoxOk 5 ⟨153, 169, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od5_20 :
    botB2bb1bba_odBoxOk 5 ⟨169, 185, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od5_21 :
    botB2bb1bba_odBoxOk 5 ⟨185, 217, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od5_22 :
    botB2bb1bba_odBoxOk 5 ⟨217, 249, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od5_23 :
    botB2bb1bba_odBoxOk 5 ⟨249, 281, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od5_24 :
    botB2bb1bba_odBoxOk 5 ⟨281, 288, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1bba_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 5
      36 1 6 1 botB2bb1bba_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od5_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od6_0 :
    botB2bb1bba_odBoxOk 6 ⟨28, 29, 4, 29, 5, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od6_1 :
    botB2bb1bba_odBoxOk 6 ⟨29, 31, 4, 29, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od6_2 :
    botB2bb1bba_odBoxOk 6 ⟨31, 33, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od6_3 :
    botB2bb1bba_odBoxOk 6 ⟨33, 35, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od6_4 :
    botB2bb1bba_odBoxOk 6 ⟨35, 37, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od6_5 :
    botB2bb1bba_odBoxOk 6 ⟨37, 41, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od6_6 :
    botB2bb1bba_odBoxOk 6 ⟨41, 45, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od6_7 :
    botB2bb1bba_odBoxOk 6 ⟨45, 49, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od6_8 :
    botB2bb1bba_odBoxOk 6 ⟨49, 53, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od6_9 :
    botB2bb1bba_odBoxOk 6 ⟨53, 61, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od6_10 :
    botB2bb1bba_odBoxOk 6 ⟨61, 69, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od6_11 :
    botB2bb1bba_odBoxOk 6 ⟨69, 77, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od6_12 :
    botB2bb1bba_odBoxOk 6 ⟨77, 85, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od6_13 :
    botB2bb1bba_odBoxOk 6 ⟨85, 93, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od6_14 :
    botB2bb1bba_odBoxOk 6 ⟨93, 109, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od6_15 :
    botB2bb1bba_odBoxOk 6 ⟨109, 125, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od6_16 :
    botB2bb1bba_odBoxOk 6 ⟨125, 141, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od6_17 :
    botB2bb1bba_odBoxOk 6 ⟨141, 144, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1bba_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 6
      36 1 7 1 botB2bb1bba_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od6_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od7_0 :
    botB2bb1bba_odBoxOk 7 ⟨32, 33, 4, 28, 5, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od7_1 :
    botB2bb1bba_odBoxOk 7 ⟨33, 34, 4, 28, 7, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od7_2 :
    botB2bb1bba_odBoxOk 7 ⟨68, 69, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od7_3 :
    botB2bb1bba_odBoxOk 7 ⟨69, 71, 8, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od7_4 :
    botB2bb1bba_odBoxOk 7 ⟨71, 73, 8, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od7_5 :
    botB2bb1bba_odBoxOk 7 ⟨73, 75, 8, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od7_6 :
    botB2bb1bba_odBoxOk 7 ⟨75, 79, 8, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od7_7 :
    botB2bb1bba_odBoxOk 7 ⟨79, 83, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od7_8 :
    botB2bb1bba_odBoxOk 7 ⟨83, 87, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od7_9 :
    botB2bb1bba_odBoxOk 7 ⟨87, 95, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od7_10 :
    botB2bb1bba_odBoxOk 7 ⟨95, 103, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od7_11 :
    botB2bb1bba_odBoxOk 7 ⟨103, 111, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od7_12 :
    botB2bb1bba_odBoxOk 7 ⟨111, 127, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od7_13 :
    botB2bb1bba_odBoxOk 7 ⟨127, 143, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od7_14 :
    botB2bb1bba_odBoxOk 7 ⟨143, 159, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od7_15 :
    botB2bb1bba_odBoxOk 7 ⟨159, 175, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od7_16 :
    botB2bb1bba_odBoxOk 7 ⟨175, 191, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od7_17 :
    botB2bb1bba_odBoxOk 7 ⟨191, 223, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od7_18 :
    botB2bb1bba_odBoxOk 7 ⟨223, 255, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od7_19 :
    botB2bb1bba_odBoxOk 7 ⟨255, 287, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od7_20 :
    botB2bb1bba_odBoxOk 7 ⟨287, 288, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1bba_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 7
      36 1 8 1 botB2bb1bba_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od7_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bba_od8_0 :
    botB2bb1bba_odBoxOk 8 ⟨18, 19, 2, 27, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od8_1 :
    botB2bb1bba_odBoxOk 8 ⟨38, 39, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od8_2 :
    botB2bb1bba_odBoxOk 8 ⟨39, 41, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od8_3 :
    botB2bb1bba_odBoxOk 8 ⟨41, 43, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od8_4 :
    botB2bb1bba_odBoxOk 8 ⟨43, 47, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od8_5 :
    botB2bb1bba_odBoxOk 8 ⟨47, 51, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od8_6 :
    botB2bb1bba_odBoxOk 8 ⟨51, 55, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od8_7 :
    botB2bb1bba_odBoxOk 8 ⟨55, 59, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od8_8 :
    botB2bb1bba_odBoxOk 8 ⟨59, 67, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od8_9 :
    botB2bb1bba_odBoxOk 8 ⟨67, 75, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od8_10 :
    botB2bb1bba_odBoxOk 8 ⟨75, 83, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od8_11 :
    botB2bb1bba_odBoxOk 8 ⟨83, 91, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od8_12 :
    botB2bb1bba_odBoxOk 8 ⟨91, 99, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od8_13 :
    botB2bb1bba_odBoxOk 8 ⟨99, 115, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od8_14 :
    botB2bb1bba_odBoxOk 8 ⟨115, 131, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bba_od8_15 :
    botB2bb1bba_odBoxOk 8 ⟨131, 144, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1bba_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bba_pPos botB2bb1bba_pNeg
      botB2bb1bba_pPosCol botB2bb1bba_pNegCol 41360 41472 95250 95625 80000 8
      36 1 9 1 botB2bb1bba_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bba_od8_15 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
