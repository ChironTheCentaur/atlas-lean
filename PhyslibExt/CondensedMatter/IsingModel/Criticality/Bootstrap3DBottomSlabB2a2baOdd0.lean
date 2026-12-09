/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a2baCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5170, 0.5184] x [1.0250, 1.0375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..12]` for `botB2a2ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2a2ba_od0_0 :
    botB2a2ba_odBoxOk 0 ⟨24, 25, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od0_1 :
    botB2a2ba_odBoxOk 0 ⟨25, 27, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od0_2 :
    botB2a2ba_odBoxOk 0 ⟨27, 29, 8, 35, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od0_3 :
    botB2a2ba_odBoxOk 0 ⟨29, 33, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od0_4 :
    botB2a2ba_odBoxOk 0 ⟨33, 37, 8, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od0_5 :
    botB2a2ba_odBoxOk 0 ⟨37, 41, 8, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od0_6 :
    botB2a2ba_odBoxOk 0 ⟨41, 45, 8, 33, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od0_7 :
    botB2a2ba_odBoxOk 0 ⟨45, 49, 8, 33, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od0_8 :
    botB2a2ba_odBoxOk 0 ⟨49, 57, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od0_9 :
    botB2a2ba_odBoxOk 0 ⟨57, 65, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od0_10 :
    botB2a2ba_odBoxOk 0 ⟨65, 73, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od0_11 :
    botB2a2ba_odBoxOk 0 ⟨73, 81, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od0_12 :
    botB2a2ba_odBoxOk 0 ⟨81, 89, 8, 28, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od0_13 :
    botB2a2ba_odBoxOk 0 ⟨89, 97, 8, 27, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od0_14 :
    botB2a2ba_odBoxOk 0 ⟨97, 113, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od0_15 :
    botB2a2ba_odBoxOk 0 ⟨113, 129, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od0_16 :
    botB2a2ba_odBoxOk 0 ⟨129, 145, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od0_17 :
    botB2a2ba_odBoxOk 0 ⟨145, 161, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od0_18 :
    botB2a2ba_odBoxOk 0 ⟨161, 177, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od0_19 :
    botB2a2ba_odBoxOk 0 ⟨177, 193, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od0_20 :
    botB2a2ba_odBoxOk 0 ⟨193, 225, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od0_21 :
    botB2a2ba_odBoxOk 0 ⟨225, 257, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od0_22 :
    botB2a2ba_odBoxOk 0 ⟨257, 289, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od0_23 :
    botB2a2ba_odBoxOk 0 ⟨289, 304, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2a2ba_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2ba_pPos botB2a2ba_pNeg
      botB2a2ba_pPosCol botB2a2ba_pNegCol 5170 5184 10250 10375 10000 0
      38 1 3 1 botB2a2ba_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od0_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2ba_od1_0 :
    botB2a2ba_odBoxOk 1 ⟨32, 33, 16, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_1 :
    botB2a2ba_odBoxOk 1 ⟨33, 35, 16, 36, 9, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_2 :
    botB2a2ba_odBoxOk 1 ⟨35, 37, 16, 36, 9, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_3 :
    botB2a2ba_odBoxOk 1 ⟨37, 39, 16, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_4 :
    botB2a2ba_odBoxOk 1 ⟨39, 41, 16, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_5 :
    botB2a2ba_odBoxOk 1 ⟨41, 43, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_6 :
    botB2a2ba_odBoxOk 1 ⟨43, 45, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_7 :
    botB2a2ba_odBoxOk 1 ⟨45, 47, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_8 :
    botB2a2ba_odBoxOk 1 ⟨47, 49, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_9 :
    botB2a2ba_odBoxOk 1 ⟨49, 53, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_10 :
    botB2a2ba_odBoxOk 1 ⟨53, 57, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_11 :
    botB2a2ba_odBoxOk 1 ⟨57, 61, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_12 :
    botB2a2ba_odBoxOk 1 ⟨61, 65, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_13 :
    botB2a2ba_odBoxOk 1 ⟨65, 73, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_14 :
    botB2a2ba_odBoxOk 1 ⟨73, 81, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_15 :
    botB2a2ba_odBoxOk 1 ⟨81, 89, 16, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_16 :
    botB2a2ba_odBoxOk 1 ⟨89, 97, 16, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_17 :
    botB2a2ba_odBoxOk 1 ⟨97, 105, 16, 32, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_18 :
    botB2a2ba_odBoxOk 1 ⟨105, 121, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_19 :
    botB2a2ba_odBoxOk 1 ⟨121, 137, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_20 :
    botB2a2ba_odBoxOk 1 ⟨137, 153, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_21 :
    botB2a2ba_odBoxOk 1 ⟨153, 169, 16, 29, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_22 :
    botB2a2ba_odBoxOk 1 ⟨169, 185, 16, 28, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_23 :
    botB2a2ba_odBoxOk 1 ⟨185, 217, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_24 :
    botB2a2ba_odBoxOk 1 ⟨217, 249, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_25 :
    botB2a2ba_odBoxOk 1 ⟨249, 281, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_26 :
    botB2a2ba_odBoxOk 1 ⟨281, 313, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_27 :
    botB2a2ba_odBoxOk 1 ⟨313, 345, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_28 :
    botB2a2ba_odBoxOk 1 ⟨345, 409, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_29 :
    botB2a2ba_odBoxOk 1 ⟨409, 473, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_30 :
    botB2a2ba_odBoxOk 1 ⟨473, 537, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_31 :
    botB2a2ba_odBoxOk 1 ⟨537, 601, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od1_32 :
    botB2a2ba_odBoxOk 1 ⟨601, 608, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2a2ba_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2ba_pPos botB2a2ba_pNeg
      botB2a2ba_pPosCol botB2a2ba_pNegCol 5170 5184 10250 10375 10000 1
      38 1 2 1 botB2a2ba_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od1_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2ba_od2_0 :
    botB2a2ba_odBoxOk 2 ⟨24, 25, 8, 35, 9, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_1 :
    botB2a2ba_odBoxOk 2 ⟨50, 51, 16, 35, 9, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_2 :
    botB2a2ba_odBoxOk 2 ⟨51, 52, 16, 35, 10, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_3 :
    botB2a2ba_odBoxOk 2 ⟨26, 27, 8, 35, 8, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_4 :
    botB2a2ba_odBoxOk 2 ⟨27, 28, 8, 35, 6, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_5 :
    botB2a2ba_odBoxOk 2 ⟨28, 29, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_6 :
    botB2a2ba_odBoxOk 2 ⟨29, 31, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_7 :
    botB2a2ba_odBoxOk 2 ⟨31, 33, 8, 35, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_8 :
    botB2a2ba_odBoxOk 2 ⟨33, 35, 8, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_9 :
    botB2a2ba_odBoxOk 2 ⟨35, 39, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_10 :
    botB2a2ba_odBoxOk 2 ⟨39, 43, 8, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_11 :
    botB2a2ba_odBoxOk 2 ⟨43, 47, 8, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_12 :
    botB2a2ba_odBoxOk 2 ⟨47, 51, 8, 33, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_13 :
    botB2a2ba_odBoxOk 2 ⟨51, 59, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_14 :
    botB2a2ba_odBoxOk 2 ⟨59, 67, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_15 :
    botB2a2ba_odBoxOk 2 ⟨67, 75, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_16 :
    botB2a2ba_odBoxOk 2 ⟨75, 83, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_17 :
    botB2a2ba_odBoxOk 2 ⟨83, 91, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_18 :
    botB2a2ba_odBoxOk 2 ⟨91, 99, 8, 27, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_19 :
    botB2a2ba_odBoxOk 2 ⟨99, 115, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_20 :
    botB2a2ba_odBoxOk 2 ⟨115, 131, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_21 :
    botB2a2ba_odBoxOk 2 ⟨131, 147, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_22 :
    botB2a2ba_odBoxOk 2 ⟨147, 163, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_23 :
    botB2a2ba_odBoxOk 2 ⟨163, 179, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_24 :
    botB2a2ba_odBoxOk 2 ⟨179, 195, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_25 :
    botB2a2ba_odBoxOk 2 ⟨195, 227, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_26 :
    botB2a2ba_odBoxOk 2 ⟨227, 259, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_27 :
    botB2a2ba_odBoxOk 2 ⟨259, 291, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od2_28 :
    botB2a2ba_odBoxOk 2 ⟨291, 304, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2a2ba_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2ba_pPos botB2a2ba_pNeg
      botB2a2ba_pPosCol botB2a2ba_pNegCol 5170 5184 10250 10375 10000 2
      38 1 3 1 botB2a2ba_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od2_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2ba_od3_0 :
    botB2a2ba_odBoxOk 3 ⟨16, 17, 4, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od3_1 :
    botB2a2ba_odBoxOk 3 ⟨17, 18, 4, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od3_2 :
    botB2a2ba_odBoxOk 3 ⟨36, 37, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od3_3 :
    botB2a2ba_odBoxOk 3 ⟨37, 39, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od3_4 :
    botB2a2ba_odBoxOk 3 ⟨39, 41, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od3_5 :
    botB2a2ba_odBoxOk 3 ⟨41, 43, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od3_6 :
    botB2a2ba_odBoxOk 3 ⟨43, 47, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od3_7 :
    botB2a2ba_odBoxOk 3 ⟨47, 51, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od3_8 :
    botB2a2ba_odBoxOk 3 ⟨51, 55, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od3_9 :
    botB2a2ba_odBoxOk 3 ⟨55, 59, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od3_10 :
    botB2a2ba_odBoxOk 3 ⟨59, 67, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od3_11 :
    botB2a2ba_odBoxOk 3 ⟨67, 75, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od3_12 :
    botB2a2ba_odBoxOk 3 ⟨75, 83, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od3_13 :
    botB2a2ba_odBoxOk 3 ⟨83, 91, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od3_14 :
    botB2a2ba_odBoxOk 3 ⟨91, 99, 8, 27, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od3_15 :
    botB2a2ba_odBoxOk 3 ⟨99, 115, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od3_16 :
    botB2a2ba_odBoxOk 3 ⟨115, 131, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od3_17 :
    botB2a2ba_odBoxOk 3 ⟨131, 147, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od3_18 :
    botB2a2ba_odBoxOk 3 ⟨147, 163, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od3_19 :
    botB2a2ba_odBoxOk 3 ⟨163, 179, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od3_20 :
    botB2a2ba_odBoxOk 3 ⟨179, 211, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od3_21 :
    botB2a2ba_odBoxOk 3 ⟨211, 243, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od3_22 :
    botB2a2ba_odBoxOk 3 ⟨243, 275, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od3_23 :
    botB2a2ba_odBoxOk 3 ⟨275, 304, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2a2ba_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2ba_pPos botB2a2ba_pNeg
      botB2a2ba_pPosCol botB2a2ba_pNegCol 5170 5184 10250 10375 10000 3
      38 1 4 1 botB2a2ba_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od3_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2ba_od4_0 :
    botB2a2ba_odBoxOk 4 ⟨20, 21, 4, 33, 5, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od4_1 :
    botB2a2ba_odBoxOk 4 ⟨21, 23, 4, 33, 5, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od4_2 :
    botB2a2ba_odBoxOk 4 ⟨23, 25, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od4_3 :
    botB2a2ba_odBoxOk 4 ⟨25, 27, 4, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od4_4 :
    botB2a2ba_odBoxOk 4 ⟨27, 29, 4, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od4_5 :
    botB2a2ba_odBoxOk 4 ⟨29, 33, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od4_6 :
    botB2a2ba_odBoxOk 4 ⟨33, 37, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od4_7 :
    botB2a2ba_odBoxOk 4 ⟨37, 41, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od4_8 :
    botB2a2ba_odBoxOk 4 ⟨41, 45, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od4_9 :
    botB2a2ba_odBoxOk 4 ⟨45, 49, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od4_10 :
    botB2a2ba_odBoxOk 4 ⟨49, 53, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od4_11 :
    botB2a2ba_odBoxOk 4 ⟨53, 61, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od4_12 :
    botB2a2ba_odBoxOk 4 ⟨61, 69, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od4_13 :
    botB2a2ba_odBoxOk 4 ⟨69, 77, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od4_14 :
    botB2a2ba_odBoxOk 4 ⟨77, 85, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od4_15 :
    botB2a2ba_odBoxOk 4 ⟨85, 93, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od4_16 :
    botB2a2ba_odBoxOk 4 ⟨93, 109, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od4_17 :
    botB2a2ba_odBoxOk 4 ⟨109, 125, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od4_18 :
    botB2a2ba_odBoxOk 4 ⟨125, 141, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od4_19 :
    botB2a2ba_odBoxOk 4 ⟨141, 152, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2a2ba_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2ba_pPos botB2a2ba_pNeg
      botB2a2ba_pPosCol botB2a2ba_pNegCol 5170 5184 10250 10375 10000 4
      38 1 5 1 botB2a2ba_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od4_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2ba_od5_0 :
    botB2a2ba_odBoxOk 5 ⟨24, 25, 4, 32, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od5_1 :
    botB2a2ba_odBoxOk 5 ⟨25, 26, 4, 32, 5, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od5_2 :
    botB2a2ba_odBoxOk 5 ⟨26, 27, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od5_3 :
    botB2a2ba_odBoxOk 5 ⟨27, 28, 4, 32, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od5_4 :
    botB2a2ba_odBoxOk 5 ⟨14, 15, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od5_5 :
    botB2a2ba_odBoxOk 5 ⟨15, 16, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od5_6 :
    botB2a2ba_odBoxOk 5 ⟨16, 17, 2, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od5_7 :
    botB2a2ba_odBoxOk 5 ⟨17, 19, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od5_8 :
    botB2a2ba_odBoxOk 5 ⟨19, 21, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od5_9 :
    botB2a2ba_odBoxOk 5 ⟨21, 23, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od5_10 :
    botB2a2ba_odBoxOk 5 ⟨23, 25, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od5_11 :
    botB2a2ba_odBoxOk 5 ⟨25, 29, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od5_12 :
    botB2a2ba_odBoxOk 5 ⟨29, 33, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od5_13 :
    botB2a2ba_odBoxOk 5 ⟨33, 37, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od5_14 :
    botB2a2ba_odBoxOk 5 ⟨37, 41, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od5_15 :
    botB2a2ba_odBoxOk 5 ⟨41, 45, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od5_16 :
    botB2a2ba_odBoxOk 5 ⟨45, 53, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od5_17 :
    botB2a2ba_odBoxOk 5 ⟨53, 61, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od5_18 :
    botB2a2ba_odBoxOk 5 ⟨61, 69, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od5_19 :
    botB2a2ba_odBoxOk 5 ⟨69, 76, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2a2ba_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2ba_pPos botB2a2ba_pNeg
      botB2a2ba_pPosCol botB2a2ba_pNegCol 5170 5184 10250 10375 10000 5
      38 1 6 1 botB2a2ba_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od5_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2ba_od6_0 :
    botB2a2ba_odBoxOk 6 ⟨14, 15, 2, 31, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od6_1 :
    botB2a2ba_odBoxOk 6 ⟨15, 16, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od6_2 :
    botB2a2ba_odBoxOk 6 ⟨16, 17, 2, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od6_3 :
    botB2a2ba_odBoxOk 6 ⟨17, 18, 2, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od6_4 :
    botB2a2ba_odBoxOk 6 ⟨9, 10, 1, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od6_5 :
    botB2a2ba_odBoxOk 6 ⟨10, 11, 1, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od6_6 :
    botB2a2ba_odBoxOk 6 ⟨11, 12, 1, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od6_7 :
    botB2a2ba_odBoxOk 6 ⟨12, 13, 1, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od6_8 :
    botB2a2ba_odBoxOk 6 ⟨13, 14, 1, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od6_9 :
    botB2a2ba_odBoxOk 6 ⟨14, 16, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od6_10 :
    botB2a2ba_odBoxOk 6 ⟨16, 18, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od6_11 :
    botB2a2ba_odBoxOk 6 ⟨18, 20, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od6_12 :
    botB2a2ba_odBoxOk 6 ⟨20, 22, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od6_13 :
    botB2a2ba_odBoxOk 6 ⟨22, 24, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od6_14 :
    botB2a2ba_odBoxOk 6 ⟨24, 28, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od6_15 :
    botB2a2ba_odBoxOk 6 ⟨28, 32, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od6_16 :
    botB2a2ba_odBoxOk 6 ⟨32, 36, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od6_17 :
    botB2a2ba_odBoxOk 6 ⟨36, 38, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2a2ba_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2ba_pPos botB2a2ba_pNeg
      botB2a2ba_pPosCol botB2a2ba_pNegCol 5170 5184 10250 10375 10000 6
      38 1 7 1 botB2a2ba_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od6_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2ba_od7_0 :
    botB2a2ba_odBoxOk 7 ⟨32, 33, 4, 30, 5, 0, true⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od7_1 :
    botB2a2ba_odBoxOk 7 ⟨33, 35, 4, 30, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od7_2 :
    botB2a2ba_odBoxOk 7 ⟨35, 37, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od7_3 :
    botB2a2ba_odBoxOk 7 ⟨37, 39, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od7_4 :
    botB2a2ba_odBoxOk 7 ⟨39, 41, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od7_5 :
    botB2a2ba_odBoxOk 7 ⟨41, 45, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od7_6 :
    botB2a2ba_odBoxOk 7 ⟨45, 49, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od7_7 :
    botB2a2ba_odBoxOk 7 ⟨49, 53, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od7_8 :
    botB2a2ba_odBoxOk 7 ⟨53, 57, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od7_9 :
    botB2a2ba_odBoxOk 7 ⟨57, 65, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od7_10 :
    botB2a2ba_odBoxOk 7 ⟨65, 73, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od7_11 :
    botB2a2ba_odBoxOk 7 ⟨73, 81, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od7_12 :
    botB2a2ba_odBoxOk 7 ⟨81, 89, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od7_13 :
    botB2a2ba_odBoxOk 7 ⟨89, 97, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od7_14 :
    botB2a2ba_odBoxOk 7 ⟨97, 113, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od7_15 :
    botB2a2ba_odBoxOk 7 ⟨113, 129, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od7_16 :
    botB2a2ba_odBoxOk 7 ⟨129, 145, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od7_17 :
    botB2a2ba_odBoxOk 7 ⟨145, 152, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2a2ba_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2ba_pPos botB2a2ba_pNeg
      botB2a2ba_pPosCol botB2a2ba_pNegCol 5170 5184 10250 10375 10000 7
      38 1 8 1 botB2a2ba_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od7_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2ba_od8_0 :
    botB2a2ba_odBoxOk 8 ⟨18, 19, 2, 29, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od8_1 :
    botB2a2ba_odBoxOk 8 ⟨19, 20, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od8_2 :
    botB2a2ba_odBoxOk 8 ⟨20, 21, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od8_3 :
    botB2a2ba_odBoxOk 8 ⟨21, 23, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od8_4 :
    botB2a2ba_odBoxOk 8 ⟨23, 25, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od8_5 :
    botB2a2ba_odBoxOk 8 ⟨25, 27, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od8_6 :
    botB2a2ba_odBoxOk 8 ⟨27, 29, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od8_7 :
    botB2a2ba_odBoxOk 8 ⟨29, 31, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od8_8 :
    botB2a2ba_odBoxOk 8 ⟨31, 35, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od8_9 :
    botB2a2ba_odBoxOk 8 ⟨35, 39, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od8_10 :
    botB2a2ba_odBoxOk 8 ⟨39, 43, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od8_11 :
    botB2a2ba_odBoxOk 8 ⟨43, 47, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od8_12 :
    botB2a2ba_odBoxOk 8 ⟨47, 51, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od8_13 :
    botB2a2ba_odBoxOk 8 ⟨51, 59, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od8_14 :
    botB2a2ba_odBoxOk 8 ⟨59, 67, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od8_15 :
    botB2a2ba_odBoxOk 8 ⟨67, 75, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od8_16 :
    botB2a2ba_odBoxOk 8 ⟨75, 76, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2a2ba_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2ba_pPos botB2a2ba_pNeg
      botB2a2ba_pPosCol botB2a2ba_pNegCol 5170 5184 10250 10375 10000 8
      38 1 9 1 botB2a2ba_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od8_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2ba_od9_0 :
    botB2a2ba_odBoxOk 9 ⟨20, 21, 2, 28, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od9_1 :
    botB2a2ba_odBoxOk 9 ⟨42, 43, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od9_2 :
    botB2a2ba_odBoxOk 9 ⟨43, 45, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od9_3 :
    botB2a2ba_odBoxOk 9 ⟨45, 47, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od9_4 :
    botB2a2ba_odBoxOk 9 ⟨47, 51, 4, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od9_5 :
    botB2a2ba_odBoxOk 9 ⟨51, 55, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od9_6 :
    botB2a2ba_odBoxOk 9 ⟨55, 59, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od9_7 :
    botB2a2ba_odBoxOk 9 ⟨59, 63, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od9_8 :
    botB2a2ba_odBoxOk 9 ⟨63, 71, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od9_9 :
    botB2a2ba_odBoxOk 9 ⟨71, 79, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od9_10 :
    botB2a2ba_odBoxOk 9 ⟨79, 87, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od9_11 :
    botB2a2ba_odBoxOk 9 ⟨87, 95, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od9_12 :
    botB2a2ba_odBoxOk 9 ⟨95, 103, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od9_13 :
    botB2a2ba_odBoxOk 9 ⟨103, 119, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od9_14 :
    botB2a2ba_odBoxOk 9 ⟨119, 135, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od9_15 :
    botB2a2ba_odBoxOk 9 ⟨135, 151, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od9_16 :
    botB2a2ba_odBoxOk 9 ⟨151, 152, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2a2ba_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2ba_pPos botB2a2ba_pNeg
      botB2a2ba_pPosCol botB2a2ba_pNegCol 5170 5184 10250 10375 10000 9
      38 1 10 1 botB2a2ba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od9_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2ba_od10_0 :
    botB2a2ba_odBoxOk 10 ⟨22, 23, 2, 27, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od10_1 :
    botB2a2ba_odBoxOk 10 ⟨23, 24, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od10_2 :
    botB2a2ba_odBoxOk 10 ⟨24, 25, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od10_3 :
    botB2a2ba_odBoxOk 10 ⟨25, 27, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od10_4 :
    botB2a2ba_odBoxOk 10 ⟨27, 29, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od10_5 :
    botB2a2ba_odBoxOk 10 ⟨29, 31, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od10_6 :
    botB2a2ba_odBoxOk 10 ⟨31, 33, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od10_7 :
    botB2a2ba_odBoxOk 10 ⟨33, 37, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od10_8 :
    botB2a2ba_odBoxOk 10 ⟨37, 41, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od10_9 :
    botB2a2ba_odBoxOk 10 ⟨41, 45, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od10_10 :
    botB2a2ba_odBoxOk 10 ⟨45, 49, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od10_11 :
    botB2a2ba_odBoxOk 10 ⟨49, 53, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od10_12 :
    botB2a2ba_odBoxOk 10 ⟨53, 61, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od10_13 :
    botB2a2ba_odBoxOk 10 ⟨61, 69, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od10_14 :
    botB2a2ba_odBoxOk 10 ⟨69, 76, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2a2ba_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2ba_pPos botB2a2ba_pNeg
      botB2a2ba_pPosCol botB2a2ba_pNegCol 5170 5184 10250 10375 10000 10
      38 1 11 1 botB2a2ba_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od10_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2ba_od11_0 :
    botB2a2ba_odBoxOk 11 ⟨24, 25, 2, 26, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od11_1 :
    botB2a2ba_odBoxOk 11 ⟨50, 51, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od11_2 :
    botB2a2ba_odBoxOk 11 ⟨51, 53, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od11_3 :
    botB2a2ba_odBoxOk 11 ⟨53, 55, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od11_4 :
    botB2a2ba_odBoxOk 11 ⟨55, 59, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od11_5 :
    botB2a2ba_odBoxOk 11 ⟨59, 63, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od11_6 :
    botB2a2ba_odBoxOk 11 ⟨63, 67, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od11_7 :
    botB2a2ba_odBoxOk 11 ⟨67, 75, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od11_8 :
    botB2a2ba_odBoxOk 11 ⟨75, 83, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od11_9 :
    botB2a2ba_odBoxOk 11 ⟨83, 91, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od11_10 :
    botB2a2ba_odBoxOk 11 ⟨91, 99, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od11_11 :
    botB2a2ba_odBoxOk 11 ⟨99, 107, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od11_12 :
    botB2a2ba_odBoxOk 11 ⟨107, 123, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od11_13 :
    botB2a2ba_odBoxOk 11 ⟨123, 139, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od11_14 :
    botB2a2ba_odBoxOk 11 ⟨139, 152, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2a2ba_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2ba_pPos botB2a2ba_pNeg
      botB2a2ba_pPosCol botB2a2ba_pNegCol 5170 5184 10250 10375 10000 11
      38 1 12 1 botB2a2ba_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od11_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a2ba_od12_0 :
    botB2a2ba_odBoxOk 12 ⟨26, 27, 2, 25, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od12_1 :
    botB2a2ba_odBoxOk 12 ⟨27, 28, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od12_2 :
    botB2a2ba_odBoxOk 12 ⟨28, 29, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od12_3 :
    botB2a2ba_odBoxOk 12 ⟨29, 31, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od12_4 :
    botB2a2ba_odBoxOk 12 ⟨31, 33, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od12_5 :
    botB2a2ba_odBoxOk 12 ⟨33, 35, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od12_6 :
    botB2a2ba_odBoxOk 12 ⟨35, 37, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od12_7 :
    botB2a2ba_odBoxOk 12 ⟨37, 41, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od12_8 :
    botB2a2ba_odBoxOk 12 ⟨41, 45, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od12_9 :
    botB2a2ba_odBoxOk 12 ⟨45, 49, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od12_10 :
    botB2a2ba_odBoxOk 12 ⟨49, 53, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od12_11 :
    botB2a2ba_odBoxOk 12 ⟨53, 57, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od12_12 :
    botB2a2ba_odBoxOk 12 ⟨57, 65, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od12_13 :
    botB2a2ba_odBoxOk 12 ⟨65, 73, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a2ba_od12_14 :
    botB2a2ba_odBoxOk 12 ⟨73, 76, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2a2ba_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a2ba_pPos botB2a2ba_pNeg
      botB2a2ba_pPosCol botB2a2ba_pNegCol 5170 5184 10250 10375 10000 12
      38 1 13 1 botB2a2ba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a2ba_od12_14 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
