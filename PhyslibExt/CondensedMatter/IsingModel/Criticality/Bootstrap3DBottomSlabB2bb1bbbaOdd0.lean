/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbaCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5170, 0.5184] x [1.1953125, 1.19765625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..7]` for `botB2bb1bbba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2bb1bbba_od0_0 :
    botB2bb1bbba_odBoxOk 0 ⟨48, 49, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od0_1 :
    botB2bb1bbba_odBoxOk 0 ⟨49, 51, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od0_2 :
    botB2bb1bbba_odBoxOk 0 ⟨51, 55, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od0_3 :
    botB2bb1bbba_odBoxOk 0 ⟨55, 59, 16, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od0_4 :
    botB2bb1bbba_odBoxOk 0 ⟨59, 63, 16, 37, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od0_5 :
    botB2bb1bbba_odBoxOk 0 ⟨63, 71, 16, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od0_6 :
    botB2bb1bbba_odBoxOk 0 ⟨71, 79, 16, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od0_7 :
    botB2bb1bbba_odBoxOk 0 ⟨79, 87, 16, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od0_8 :
    botB2bb1bbba_odBoxOk 0 ⟨87, 95, 16, 35, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od0_9 :
    botB2bb1bbba_odBoxOk 0 ⟨95, 111, 16, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od0_10 :
    botB2bb1bbba_odBoxOk 0 ⟨111, 127, 16, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od0_11 :
    botB2bb1bbba_odBoxOk 0 ⟨127, 143, 16, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od0_12 :
    botB2bb1bbba_odBoxOk 0 ⟨143, 159, 16, 32, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od0_13 :
    botB2bb1bbba_odBoxOk 0 ⟨159, 175, 16, 31, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od0_14 :
    botB2bb1bbba_odBoxOk 0 ⟨175, 207, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od0_15 :
    botB2bb1bbba_odBoxOk 0 ⟨207, 239, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od0_16 :
    botB2bb1bbba_odBoxOk 0 ⟨239, 271, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od0_17 :
    botB2bb1bbba_odBoxOk 0 ⟨271, 303, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od0_18 :
    botB2bb1bbba_odBoxOk 0 ⟨303, 335, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od0_19 :
    botB2bb1bbba_odBoxOk 0 ⟨335, 367, 16, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od0_20 :
    botB2bb1bbba_odBoxOk 0 ⟨367, 431, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od0_21 :
    botB2bb1bbba_odBoxOk 0 ⟨431, 495, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od0_22 :
    botB2bb1bbba_odBoxOk 0 ⟨495, 559, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od0_23 :
    botB2bb1bbba_odBoxOk 0 ⟨559, 623, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od0_24 :
    botB2bb1bbba_odBoxOk 0 ⟨623, 640, 16, 2, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1bbba_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 0
      40 1 3 1 botB2bb1bbba_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od0_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od1_0 :
    botB2bb1bbba_odBoxOk 1 ⟨64, 65, 32, 38, 15, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_1 :
    botB2bb1bbba_odBoxOk 1 ⟨65, 67, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_2 :
    botB2bb1bbba_odBoxOk 1 ⟨67, 71, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_3 :
    botB2bb1bbba_odBoxOk 1 ⟨71, 75, 32, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_4 :
    botB2bb1bbba_odBoxOk 1 ⟨75, 79, 32, 38, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_5 :
    botB2bb1bbba_odBoxOk 1 ⟨79, 83, 32, 38, 6, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_6 :
    botB2bb1bbba_odBoxOk 1 ⟨83, 87, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_7 :
    botB2bb1bbba_odBoxOk 1 ⟨87, 91, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_8 :
    botB2bb1bbba_odBoxOk 1 ⟨91, 95, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_9 :
    botB2bb1bbba_odBoxOk 1 ⟨95, 103, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_10 :
    botB2bb1bbba_odBoxOk 1 ⟨103, 111, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_11 :
    botB2bb1bbba_odBoxOk 1 ⟨111, 119, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_12 :
    botB2bb1bbba_odBoxOk 1 ⟨119, 127, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_13 :
    botB2bb1bbba_odBoxOk 1 ⟨127, 135, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_14 :
    botB2bb1bbba_odBoxOk 1 ⟨135, 151, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_15 :
    botB2bb1bbba_odBoxOk 1 ⟨151, 167, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_16 :
    botB2bb1bbba_odBoxOk 1 ⟨167, 183, 32, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_17 :
    botB2bb1bbba_odBoxOk 1 ⟨183, 199, 32, 35, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_18 :
    botB2bb1bbba_odBoxOk 1 ⟨199, 231, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_19 :
    botB2bb1bbba_odBoxOk 1 ⟨231, 263, 32, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_20 :
    botB2bb1bbba_odBoxOk 1 ⟨263, 295, 32, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_21 :
    botB2bb1bbba_odBoxOk 1 ⟨295, 327, 32, 31, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_22 :
    botB2bb1bbba_odBoxOk 1 ⟨327, 359, 32, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_23 :
    botB2bb1bbba_odBoxOk 1 ⟨359, 423, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_24 :
    botB2bb1bbba_odBoxOk 1 ⟨423, 487, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_25 :
    botB2bb1bbba_odBoxOk 1 ⟨487, 551, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_26 :
    botB2bb1bbba_odBoxOk 1 ⟨551, 615, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_27 :
    botB2bb1bbba_odBoxOk 1 ⟨615, 679, 32, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_28 :
    botB2bb1bbba_odBoxOk 1 ⟨679, 807, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_29 :
    botB2bb1bbba_odBoxOk 1 ⟨807, 935, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_30 :
    botB2bb1bbba_odBoxOk 1 ⟨935, 1063, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_31 :
    botB2bb1bbba_odBoxOk 1 ⟨1063, 1191, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od1_32 :
    botB2bb1bbba_odBoxOk 1 ⟨1191, 1280, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1bbba_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 1
      40 1 2 1 botB2bb1bbba_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od1_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od2_0 :
    botB2bb1bbba_odBoxOk 2 ⟨24, 25, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_1 :
    botB2bb1bbba_odBoxOk 2 ⟨25, 26, 8, 37, 9, 4, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_2 :
    botB2bb1bbba_odBoxOk 2 ⟨52, 53, 16, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_3 :
    botB2bb1bbba_odBoxOk 2 ⟨106, 107, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_4 :
    botB2bb1bbba_odBoxOk 2 ⟨107, 108, 32, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_5 :
    botB2bb1bbba_odBoxOk 2 ⟨54, 55, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_6 :
    botB2bb1bbba_odBoxOk 2 ⟨55, 57, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_7 :
    botB2bb1bbba_odBoxOk 2 ⟨57, 59, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_8 :
    botB2bb1bbba_odBoxOk 2 ⟨59, 61, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_9 :
    botB2bb1bbba_odBoxOk 2 ⟨61, 65, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_10 :
    botB2bb1bbba_odBoxOk 2 ⟨65, 69, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_11 :
    botB2bb1bbba_odBoxOk 2 ⟨69, 73, 16, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_12 :
    botB2bb1bbba_odBoxOk 2 ⟨73, 81, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_13 :
    botB2bb1bbba_odBoxOk 2 ⟨81, 89, 16, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_14 :
    botB2bb1bbba_odBoxOk 2 ⟨89, 97, 16, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_15 :
    botB2bb1bbba_odBoxOk 2 ⟨97, 105, 16, 34, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_16 :
    botB2bb1bbba_odBoxOk 2 ⟨105, 121, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_17 :
    botB2bb1bbba_odBoxOk 2 ⟨121, 137, 16, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_18 :
    botB2bb1bbba_odBoxOk 2 ⟨137, 153, 16, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_19 :
    botB2bb1bbba_odBoxOk 2 ⟨153, 169, 16, 31, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_20 :
    botB2bb1bbba_odBoxOk 2 ⟨169, 185, 16, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_21 :
    botB2bb1bbba_odBoxOk 2 ⟨185, 217, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_22 :
    botB2bb1bbba_odBoxOk 2 ⟨217, 249, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_23 :
    botB2bb1bbba_odBoxOk 2 ⟨249, 281, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_24 :
    botB2bb1bbba_odBoxOk 2 ⟨281, 313, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_25 :
    botB2bb1bbba_odBoxOk 2 ⟨313, 345, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_26 :
    botB2bb1bbba_odBoxOk 2 ⟨345, 409, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_27 :
    botB2bb1bbba_odBoxOk 2 ⟨409, 473, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_28 :
    botB2bb1bbba_odBoxOk 2 ⟨473, 537, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_29 :
    botB2bb1bbba_odBoxOk 2 ⟨537, 601, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od2_30 :
    botB2bb1bbba_odBoxOk 2 ⟨601, 640, 16, 3, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1bbba_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 2
      40 1 3 1 botB2bb1bbba_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od2_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od3_0 :
    botB2bb1bbba_odBoxOk 3 ⟨16, 17, 4, 36, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_1 :
    botB2bb1bbba_odBoxOk 3 ⟨17, 18, 4, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_2 :
    botB2bb1bbba_odBoxOk 3 ⟨36, 37, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_3 :
    botB2bb1bbba_odBoxOk 3 ⟨37, 38, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_4 :
    botB2bb1bbba_odBoxOk 3 ⟨38, 39, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_5 :
    botB2bb1bbba_odBoxOk 3 ⟨39, 40, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_6 :
    botB2bb1bbba_odBoxOk 3 ⟨40, 41, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_7 :
    botB2bb1bbba_odBoxOk 3 ⟨41, 43, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_8 :
    botB2bb1bbba_odBoxOk 3 ⟨43, 45, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_9 :
    botB2bb1bbba_odBoxOk 3 ⟨45, 47, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_10 :
    botB2bb1bbba_odBoxOk 3 ⟨47, 51, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_11 :
    botB2bb1bbba_odBoxOk 3 ⟨51, 55, 8, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_12 :
    botB2bb1bbba_odBoxOk 3 ⟨55, 59, 8, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_13 :
    botB2bb1bbba_odBoxOk 3 ⟨59, 67, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_14 :
    botB2bb1bbba_odBoxOk 3 ⟨67, 75, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_15 :
    botB2bb1bbba_odBoxOk 3 ⟨75, 83, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_16 :
    botB2bb1bbba_odBoxOk 3 ⟨83, 91, 8, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_17 :
    botB2bb1bbba_odBoxOk 3 ⟨91, 107, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_18 :
    botB2bb1bbba_odBoxOk 3 ⟨107, 123, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_19 :
    botB2bb1bbba_odBoxOk 3 ⟨123, 139, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_20 :
    botB2bb1bbba_odBoxOk 3 ⟨139, 155, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_21 :
    botB2bb1bbba_odBoxOk 3 ⟨155, 171, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_22 :
    botB2bb1bbba_odBoxOk 3 ⟨171, 203, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_23 :
    botB2bb1bbba_odBoxOk 3 ⟨203, 235, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_24 :
    botB2bb1bbba_odBoxOk 3 ⟨235, 267, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_25 :
    botB2bb1bbba_odBoxOk 3 ⟨267, 299, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od3_26 :
    botB2bb1bbba_odBoxOk 3 ⟨299, 320, 8, 3, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1bbba_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 3
      40 1 4 1 botB2bb1bbba_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od3_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od4_0 :
    botB2bb1bbba_odBoxOk 4 ⟨20, 21, 4, 35, 5, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od4_1 :
    botB2bb1bbba_odBoxOk 4 ⟨21, 22, 4, 35, 5, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od4_2 :
    botB2bb1bbba_odBoxOk 4 ⟨22, 23, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od4_3 :
    botB2bb1bbba_odBoxOk 4 ⟨23, 24, 4, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od4_4 :
    botB2bb1bbba_odBoxOk 4 ⟨12, 13, 2, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od4_5 :
    botB2bb1bbba_odBoxOk 4 ⟨13, 14, 2, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od4_6 :
    botB2bb1bbba_odBoxOk 4 ⟨14, 15, 2, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od4_7 :
    botB2bb1bbba_odBoxOk 4 ⟨15, 16, 2, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od4_8 :
    botB2bb1bbba_odBoxOk 4 ⟨8, 9, 1, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od4_9 :
    botB2bb1bbba_odBoxOk 4 ⟨9, 10, 1, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od4_10 :
    botB2bb1bbba_odBoxOk 4 ⟨10, 11, 1, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od4_11 :
    botB2bb1bbba_odBoxOk 4 ⟨11, 12, 1, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od4_12 :
    botB2bb1bbba_odBoxOk 4 ⟨12, 14, 1, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od4_13 :
    botB2bb1bbba_odBoxOk 4 ⟨14, 16, 1, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od4_14 :
    botB2bb1bbba_odBoxOk 4 ⟨16, 18, 1, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od4_15 :
    botB2bb1bbba_odBoxOk 4 ⟨18, 20, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od4_16 :
    botB2bb1bbba_odBoxOk 4 ⟨20, 22, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od4_17 :
    botB2bb1bbba_odBoxOk 4 ⟨22, 26, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od4_18 :
    botB2bb1bbba_odBoxOk 4 ⟨26, 30, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od4_19 :
    botB2bb1bbba_odBoxOk 4 ⟨30, 34, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od4_20 :
    botB2bb1bbba_odBoxOk 4 ⟨34, 38, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od4_21 :
    botB2bb1bbba_odBoxOk 4 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1bbba_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 4
      40 1 5 1 botB2bb1bbba_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od4_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od5_0 :
    botB2bb1bbba_odBoxOk 5 ⟨24, 25, 4, 34, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od5_1 :
    botB2bb1bbba_odBoxOk 5 ⟨25, 26, 4, 34, 7, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od5_2 :
    botB2bb1bbba_odBoxOk 5 ⟨52, 53, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od5_3 :
    botB2bb1bbba_odBoxOk 5 ⟨53, 54, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od5_4 :
    botB2bb1bbba_odBoxOk 5 ⟨54, 55, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od5_5 :
    botB2bb1bbba_odBoxOk 5 ⟨55, 56, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od5_6 :
    botB2bb1bbba_odBoxOk 5 ⟨56, 57, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od5_7 :
    botB2bb1bbba_odBoxOk 5 ⟨57, 59, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od5_8 :
    botB2bb1bbba_odBoxOk 5 ⟨59, 61, 8, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od5_9 :
    botB2bb1bbba_odBoxOk 5 ⟨61, 65, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od5_10 :
    botB2bb1bbba_odBoxOk 5 ⟨65, 69, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od5_11 :
    botB2bb1bbba_odBoxOk 5 ⟨69, 73, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od5_12 :
    botB2bb1bbba_odBoxOk 5 ⟨73, 81, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od5_13 :
    botB2bb1bbba_odBoxOk 5 ⟨81, 89, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od5_14 :
    botB2bb1bbba_odBoxOk 5 ⟨89, 97, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od5_15 :
    botB2bb1bbba_odBoxOk 5 ⟨97, 105, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od5_16 :
    botB2bb1bbba_odBoxOk 5 ⟨105, 121, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od5_17 :
    botB2bb1bbba_odBoxOk 5 ⟨121, 137, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od5_18 :
    botB2bb1bbba_odBoxOk 5 ⟨137, 153, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od5_19 :
    botB2bb1bbba_odBoxOk 5 ⟨153, 169, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od5_20 :
    botB2bb1bbba_odBoxOk 5 ⟨169, 185, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od5_21 :
    botB2bb1bbba_odBoxOk 5 ⟨185, 217, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od5_22 :
    botB2bb1bbba_odBoxOk 5 ⟨217, 249, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od5_23 :
    botB2bb1bbba_odBoxOk 5 ⟨249, 281, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od5_24 :
    botB2bb1bbba_odBoxOk 5 ⟨281, 313, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od5_25 :
    botB2bb1bbba_odBoxOk 5 ⟨313, 320, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1bbba_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 5
      40 1 6 1 botB2bb1bbba_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od5_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od6_0 :
    botB2bb1bbba_odBoxOk 6 ⟨28, 29, 4, 33, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od6_1 :
    botB2bb1bbba_odBoxOk 6 ⟨29, 31, 4, 33, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od6_2 :
    botB2bb1bbba_odBoxOk 6 ⟨31, 33, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od6_3 :
    botB2bb1bbba_odBoxOk 6 ⟨33, 35, 4, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od6_4 :
    botB2bb1bbba_odBoxOk 6 ⟨35, 37, 4, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od6_5 :
    botB2bb1bbba_odBoxOk 6 ⟨37, 41, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od6_6 :
    botB2bb1bbba_odBoxOk 6 ⟨41, 45, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od6_7 :
    botB2bb1bbba_odBoxOk 6 ⟨45, 49, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od6_8 :
    botB2bb1bbba_odBoxOk 6 ⟨49, 53, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od6_9 :
    botB2bb1bbba_odBoxOk 6 ⟨53, 61, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od6_10 :
    botB2bb1bbba_odBoxOk 6 ⟨61, 69, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od6_11 :
    botB2bb1bbba_odBoxOk 6 ⟨69, 77, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od6_12 :
    botB2bb1bbba_odBoxOk 6 ⟨77, 85, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od6_13 :
    botB2bb1bbba_odBoxOk 6 ⟨85, 93, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od6_14 :
    botB2bb1bbba_odBoxOk 6 ⟨93, 109, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od6_15 :
    botB2bb1bbba_odBoxOk 6 ⟨109, 125, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od6_16 :
    botB2bb1bbba_odBoxOk 6 ⟨125, 141, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od6_17 :
    botB2bb1bbba_odBoxOk 6 ⟨141, 157, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od6_18 :
    botB2bb1bbba_odBoxOk 6 ⟨157, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1bbba_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 6
      40 1 7 1 botB2bb1bbba_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od6_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbba_od7_0 :
    botB2bb1bbba_odBoxOk 7 ⟨32, 33, 4, 32, 5, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od7_1 :
    botB2bb1bbba_odBoxOk 7 ⟨33, 34, 4, 32, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od7_2 :
    botB2bb1bbba_odBoxOk 7 ⟨68, 69, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od7_3 :
    botB2bb1bbba_odBoxOk 7 ⟨69, 71, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od7_4 :
    botB2bb1bbba_odBoxOk 7 ⟨71, 73, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od7_5 :
    botB2bb1bbba_odBoxOk 7 ⟨73, 75, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od7_6 :
    botB2bb1bbba_odBoxOk 7 ⟨75, 79, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od7_7 :
    botB2bb1bbba_odBoxOk 7 ⟨79, 83, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od7_8 :
    botB2bb1bbba_odBoxOk 7 ⟨83, 87, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od7_9 :
    botB2bb1bbba_odBoxOk 7 ⟨87, 95, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od7_10 :
    botB2bb1bbba_odBoxOk 7 ⟨95, 103, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od7_11 :
    botB2bb1bbba_odBoxOk 7 ⟨103, 111, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od7_12 :
    botB2bb1bbba_odBoxOk 7 ⟨111, 127, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od7_13 :
    botB2bb1bbba_odBoxOk 7 ⟨127, 143, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od7_14 :
    botB2bb1bbba_odBoxOk 7 ⟨143, 159, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od7_15 :
    botB2bb1bbba_odBoxOk 7 ⟨159, 175, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od7_16 :
    botB2bb1bbba_odBoxOk 7 ⟨175, 191, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od7_17 :
    botB2bb1bbba_odBoxOk 7 ⟨191, 223, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od7_18 :
    botB2bb1bbba_odBoxOk 7 ⟨223, 255, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od7_19 :
    botB2bb1bbba_odBoxOk 7 ⟨255, 287, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od7_20 :
    botB2bb1bbba_odBoxOk 7 ⟨287, 319, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbba_od7_21 :
    botB2bb1bbba_odBoxOk 7 ⟨319, 320, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1bbba_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbba_pPos botB2bb1bbba_pNeg
      botB2bb1bbba_pPosCol botB2bb1bbba_pNegCol 82720 82944 191250 191625 160000 7
      40 1 8 1 botB2bb1bbba_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbba_od7_21 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
