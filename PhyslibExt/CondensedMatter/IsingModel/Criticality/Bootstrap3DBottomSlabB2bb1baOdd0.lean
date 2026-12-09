/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1baCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5170, 0.5184] x [1.181250, 1.190625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..7]` for `botB2bb1ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2bb1ba_od0_0 :
    botB2bb1ba_odBoxOk 0 ⟨24, 25, 8, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od0_1 :
    botB2bb1ba_odBoxOk 0 ⟨25, 27, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od0_2 :
    botB2bb1ba_odBoxOk 0 ⟨27, 29, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od0_3 :
    botB2bb1ba_odBoxOk 0 ⟨29, 31, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od0_4 :
    botB2bb1ba_odBoxOk 0 ⟨31, 35, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od0_5 :
    botB2bb1ba_odBoxOk 0 ⟨35, 39, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od0_6 :
    botB2bb1ba_odBoxOk 0 ⟨39, 43, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od0_7 :
    botB2bb1ba_odBoxOk 0 ⟨43, 47, 8, 31, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od0_8 :
    botB2bb1ba_odBoxOk 0 ⟨47, 55, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od0_9 :
    botB2bb1ba_odBoxOk 0 ⟨55, 63, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od0_10 :
    botB2bb1ba_odBoxOk 0 ⟨63, 71, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od0_11 :
    botB2bb1ba_odBoxOk 0 ⟨71, 79, 8, 28, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od0_12 :
    botB2bb1ba_odBoxOk 0 ⟨79, 87, 8, 27, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od0_13 :
    botB2bb1ba_odBoxOk 0 ⟨87, 103, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od0_14 :
    botB2bb1ba_odBoxOk 0 ⟨103, 119, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od0_15 :
    botB2bb1ba_odBoxOk 0 ⟨119, 135, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od0_16 :
    botB2bb1ba_odBoxOk 0 ⟨135, 151, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od0_17 :
    botB2bb1ba_odBoxOk 0 ⟨151, 167, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od0_18 :
    botB2bb1ba_odBoxOk 0 ⟨167, 183, 8, 16, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od0_19 :
    botB2bb1ba_odBoxOk 0 ⟨183, 215, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od0_20 :
    botB2bb1ba_odBoxOk 0 ⟨215, 247, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od0_21 :
    botB2bb1ba_odBoxOk 0 ⟨247, 279, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od0_22 :
    botB2bb1ba_odBoxOk 0 ⟨279, 288, 8, 2, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1ba_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1ba_pPos botB2bb1ba_pNeg
      botB2bb1ba_pPosCol botB2bb1ba_pNegCol 20680 20736 47250 47625 40000 0
      36 1 3 1 botB2bb1ba_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od0_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1ba_od1_0 :
    botB2bb1ba_odBoxOk 1 ⟨32, 33, 16, 34, 9, 4, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_1 :
    botB2bb1ba_odBoxOk 1 ⟨33, 35, 16, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_2 :
    botB2bb1ba_odBoxOk 1 ⟨35, 37, 16, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_3 :
    botB2bb1ba_odBoxOk 1 ⟨37, 41, 16, 34, 7, 4, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_4 :
    botB2bb1ba_odBoxOk 1 ⟨41, 43, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_5 :
    botB2bb1ba_odBoxOk 1 ⟨43, 45, 16, 34, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_6 :
    botB2bb1ba_odBoxOk 1 ⟨45, 49, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_7 :
    botB2bb1ba_odBoxOk 1 ⟨49, 53, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_8 :
    botB2bb1ba_odBoxOk 1 ⟨53, 57, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_9 :
    botB2bb1ba_odBoxOk 1 ⟨57, 61, 16, 33, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_10 :
    botB2bb1ba_odBoxOk 1 ⟨61, 65, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_11 :
    botB2bb1ba_odBoxOk 1 ⟨65, 73, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_12 :
    botB2bb1ba_odBoxOk 1 ⟨73, 81, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_13 :
    botB2bb1ba_odBoxOk 1 ⟨81, 89, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_14 :
    botB2bb1ba_odBoxOk 1 ⟨89, 97, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_15 :
    botB2bb1ba_odBoxOk 1 ⟨97, 105, 16, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_16 :
    botB2bb1ba_odBoxOk 1 ⟨105, 121, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_17 :
    botB2bb1ba_odBoxOk 1 ⟨121, 137, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_18 :
    botB2bb1ba_odBoxOk 1 ⟨137, 153, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_19 :
    botB2bb1ba_odBoxOk 1 ⟨153, 169, 16, 27, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_20 :
    botB2bb1ba_odBoxOk 1 ⟨169, 201, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_21 :
    botB2bb1ba_odBoxOk 1 ⟨201, 233, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_22 :
    botB2bb1ba_odBoxOk 1 ⟨233, 265, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_23 :
    botB2bb1ba_odBoxOk 1 ⟨265, 297, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_24 :
    botB2bb1ba_odBoxOk 1 ⟨297, 329, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_25 :
    botB2bb1ba_odBoxOk 1 ⟨329, 361, 16, 16, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_26 :
    botB2bb1ba_odBoxOk 1 ⟨361, 425, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_27 :
    botB2bb1ba_odBoxOk 1 ⟨425, 489, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_28 :
    botB2bb1ba_odBoxOk 1 ⟨489, 553, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od1_29 :
    botB2bb1ba_odBoxOk 1 ⟨553, 576, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1ba_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1ba_pPos botB2bb1ba_pNeg
      botB2bb1ba_pPosCol botB2bb1ba_pNegCol 20680 20736 47250 47625 40000 1
      36 1 2 1 botB2bb1ba_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od1_29 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1ba_od2_0 :
    botB2bb1ba_odBoxOk 2 ⟨24, 25, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_1 :
    botB2bb1ba_odBoxOk 2 ⟨25, 26, 8, 33, 10, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_2 :
    botB2bb1ba_odBoxOk 2 ⟨52, 53, 16, 33, 10, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_3 :
    botB2bb1ba_odBoxOk 2 ⟨106, 107, 32, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_4 :
    botB2bb1ba_odBoxOk 2 ⟨107, 109, 32, 33, 10, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_5 :
    botB2bb1ba_odBoxOk 2 ⟨109, 113, 32, 33, 10, 4, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_6 :
    botB2bb1ba_odBoxOk 2 ⟨113, 117, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_7 :
    botB2bb1ba_odBoxOk 2 ⟨117, 121, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_8 :
    botB2bb1ba_odBoxOk 2 ⟨121, 129, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_9 :
    botB2bb1ba_odBoxOk 2 ⟨129, 137, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_10 :
    botB2bb1ba_odBoxOk 2 ⟨137, 145, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_11 :
    botB2bb1ba_odBoxOk 2 ⟨145, 161, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_12 :
    botB2bb1ba_odBoxOk 2 ⟨161, 177, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_13 :
    botB2bb1ba_odBoxOk 2 ⟨177, 193, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_14 :
    botB2bb1ba_odBoxOk 2 ⟨193, 209, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_15 :
    botB2bb1ba_odBoxOk 2 ⟨209, 241, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_16 :
    botB2bb1ba_odBoxOk 2 ⟨241, 273, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_17 :
    botB2bb1ba_odBoxOk 2 ⟨273, 305, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_18 :
    botB2bb1ba_odBoxOk 2 ⟨305, 337, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_19 :
    botB2bb1ba_odBoxOk 2 ⟨337, 369, 32, 26, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_20 :
    botB2bb1ba_odBoxOk 2 ⟨369, 433, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_21 :
    botB2bb1ba_odBoxOk 2 ⟨433, 497, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_22 :
    botB2bb1ba_odBoxOk 2 ⟨497, 561, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_23 :
    botB2bb1ba_odBoxOk 2 ⟨561, 625, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_24 :
    botB2bb1ba_odBoxOk 2 ⟨625, 689, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_25 :
    botB2bb1ba_odBoxOk 2 ⟨689, 817, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_26 :
    botB2bb1ba_odBoxOk 2 ⟨817, 945, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_27 :
    botB2bb1ba_odBoxOk 2 ⟨945, 1073, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od2_28 :
    botB2bb1ba_odBoxOk 2 ⟨1073, 1152, 32, 3, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1ba_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1ba_pPos botB2bb1ba_pNeg
      botB2bb1ba_pPosCol botB2bb1ba_pNegCol 20680 20736 47250 47625 40000 2
      36 1 3 1 botB2bb1ba_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od2_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1ba_od3_0 :
    botB2bb1ba_odBoxOk 3 ⟨16, 17, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od3_1 :
    botB2bb1ba_odBoxOk 3 ⟨17, 18, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od3_2 :
    botB2bb1ba_odBoxOk 3 ⟨36, 37, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od3_3 :
    botB2bb1ba_odBoxOk 3 ⟨37, 38, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od3_4 :
    botB2bb1ba_odBoxOk 3 ⟨38, 39, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od3_5 :
    botB2bb1ba_odBoxOk 3 ⟨39, 40, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od3_6 :
    botB2bb1ba_odBoxOk 3 ⟨40, 41, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od3_7 :
    botB2bb1ba_odBoxOk 3 ⟨41, 43, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od3_8 :
    botB2bb1ba_odBoxOk 3 ⟨43, 45, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od3_9 :
    botB2bb1ba_odBoxOk 3 ⟨45, 47, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od3_10 :
    botB2bb1ba_odBoxOk 3 ⟨47, 51, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od3_11 :
    botB2bb1ba_odBoxOk 3 ⟨51, 55, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od3_12 :
    botB2bb1ba_odBoxOk 3 ⟨55, 59, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od3_13 :
    botB2bb1ba_odBoxOk 3 ⟨59, 67, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od3_14 :
    botB2bb1ba_odBoxOk 3 ⟨67, 75, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od3_15 :
    botB2bb1ba_odBoxOk 3 ⟨75, 83, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od3_16 :
    botB2bb1ba_odBoxOk 3 ⟨83, 91, 8, 26, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od3_17 :
    botB2bb1ba_odBoxOk 3 ⟨91, 107, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od3_18 :
    botB2bb1ba_odBoxOk 3 ⟨107, 123, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od3_19 :
    botB2bb1ba_odBoxOk 3 ⟨123, 139, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od3_20 :
    botB2bb1ba_odBoxOk 3 ⟨139, 155, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od3_21 :
    botB2bb1ba_odBoxOk 3 ⟨155, 171, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od3_22 :
    botB2bb1ba_odBoxOk 3 ⟨171, 203, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od3_23 :
    botB2bb1ba_odBoxOk 3 ⟨203, 235, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od3_24 :
    botB2bb1ba_odBoxOk 3 ⟨235, 267, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od3_25 :
    botB2bb1ba_odBoxOk 3 ⟨267, 288, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1ba_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1ba_pPos botB2bb1ba_pNeg
      botB2bb1ba_pPosCol botB2bb1ba_pNegCol 20680 20736 47250 47625 40000 3
      36 1 4 1 botB2bb1ba_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od3_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1ba_od4_0 :
    botB2bb1ba_odBoxOk 4 ⟨20, 21, 4, 31, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od4_1 :
    botB2bb1ba_odBoxOk 4 ⟨21, 22, 4, 31, 5, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od4_2 :
    botB2bb1ba_odBoxOk 4 ⟨22, 23, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od4_3 :
    botB2bb1ba_odBoxOk 4 ⟨23, 24, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od4_4 :
    botB2bb1ba_odBoxOk 4 ⟨12, 13, 2, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od4_5 :
    botB2bb1ba_odBoxOk 4 ⟨13, 14, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od4_6 :
    botB2bb1ba_odBoxOk 4 ⟨14, 15, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od4_7 :
    botB2bb1ba_odBoxOk 4 ⟨15, 16, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od4_8 :
    botB2bb1ba_odBoxOk 4 ⟨8, 9, 1, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od4_9 :
    botB2bb1ba_odBoxOk 4 ⟨9, 10, 1, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od4_10 :
    botB2bb1ba_odBoxOk 4 ⟨10, 11, 1, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od4_11 :
    botB2bb1ba_odBoxOk 4 ⟨11, 12, 1, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od4_12 :
    botB2bb1ba_odBoxOk 4 ⟨12, 14, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od4_13 :
    botB2bb1ba_odBoxOk 4 ⟨14, 16, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od4_14 :
    botB2bb1ba_odBoxOk 4 ⟨16, 18, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od4_15 :
    botB2bb1ba_odBoxOk 4 ⟨18, 20, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od4_16 :
    botB2bb1ba_odBoxOk 4 ⟨20, 22, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od4_17 :
    botB2bb1ba_odBoxOk 4 ⟨22, 26, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od4_18 :
    botB2bb1ba_odBoxOk 4 ⟨26, 30, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od4_19 :
    botB2bb1ba_odBoxOk 4 ⟨30, 34, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od4_20 :
    botB2bb1ba_odBoxOk 4 ⟨34, 36, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1ba_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1ba_pPos botB2bb1ba_pNeg
      botB2bb1ba_pPosCol botB2bb1ba_pNegCol 20680 20736 47250 47625 40000 4
      36 1 5 1 botB2bb1ba_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od4_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1ba_od5_0 :
    botB2bb1ba_odBoxOk 5 ⟨24, 25, 4, 30, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od5_1 :
    botB2bb1ba_odBoxOk 5 ⟨25, 26, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od5_2 :
    botB2bb1ba_odBoxOk 5 ⟨52, 53, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od5_3 :
    botB2bb1ba_odBoxOk 5 ⟨53, 54, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od5_4 :
    botB2bb1ba_odBoxOk 5 ⟨54, 55, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od5_5 :
    botB2bb1ba_odBoxOk 5 ⟨55, 56, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od5_6 :
    botB2bb1ba_odBoxOk 5 ⟨56, 57, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od5_7 :
    botB2bb1ba_odBoxOk 5 ⟨57, 59, 8, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od5_8 :
    botB2bb1ba_odBoxOk 5 ⟨59, 61, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od5_9 :
    botB2bb1ba_odBoxOk 5 ⟨61, 65, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od5_10 :
    botB2bb1ba_odBoxOk 5 ⟨65, 69, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od5_11 :
    botB2bb1ba_odBoxOk 5 ⟨69, 73, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od5_12 :
    botB2bb1ba_odBoxOk 5 ⟨73, 81, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od5_13 :
    botB2bb1ba_odBoxOk 5 ⟨81, 89, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od5_14 :
    botB2bb1ba_odBoxOk 5 ⟨89, 97, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od5_15 :
    botB2bb1ba_odBoxOk 5 ⟨97, 105, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od5_16 :
    botB2bb1ba_odBoxOk 5 ⟨105, 121, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od5_17 :
    botB2bb1ba_odBoxOk 5 ⟨121, 137, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od5_18 :
    botB2bb1ba_odBoxOk 5 ⟨137, 153, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od5_19 :
    botB2bb1ba_odBoxOk 5 ⟨153, 169, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od5_20 :
    botB2bb1ba_odBoxOk 5 ⟨169, 185, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od5_21 :
    botB2bb1ba_odBoxOk 5 ⟨185, 217, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od5_22 :
    botB2bb1ba_odBoxOk 5 ⟨217, 249, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od5_23 :
    botB2bb1ba_odBoxOk 5 ⟨249, 281, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od5_24 :
    botB2bb1ba_odBoxOk 5 ⟨281, 288, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1ba_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1ba_pPos botB2bb1ba_pNeg
      botB2bb1ba_pPosCol botB2bb1ba_pNegCol 20680 20736 47250 47625 40000 5
      36 1 6 1 botB2bb1ba_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od5_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1ba_od6_0 :
    botB2bb1ba_odBoxOk 6 ⟨28, 29, 4, 29, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od6_1 :
    botB2bb1ba_odBoxOk 6 ⟨29, 31, 4, 29, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od6_2 :
    botB2bb1ba_odBoxOk 6 ⟨31, 33, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od6_3 :
    botB2bb1ba_odBoxOk 6 ⟨33, 35, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od6_4 :
    botB2bb1ba_odBoxOk 6 ⟨35, 37, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od6_5 :
    botB2bb1ba_odBoxOk 6 ⟨37, 41, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od6_6 :
    botB2bb1ba_odBoxOk 6 ⟨41, 45, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od6_7 :
    botB2bb1ba_odBoxOk 6 ⟨45, 49, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od6_8 :
    botB2bb1ba_odBoxOk 6 ⟨49, 53, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od6_9 :
    botB2bb1ba_odBoxOk 6 ⟨53, 61, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od6_10 :
    botB2bb1ba_odBoxOk 6 ⟨61, 69, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od6_11 :
    botB2bb1ba_odBoxOk 6 ⟨69, 77, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od6_12 :
    botB2bb1ba_odBoxOk 6 ⟨77, 85, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od6_13 :
    botB2bb1ba_odBoxOk 6 ⟨85, 93, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od6_14 :
    botB2bb1ba_odBoxOk 6 ⟨93, 109, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od6_15 :
    botB2bb1ba_odBoxOk 6 ⟨109, 125, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od6_16 :
    botB2bb1ba_odBoxOk 6 ⟨125, 141, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od6_17 :
    botB2bb1ba_odBoxOk 6 ⟨141, 144, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1ba_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1ba_pPos botB2bb1ba_pNeg
      botB2bb1ba_pPosCol botB2bb1ba_pNegCol 20680 20736 47250 47625 40000 6
      36 1 7 1 botB2bb1ba_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od6_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1ba_od7_0 :
    botB2bb1ba_odBoxOk 7 ⟨32, 33, 4, 28, 5, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od7_1 :
    botB2bb1ba_odBoxOk 7 ⟨33, 34, 4, 28, 5, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od7_2 :
    botB2bb1ba_odBoxOk 7 ⟨68, 69, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od7_3 :
    botB2bb1ba_odBoxOk 7 ⟨69, 70, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od7_4 :
    botB2bb1ba_odBoxOk 7 ⟨35, 36, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od7_5 :
    botB2bb1ba_odBoxOk 7 ⟨36, 37, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od7_6 :
    botB2bb1ba_odBoxOk 7 ⟨37, 38, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od7_7 :
    botB2bb1ba_odBoxOk 7 ⟨19, 20, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od7_8 :
    botB2bb1ba_odBoxOk 7 ⟨20, 21, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od7_9 :
    botB2bb1ba_odBoxOk 7 ⟨21, 23, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od7_10 :
    botB2bb1ba_odBoxOk 7 ⟨23, 25, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od7_11 :
    botB2bb1ba_odBoxOk 7 ⟨25, 27, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od7_12 :
    botB2bb1ba_odBoxOk 7 ⟨27, 31, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od7_13 :
    botB2bb1ba_odBoxOk 7 ⟨31, 35, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od7_14 :
    botB2bb1ba_odBoxOk 7 ⟨35, 39, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od7_15 :
    botB2bb1ba_odBoxOk 7 ⟨39, 43, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od7_16 :
    botB2bb1ba_odBoxOk 7 ⟨43, 47, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od7_17 :
    botB2bb1ba_odBoxOk 7 ⟨47, 55, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od7_18 :
    botB2bb1ba_odBoxOk 7 ⟨55, 63, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od7_19 :
    botB2bb1ba_odBoxOk 7 ⟨63, 71, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od7_20 :
    botB2bb1ba_odBoxOk 7 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb1ba_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1ba_pPos botB2bb1ba_pNeg
      botB2bb1ba_pPosCol botB2bb1ba_pNegCol 20680 20736 47250 47625 40000 7
      36 1 8 1 botB2bb1ba_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od7_20 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
