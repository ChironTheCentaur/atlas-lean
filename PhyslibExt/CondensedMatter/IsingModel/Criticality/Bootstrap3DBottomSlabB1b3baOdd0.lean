/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1b3baCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5170, 0.5184] x [0.8750, 0.8875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..2]` for `botB1b3ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB1b3ba_od0_0 :
    botB1b3ba_odBoxOk 0 ⟨48, 49, 16, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od0_1 :
    botB1b3ba_odBoxOk 0 ⟨49, 51, 16, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od0_2 :
    botB1b3ba_odBoxOk 0 ⟨51, 53, 16, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od0_3 :
    botB1b3ba_odBoxOk 0 ⟨53, 57, 16, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od0_4 :
    botB1b3ba_odBoxOk 0 ⟨57, 61, 16, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od0_5 :
    botB1b3ba_odBoxOk 0 ⟨61, 65, 16, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od0_6 :
    botB1b3ba_odBoxOk 0 ⟨65, 69, 16, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od0_7 :
    botB1b3ba_odBoxOk 0 ⟨69, 73, 16, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od0_8 :
    botB1b3ba_odBoxOk 0 ⟨73, 77, 16, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od0_9 :
    botB1b3ba_odBoxOk 0 ⟨77, 81, 16, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od0_10 :
    botB1b3ba_odBoxOk 0 ⟨81, 85, 16, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od0_11 :
    botB1b3ba_odBoxOk 0 ⟨85, 89, 16, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od0_12 :
    botB1b3ba_odBoxOk 0 ⟨89, 93, 16, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od0_13 :
    botB1b3ba_odBoxOk 0 ⟨93, 101, 16, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od0_14 :
    botB1b3ba_odBoxOk 0 ⟨101, 109, 16, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od0_15 :
    botB1b3ba_odBoxOk 0 ⟨109, 117, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od0_16 :
    botB1b3ba_odBoxOk 0 ⟨117, 125, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od0_17 :
    botB1b3ba_odBoxOk 0 ⟨125, 141, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od0_18 :
    botB1b3ba_odBoxOk 0 ⟨141, 157, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od0_19 :
    botB1b3ba_odBoxOk 0 ⟨157, 173, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od0_20 :
    botB1b3ba_odBoxOk 0 ⟨173, 189, 16, 10, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od0_21 :
    botB1b3ba_odBoxOk 0 ⟨189, 221, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od0_22 :
    botB1b3ba_odBoxOk 0 ⟨221, 253, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od0_23 :
    botB1b3ba_odBoxOk 0 ⟨253, 285, 16, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od0_24 :
    botB1b3ba_odBoxOk 0 ⟨285, 320, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB1b3ba_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b3ba_pPos botB1b3ba_pNeg
      botB1b3ba_pPosCol botB1b3ba_pNegCol 5170 5184 8750 8875 10000 0
      20 1 3 1 botB1b3ba_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od0_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1b3ba_od1_0 :
    botB1b3ba_odBoxOk 1 ⟨32, 33, 16, 18, 10, 4, true⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_1 :
    botB1b3ba_odBoxOk 1 ⟨33, 34, 16, 18, 10, 1, true⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_2 :
    botB1b3ba_odBoxOk 1 ⟨17, 18, 8, 18, 10, 4, true⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_3 :
    botB1b3ba_odBoxOk 1 ⟨18, 19, 8, 18, 8, 4, true⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_4 :
    botB1b3ba_odBoxOk 1 ⟨19, 20, 8, 18, 10, 1, true⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_5 :
    botB1b3ba_odBoxOk 1 ⟨40, 41, 16, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_6 :
    botB1b3ba_odBoxOk 1 ⟨41, 42, 16, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_7 :
    botB1b3ba_odBoxOk 1 ⟨42, 43, 16, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_8 :
    botB1b3ba_odBoxOk 1 ⟨43, 44, 16, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_9 :
    botB1b3ba_odBoxOk 1 ⟨44, 45, 16, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_10 :
    botB1b3ba_odBoxOk 1 ⟨45, 46, 16, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_11 :
    botB1b3ba_odBoxOk 1 ⟨23, 24, 8, 18, 10, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_12 :
    botB1b3ba_odBoxOk 1 ⟨24, 25, 8, 17, 10, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_13 :
    botB1b3ba_odBoxOk 1 ⟨25, 26, 8, 17, 10, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_14 :
    botB1b3ba_odBoxOk 1 ⟨26, 27, 8, 17, 10, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_15 :
    botB1b3ba_odBoxOk 1 ⟨27, 28, 8, 17, 9, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_16 :
    botB1b3ba_odBoxOk 1 ⟨28, 29, 8, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_17 :
    botB1b3ba_odBoxOk 1 ⟨29, 30, 8, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_18 :
    botB1b3ba_odBoxOk 1 ⟨30, 31, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_19 :
    botB1b3ba_odBoxOk 1 ⟨31, 32, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_20 :
    botB1b3ba_odBoxOk 1 ⟨32, 33, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_21 :
    botB1b3ba_odBoxOk 1 ⟨33, 35, 8, 16, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_22 :
    botB1b3ba_odBoxOk 1 ⟨35, 37, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_23 :
    botB1b3ba_odBoxOk 1 ⟨37, 39, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_24 :
    botB1b3ba_odBoxOk 1 ⟨39, 41, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_25 :
    botB1b3ba_odBoxOk 1 ⟨41, 45, 8, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_26 :
    botB1b3ba_odBoxOk 1 ⟨45, 49, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_27 :
    botB1b3ba_odBoxOk 1 ⟨49, 53, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_28 :
    botB1b3ba_odBoxOk 1 ⟨53, 57, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_29 :
    botB1b3ba_odBoxOk 1 ⟨57, 65, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_30 :
    botB1b3ba_odBoxOk 1 ⟨65, 73, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_31 :
    botB1b3ba_odBoxOk 1 ⟨73, 81, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_32 :
    botB1b3ba_odBoxOk 1 ⟨81, 89, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_33 :
    botB1b3ba_odBoxOk 1 ⟨89, 97, 8, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_34 :
    botB1b3ba_odBoxOk 1 ⟨97, 113, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_35 :
    botB1b3ba_odBoxOk 1 ⟨113, 129, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_36 :
    botB1b3ba_odBoxOk 1 ⟨258, 289, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od1_37 :
    botB1b3ba_odBoxOk 1 ⟨289, 320, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB1b3ba_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b3ba_pPos botB1b3ba_pNeg
      botB1b3ba_pPosCol botB1b3ba_pNegCol 5170 5184 8750 8875 10000 1
      20 1 2 1 botB1b3ba_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od1_37 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1b3ba_od2_0 :
    botB1b3ba_odBoxOk 2 ⟨48, 49, 16, 17, 9, 4, true⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_1 :
    botB1b3ba_odBoxOk 2 ⟨49, 50, 16, 17, 10, 4, true⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_2 :
    botB1b3ba_odBoxOk 2 ⟨50, 51, 16, 17, 10, 1, true⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_3 :
    botB1b3ba_odBoxOk 2 ⟨51, 53, 16, 17, 8, 4, true⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_4 :
    botB1b3ba_odBoxOk 2 ⟨53, 55, 16, 17, 8, 1, true⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_5 :
    botB1b3ba_odBoxOk 2 ⟨55, 57, 16, 17, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_6 :
    botB1b3ba_odBoxOk 2 ⟨57, 59, 16, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_7 :
    botB1b3ba_odBoxOk 2 ⟨59, 61, 16, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_8 :
    botB1b3ba_odBoxOk 2 ⟨61, 65, 16, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_9 :
    botB1b3ba_odBoxOk 2 ⟨65, 69, 16, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_10 :
    botB1b3ba_odBoxOk 2 ⟨69, 73, 16, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_11 :
    botB1b3ba_odBoxOk 2 ⟨73, 77, 16, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_12 :
    botB1b3ba_odBoxOk 2 ⟨77, 81, 16, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_13 :
    botB1b3ba_odBoxOk 2 ⟨81, 85, 16, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_14 :
    botB1b3ba_odBoxOk 2 ⟨85, 89, 16, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_15 :
    botB1b3ba_odBoxOk 2 ⟨89, 93, 16, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_16 :
    botB1b3ba_odBoxOk 2 ⟨93, 97, 16, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_17 :
    botB1b3ba_odBoxOk 2 ⟨97, 105, 16, 14, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_18 :
    botB1b3ba_odBoxOk 2 ⟨105, 113, 16, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_19 :
    botB1b3ba_odBoxOk 2 ⟨113, 121, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_20 :
    botB1b3ba_odBoxOk 2 ⟨121, 129, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_21 :
    botB1b3ba_odBoxOk 2 ⟨129, 145, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_22 :
    botB1b3ba_odBoxOk 2 ⟨145, 161, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_23 :
    botB1b3ba_odBoxOk 2 ⟨161, 177, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_24 :
    botB1b3ba_odBoxOk 2 ⟨177, 193, 16, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_25 :
    botB1b3ba_odBoxOk 2 ⟨193, 225, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_26 :
    botB1b3ba_odBoxOk 2 ⟨225, 257, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_27 :
    botB1b3ba_odBoxOk 2 ⟨514, 577, 32, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b3ba_od2_28 :
    botB1b3ba_odBoxOk 2 ⟨577, 640, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB1b3ba_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b3ba_pPos botB1b3ba_pNeg
      botB1b3ba_pPosCol botB1b3ba_pNegCol 5170 5184 8750 8875 10000 2
      20 1 3 1 botB1b3ba_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b3ba_od2_28 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
