/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoB13aCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5090, 0.5120] x [0.8500, 0.8750]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..2]` for `lm3LoB13a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoB13a_od0_0 :
    lm3LoB13a_odBoxOk 0 ⟨24, 25, 8, 21, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od0_1 :
    lm3LoB13a_odBoxOk 0 ⟨25, 26, 8, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od0_2 :
    lm3LoB13a_odBoxOk 0 ⟨13, 14, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od0_3 :
    lm3LoB13a_odBoxOk 0 ⟨14, 15, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od0_4 :
    lm3LoB13a_odBoxOk 0 ⟨15, 16, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od0_5 :
    lm3LoB13a_odBoxOk 0 ⟨16, 17, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od0_6 :
    lm3LoB13a_odBoxOk 0 ⟨17, 18, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od0_7 :
    lm3LoB13a_odBoxOk 0 ⟨18, 19, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od0_8 :
    lm3LoB13a_odBoxOk 0 ⟨19, 20, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od0_9 :
    lm3LoB13a_odBoxOk 0 ⟨20, 21, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od0_10 :
    lm3LoB13a_odBoxOk 0 ⟨21, 22, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od0_11 :
    lm3LoB13a_odBoxOk 0 ⟨22, 23, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od0_12 :
    lm3LoB13a_odBoxOk 0 ⟨23, 25, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od0_13 :
    lm3LoB13a_odBoxOk 0 ⟨25, 27, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od0_14 :
    lm3LoB13a_odBoxOk 0 ⟨27, 29, 4, 18, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od0_15 :
    lm3LoB13a_odBoxOk 0 ⟨29, 31, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od0_16 :
    lm3LoB13a_odBoxOk 0 ⟨31, 35, 4, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od0_17 :
    lm3LoB13a_odBoxOk 0 ⟨35, 39, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od0_18 :
    lm3LoB13a_odBoxOk 0 ⟨39, 43, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od0_19 :
    lm3LoB13a_odBoxOk 0 ⟨43, 47, 4, 14, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od0_20 :
    lm3LoB13a_odBoxOk 0 ⟨47, 55, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od0_21 :
    lm3LoB13a_odBoxOk 0 ⟨55, 63, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od0_22 :
    lm3LoB13a_odBoxOk 0 ⟨63, 71, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od0_23 :
    lm3LoB13a_odBoxOk 0 ⟨71, 79, 4, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od0_24 :
    lm3LoB13a_odBoxOk 0 ⟨79, 87, 4, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od0_25 :
    lm3LoB13a_odBoxOk 0 ⟨87, 96, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3LoB13a_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13a_pPos lm3LoB13a_pNeg
      lm3LoB13a_pPosCol lm3LoB13a_pNegCol 509 512 850 875 1000 0
      24 1 3 1 lm3LoB13a_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od0_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB13a_od1_0 :
    lm3LoB13a_odBoxOk 1 ⟨32, 33, 16, 22, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_1 :
    lm3LoB13a_odBoxOk 1 ⟨33, 34, 16, 22, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_2 :
    lm3LoB13a_odBoxOk 1 ⟨34, 35, 16, 22, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_3 :
    lm3LoB13a_odBoxOk 1 ⟨35, 36, 16, 22, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_4 :
    lm3LoB13a_odBoxOk 1 ⟨36, 37, 16, 22, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_5 :
    lm3LoB13a_odBoxOk 1 ⟨37, 38, 16, 22, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_6 :
    lm3LoB13a_odBoxOk 1 ⟨19, 20, 8, 22, 12, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_7 :
    lm3LoB13a_odBoxOk 1 ⟨40, 41, 16, 22, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_8 :
    lm3LoB13a_odBoxOk 1 ⟨41, 42, 16, 22, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_9 :
    lm3LoB13a_odBoxOk 1 ⟨42, 43, 16, 22, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_10 :
    lm3LoB13a_odBoxOk 1 ⟨43, 44, 16, 22, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_11 :
    lm3LoB13a_odBoxOk 1 ⟨22, 23, 8, 22, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_12 :
    lm3LoB13a_odBoxOk 1 ⟨23, 24, 8, 22, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_13 :
    lm3LoB13a_odBoxOk 1 ⟨24, 25, 8, 21, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_14 :
    lm3LoB13a_odBoxOk 1 ⟨25, 26, 8, 21, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_15 :
    lm3LoB13a_odBoxOk 1 ⟨26, 27, 8, 21, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_16 :
    lm3LoB13a_odBoxOk 1 ⟨27, 28, 8, 21, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_17 :
    lm3LoB13a_odBoxOk 1 ⟨28, 29, 8, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_18 :
    lm3LoB13a_odBoxOk 1 ⟨29, 30, 8, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_19 :
    lm3LoB13a_odBoxOk 1 ⟨30, 31, 8, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_20 :
    lm3LoB13a_odBoxOk 1 ⟨31, 32, 8, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_21 :
    lm3LoB13a_odBoxOk 1 ⟨16, 17, 4, 20, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_22 :
    lm3LoB13a_odBoxOk 1 ⟨17, 18, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_23 :
    lm3LoB13a_odBoxOk 1 ⟨18, 19, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_24 :
    lm3LoB13a_odBoxOk 1 ⟨19, 20, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_25 :
    lm3LoB13a_odBoxOk 1 ⟨10, 11, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_26 :
    lm3LoB13a_odBoxOk 1 ⟨11, 12, 2, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_27 :
    lm3LoB13a_odBoxOk 1 ⟨12, 13, 2, 18, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_28 :
    lm3LoB13a_odBoxOk 1 ⟨13, 14, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_29 :
    lm3LoB13a_odBoxOk 1 ⟨7, 8, 1, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_30 :
    lm3LoB13a_odBoxOk 1 ⟨8, 9, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_31 :
    lm3LoB13a_odBoxOk 1 ⟨9, 10, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_32 :
    lm3LoB13a_odBoxOk 1 ⟨10, 11, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_33 :
    lm3LoB13a_odBoxOk 1 ⟨11, 12, 1, 13, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_34 :
    lm3LoB13a_odBoxOk 1 ⟨12, 14, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_35 :
    lm3LoB13a_odBoxOk 1 ⟨14, 16, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_36 :
    lm3LoB13a_odBoxOk 1 ⟨16, 18, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_37 :
    lm3LoB13a_odBoxOk 1 ⟨18, 20, 1, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od1_38 :
    lm3LoB13a_odBoxOk 1 ⟨20, 24, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm3LoB13a_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13a_pPos lm3LoB13a_pNeg
      lm3LoB13a_pPosCol lm3LoB13a_pNegCol 509 512 850 875 1000 1
      24 1 2 1 lm3LoB13a_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od1_38 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoB13a_od2_0 :
    lm3LoB13a_odBoxOk 2 ⟨48, 49, 16, 21, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_1 :
    lm3LoB13a_odBoxOk 2 ⟨49, 50, 16, 21, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_2 :
    lm3LoB13a_odBoxOk 2 ⟨50, 51, 16, 21, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_3 :
    lm3LoB13a_odBoxOk 2 ⟨51, 53, 16, 21, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_4 :
    lm3LoB13a_odBoxOk 2 ⟨53, 55, 16, 21, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_5 :
    lm3LoB13a_odBoxOk 2 ⟨55, 59, 16, 21, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_6 :
    lm3LoB13a_odBoxOk 2 ⟨59, 63, 16, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_7 :
    lm3LoB13a_odBoxOk 2 ⟨63, 67, 16, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_8 :
    lm3LoB13a_odBoxOk 2 ⟨67, 71, 16, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_9 :
    lm3LoB13a_odBoxOk 2 ⟨71, 75, 16, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_10 :
    lm3LoB13a_odBoxOk 2 ⟨75, 79, 16, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_11 :
    lm3LoB13a_odBoxOk 2 ⟨79, 83, 16, 20, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_12 :
    lm3LoB13a_odBoxOk 2 ⟨83, 87, 16, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_13 :
    lm3LoB13a_odBoxOk 2 ⟨87, 91, 16, 19, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_14 :
    lm3LoB13a_odBoxOk 2 ⟨91, 99, 16, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_15 :
    lm3LoB13a_odBoxOk 2 ⟨99, 107, 16, 18, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_16 :
    lm3LoB13a_odBoxOk 2 ⟨107, 115, 16, 18, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_17 :
    lm3LoB13a_odBoxOk 2 ⟨115, 123, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_18 :
    lm3LoB13a_odBoxOk 2 ⟨123, 139, 16, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_19 :
    lm3LoB13a_odBoxOk 2 ⟨139, 155, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_20 :
    lm3LoB13a_odBoxOk 2 ⟨155, 171, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_21 :
    lm3LoB13a_odBoxOk 2 ⟨171, 187, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_22 :
    lm3LoB13a_odBoxOk 2 ⟨187, 203, 16, 13, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_23 :
    lm3LoB13a_odBoxOk 2 ⟨203, 235, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_24 :
    lm3LoB13a_odBoxOk 2 ⟨235, 267, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_25 :
    lm3LoB13a_odBoxOk 2 ⟨267, 299, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_26 :
    lm3LoB13a_odBoxOk 2 ⟨299, 331, 16, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoB13a_od2_27 :
    lm3LoB13a_odBoxOk 2 ⟨331, 384, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3LoB13a_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoB13a_pPos lm3LoB13a_pNeg
      lm3LoB13a_pPosCol lm3LoB13a_pNegCol 509 512 850 875 1000 2
      24 1 3 1 lm3LoB13a_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoB13a_od2_27 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
