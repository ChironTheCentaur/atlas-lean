/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAT1bCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5145, 0.5170] x [0.6750, 0.7000]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..5]` for `lm6LoAT1b` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoAT1b_od0_0 :
    lm6LoAT1b_odBoxOk 0 ⟨24, 25, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od0_1 :
    lm6LoAT1b_odBoxOk 0 ⟨25, 27, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od0_2 :
    lm6LoAT1b_odBoxOk 0 ⟨27, 29, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od0_3 :
    lm6LoAT1b_odBoxOk 0 ⟨29, 31, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od0_4 :
    lm6LoAT1b_odBoxOk 0 ⟨31, 33, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od0_5 :
    lm6LoAT1b_odBoxOk 0 ⟨33, 35, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od0_6 :
    lm6LoAT1b_odBoxOk 0 ⟨35, 37, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od0_7 :
    lm6LoAT1b_odBoxOk 0 ⟨37, 39, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od0_8 :
    lm6LoAT1b_odBoxOk 0 ⟨39, 41, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od0_9 :
    lm6LoAT1b_odBoxOk 0 ⟨41, 43, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od0_10 :
    lm6LoAT1b_odBoxOk 0 ⟨43, 47, 8, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od0_11 :
    lm6LoAT1b_odBoxOk 0 ⟨47, 51, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od0_12 :
    lm6LoAT1b_odBoxOk 0 ⟨51, 55, 8, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od0_13 :
    lm6LoAT1b_odBoxOk 0 ⟨55, 59, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od0_14 :
    lm6LoAT1b_odBoxOk 0 ⟨59, 67, 8, 13, 11, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od0_15 :
    lm6LoAT1b_odBoxOk 0 ⟨67, 75, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od0_16 :
    lm6LoAT1b_odBoxOk 0 ⟨75, 83, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od0_17 :
    lm6LoAT1b_odBoxOk 0 ⟨83, 91, 8, 10, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od0_18 :
    lm6LoAT1b_odBoxOk 0 ⟨91, 99, 8, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od0_19 :
    lm6LoAT1b_odBoxOk 0 ⟨99, 115, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od0_20 :
    lm6LoAT1b_odBoxOk 0 ⟨115, 131, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od0_21 :
    lm6LoAT1b_odBoxOk 0 ⟨262, 291, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od0_22 :
    lm6LoAT1b_odBoxOk 0 ⟨291, 320, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoAT1b_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAT1b_pPos lm6LoAT1b_pNeg
      lm6LoAT1b_pPosCol lm6LoAT1b_pNegCol 1029 1034 1350 1400 2000 0
      20 1 3 1 lm6LoAT1b_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od0_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAT1b_od1_0 :
    lm6LoAT1b_odBoxOk 1 ⟨16, 17, 8, 18, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_1 :
    lm6LoAT1b_odBoxOk 1 ⟨17, 18, 8, 18, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_2 :
    lm6LoAT1b_odBoxOk 1 ⟨18, 19, 8, 18, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_3 :
    lm6LoAT1b_odBoxOk 1 ⟨19, 20, 8, 18, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_4 :
    lm6LoAT1b_odBoxOk 1 ⟨20, 21, 8, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_5 :
    lm6LoAT1b_odBoxOk 1 ⟨21, 22, 8, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_6 :
    lm6LoAT1b_odBoxOk 1 ⟨22, 23, 8, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_7 :
    lm6LoAT1b_odBoxOk 1 ⟨23, 24, 8, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_8 :
    lm6LoAT1b_odBoxOk 1 ⟨24, 25, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_9 :
    lm6LoAT1b_odBoxOk 1 ⟨25, 26, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_10 :
    lm6LoAT1b_odBoxOk 1 ⟨26, 27, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_11 :
    lm6LoAT1b_odBoxOk 1 ⟨27, 29, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_12 :
    lm6LoAT1b_odBoxOk 1 ⟨29, 31, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_13 :
    lm6LoAT1b_odBoxOk 1 ⟨31, 33, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_14 :
    lm6LoAT1b_odBoxOk 1 ⟨33, 35, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_15 :
    lm6LoAT1b_odBoxOk 1 ⟨35, 37, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_16 :
    lm6LoAT1b_odBoxOk 1 ⟨37, 41, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_17 :
    lm6LoAT1b_odBoxOk 1 ⟨41, 45, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_18 :
    lm6LoAT1b_odBoxOk 1 ⟨45, 49, 8, 15, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_19 :
    lm6LoAT1b_odBoxOk 1 ⟨49, 53, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_20 :
    lm6LoAT1b_odBoxOk 1 ⟨53, 57, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_21 :
    lm6LoAT1b_odBoxOk 1 ⟨57, 65, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_22 :
    lm6LoAT1b_odBoxOk 1 ⟨65, 73, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_23 :
    lm6LoAT1b_odBoxOk 1 ⟨73, 81, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_24 :
    lm6LoAT1b_odBoxOk 1 ⟨81, 89, 8, 10, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_25 :
    lm6LoAT1b_odBoxOk 1 ⟨89, 105, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_26 :
    lm6LoAT1b_odBoxOk 1 ⟨105, 121, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_27 :
    lm6LoAT1b_odBoxOk 1 ⟨121, 137, 8, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od1_28 :
    lm6LoAT1b_odBoxOk 1 ⟨137, 160, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoAT1b_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAT1b_pPos lm6LoAT1b_pNeg
      lm6LoAT1b_pPosCol lm6LoAT1b_pNegCol 1029 1034 1350 1400 2000 1
      20 1 2 1 lm6LoAT1b_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od1_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAT1b_od2_0 :
    lm6LoAT1b_odBoxOk 2 ⟨48, 49, 16, 17, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od2_1 :
    lm6LoAT1b_odBoxOk 2 ⟨49, 50, 16, 17, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od2_2 :
    lm6LoAT1b_odBoxOk 2 ⟨25, 26, 8, 17, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od2_3 :
    lm6LoAT1b_odBoxOk 2 ⟨26, 27, 8, 17, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od2_4 :
    lm6LoAT1b_odBoxOk 2 ⟨27, 28, 8, 17, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od2_5 :
    lm6LoAT1b_odBoxOk 2 ⟨28, 29, 8, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od2_6 :
    lm6LoAT1b_odBoxOk 2 ⟨29, 31, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od2_7 :
    lm6LoAT1b_odBoxOk 2 ⟨31, 33, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od2_8 :
    lm6LoAT1b_odBoxOk 2 ⟨33, 35, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od2_9 :
    lm6LoAT1b_odBoxOk 2 ⟨35, 37, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od2_10 :
    lm6LoAT1b_odBoxOk 2 ⟨37, 39, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od2_11 :
    lm6LoAT1b_odBoxOk 2 ⟨39, 41, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od2_12 :
    lm6LoAT1b_odBoxOk 2 ⟨41, 43, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od2_13 :
    lm6LoAT1b_odBoxOk 2 ⟨43, 47, 8, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od2_14 :
    lm6LoAT1b_odBoxOk 2 ⟨47, 51, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od2_15 :
    lm6LoAT1b_odBoxOk 2 ⟨51, 55, 8, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od2_16 :
    lm6LoAT1b_odBoxOk 2 ⟨55, 59, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od2_17 :
    lm6LoAT1b_odBoxOk 2 ⟨59, 67, 8, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od2_18 :
    lm6LoAT1b_odBoxOk 2 ⟨67, 75, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od2_19 :
    lm6LoAT1b_odBoxOk 2 ⟨75, 83, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od2_20 :
    lm6LoAT1b_odBoxOk 2 ⟨83, 91, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od2_21 :
    lm6LoAT1b_odBoxOk 2 ⟨91, 99, 8, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od2_22 :
    lm6LoAT1b_odBoxOk 2 ⟨99, 115, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od2_23 :
    lm6LoAT1b_odBoxOk 2 ⟨115, 131, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od2_24 :
    lm6LoAT1b_odBoxOk 2 ⟨262, 291, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od2_25 :
    lm6LoAT1b_odBoxOk 2 ⟨291, 320, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoAT1b_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAT1b_pPos lm6LoAT1b_pNeg
      lm6LoAT1b_pPosCol lm6LoAT1b_pNegCol 1029 1034 1350 1400 2000 2
      20 1 3 1 lm6LoAT1b_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od2_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAT1b_od3_0 :
    lm6LoAT1b_odBoxOk 3 ⟨32, 33, 8, 16, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od3_1 :
    lm6LoAT1b_odBoxOk 3 ⟨33, 34, 8, 16, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od3_2 :
    lm6LoAT1b_odBoxOk 3 ⟨34, 35, 8, 16, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od3_3 :
    lm6LoAT1b_odBoxOk 3 ⟨35, 37, 8, 16, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od3_4 :
    lm6LoAT1b_odBoxOk 3 ⟨37, 39, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od3_5 :
    lm6LoAT1b_odBoxOk 3 ⟨39, 41, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od3_6 :
    lm6LoAT1b_odBoxOk 3 ⟨41, 43, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od3_7 :
    lm6LoAT1b_odBoxOk 3 ⟨43, 47, 8, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od3_8 :
    lm6LoAT1b_odBoxOk 3 ⟨47, 51, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od3_9 :
    lm6LoAT1b_odBoxOk 3 ⟨51, 55, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od3_10 :
    lm6LoAT1b_odBoxOk 3 ⟨55, 59, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od3_11 :
    lm6LoAT1b_odBoxOk 3 ⟨59, 67, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od3_12 :
    lm6LoAT1b_odBoxOk 3 ⟨67, 75, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od3_13 :
    lm6LoAT1b_odBoxOk 3 ⟨75, 83, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od3_14 :
    lm6LoAT1b_odBoxOk 3 ⟨83, 91, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od3_15 :
    lm6LoAT1b_odBoxOk 3 ⟨91, 107, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od3_16 :
    lm6LoAT1b_odBoxOk 3 ⟨107, 123, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od3_17 :
    lm6LoAT1b_odBoxOk 3 ⟨123, 139, 8, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od3_18 :
    lm6LoAT1b_odBoxOk 3 ⟨139, 160, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoAT1b_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAT1b_pPos lm6LoAT1b_pNeg
      lm6LoAT1b_pPosCol lm6LoAT1b_pNegCol 1029 1034 1350 1400 2000 3
      20 1 4 1 lm6LoAT1b_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od3_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAT1b_od4_0 :
    lm6LoAT1b_odBoxOk 4 ⟨40, 41, 8, 15, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od4_1 :
    lm6LoAT1b_odBoxOk 4 ⟨41, 42, 8, 15, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od4_2 :
    lm6LoAT1b_odBoxOk 4 ⟨42, 43, 8, 15, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od4_3 :
    lm6LoAT1b_odBoxOk 4 ⟨43, 45, 8, 15, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od4_4 :
    lm6LoAT1b_odBoxOk 4 ⟨45, 47, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od4_5 :
    lm6LoAT1b_odBoxOk 4 ⟨47, 49, 8, 15, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od4_6 :
    lm6LoAT1b_odBoxOk 4 ⟨49, 53, 8, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od4_7 :
    lm6LoAT1b_odBoxOk 4 ⟨53, 57, 8, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od4_8 :
    lm6LoAT1b_odBoxOk 4 ⟨57, 61, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od4_9 :
    lm6LoAT1b_odBoxOk 4 ⟨61, 65, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od4_10 :
    lm6LoAT1b_odBoxOk 4 ⟨65, 73, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od4_11 :
    lm6LoAT1b_odBoxOk 4 ⟨73, 81, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od4_12 :
    lm6LoAT1b_odBoxOk 4 ⟨81, 89, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od4_13 :
    lm6LoAT1b_odBoxOk 4 ⟨89, 97, 8, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od4_14 :
    lm6LoAT1b_odBoxOk 4 ⟨97, 113, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od4_15 :
    lm6LoAT1b_odBoxOk 4 ⟨113, 129, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od4_16 :
    lm6LoAT1b_odBoxOk 4 ⟨258, 289, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od4_17 :
    lm6LoAT1b_odBoxOk 4 ⟨289, 320, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoAT1b_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAT1b_pPos lm6LoAT1b_pNeg
      lm6LoAT1b_pPosCol lm6LoAT1b_pNegCol 1029 1034 1350 1400 2000 4
      20 1 5 1 lm6LoAT1b_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od4_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAT1b_od5_0 :
    lm6LoAT1b_odBoxOk 5 ⟨24, 25, 4, 14, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od5_1 :
    lm6LoAT1b_odBoxOk 5 ⟨25, 26, 4, 14, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od5_2 :
    lm6LoAT1b_odBoxOk 5 ⟨26, 27, 4, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od5_3 :
    lm6LoAT1b_odBoxOk 5 ⟨27, 29, 4, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od5_4 :
    lm6LoAT1b_odBoxOk 5 ⟨29, 31, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od5_5 :
    lm6LoAT1b_odBoxOk 5 ⟨31, 33, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od5_6 :
    lm6LoAT1b_odBoxOk 5 ⟨33, 37, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od5_7 :
    lm6LoAT1b_odBoxOk 5 ⟨37, 41, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od5_8 :
    lm6LoAT1b_odBoxOk 5 ⟨41, 45, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od5_9 :
    lm6LoAT1b_odBoxOk 5 ⟨45, 49, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od5_10 :
    lm6LoAT1b_odBoxOk 5 ⟨49, 57, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od5_11 :
    lm6LoAT1b_odBoxOk 5 ⟨57, 65, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od5_12 :
    lm6LoAT1b_odBoxOk 5 ⟨130, 145, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAT1b_od5_13 :
    lm6LoAT1b_odBoxOk 5 ⟨145, 160, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoAT1b_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoAT1b_pPos lm6LoAT1b_pNeg
      lm6LoAT1b_pPosCol lm6LoAT1b_pNegCol 1029 1034 1350 1400 2000 5
      20 1 6 1 lm6LoAT1b_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAT1b_od5_13 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
