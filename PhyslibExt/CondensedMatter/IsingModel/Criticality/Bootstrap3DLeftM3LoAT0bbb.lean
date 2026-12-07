/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAT0bbbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAT0bbbEven

/-!
# Mixed Odd Continuum (Final) for `[0.5060, 0.5090] x [0.6906, 0.7000]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..18]` for `lm3LoAT0bbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoAT0bbb_od0_0 :
    lm3LoAT0bbb_odBoxOk 0 ⟨12, 13, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od0_1 :
    lm3LoAT0bbb_odBoxOk 0 ⟨13, 14, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od0_2 :
    lm3LoAT0bbb_odBoxOk 0 ⟨14, 15, 4, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od0_3 :
    lm3LoAT0bbb_odBoxOk 0 ⟨15, 16, 4, 17, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od0_4 :
    lm3LoAT0bbb_odBoxOk 0 ⟨16, 17, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od0_5 :
    lm3LoAT0bbb_odBoxOk 0 ⟨17, 18, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od0_6 :
    lm3LoAT0bbb_odBoxOk 0 ⟨18, 19, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od0_7 :
    lm3LoAT0bbb_odBoxOk 0 ⟨19, 20, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od0_8 :
    lm3LoAT0bbb_odBoxOk 0 ⟨20, 21, 4, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od0_9 :
    lm3LoAT0bbb_odBoxOk 0 ⟨21, 23, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od0_10 :
    lm3LoAT0bbb_odBoxOk 0 ⟨23, 25, 4, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od0_11 :
    lm3LoAT0bbb_odBoxOk 0 ⟨25, 27, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od0_12 :
    lm3LoAT0bbb_odBoxOk 0 ⟨27, 29, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od0_13 :
    lm3LoAT0bbb_odBoxOk 0 ⟨29, 33, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od0_14 :
    lm3LoAT0bbb_odBoxOk 0 ⟨33, 37, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od0_15 :
    lm3LoAT0bbb_odBoxOk 0 ⟨37, 41, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od0_16 :
    lm3LoAT0bbb_odBoxOk 0 ⟨41, 45, 4, 10, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od0_17 :
    lm3LoAT0bbb_odBoxOk 0 ⟨45, 49, 4, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od0_18 :
    lm3LoAT0bbb_odBoxOk 0 ⟨49, 57, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od0_19 :
    lm3LoAT0bbb_odBoxOk 0 ⟨57, 65, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od0_20 :
    lm3LoAT0bbb_odBoxOk 0 ⟨130, 145, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od0_21 :
    lm3LoAT0bbb_odBoxOk 0 ⟨145, 160, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bbb_pPos lm3LoAT0bbb_pNeg
      lm3LoAT0bbb_pPosCol lm3LoAT0bbb_pNegCol 4048 4072 5525 5600 8000 0
      20 1 3 1 lm3LoAT0bbb_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od0_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bbb_od1_0 :
    lm3LoAT0bbb_odBoxOk 1 ⟨16, 17, 8, 18, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_1 :
    lm3LoAT0bbb_odBoxOk 1 ⟨17, 18, 8, 18, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_2 :
    lm3LoAT0bbb_odBoxOk 1 ⟨18, 19, 8, 18, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_3 :
    lm3LoAT0bbb_odBoxOk 1 ⟨19, 20, 8, 18, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_4 :
    lm3LoAT0bbb_odBoxOk 1 ⟨20, 21, 8, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_5 :
    lm3LoAT0bbb_odBoxOk 1 ⟨21, 22, 8, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_6 :
    lm3LoAT0bbb_odBoxOk 1 ⟨22, 23, 8, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_7 :
    lm3LoAT0bbb_odBoxOk 1 ⟨23, 24, 8, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_8 :
    lm3LoAT0bbb_odBoxOk 1 ⟨24, 25, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_9 :
    lm3LoAT0bbb_odBoxOk 1 ⟨25, 26, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_10 :
    lm3LoAT0bbb_odBoxOk 1 ⟨13, 14, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_11 :
    lm3LoAT0bbb_odBoxOk 1 ⟨14, 15, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_12 :
    lm3LoAT0bbb_odBoxOk 1 ⟨15, 16, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_13 :
    lm3LoAT0bbb_odBoxOk 1 ⟨16, 17, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_14 :
    lm3LoAT0bbb_odBoxOk 1 ⟨17, 18, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_15 :
    lm3LoAT0bbb_odBoxOk 1 ⟨18, 19, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_16 :
    lm3LoAT0bbb_odBoxOk 1 ⟨19, 21, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_17 :
    lm3LoAT0bbb_odBoxOk 1 ⟨21, 23, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_18 :
    lm3LoAT0bbb_odBoxOk 1 ⟨23, 25, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_19 :
    lm3LoAT0bbb_odBoxOk 1 ⟨25, 27, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_20 :
    lm3LoAT0bbb_odBoxOk 1 ⟨27, 31, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_21 :
    lm3LoAT0bbb_odBoxOk 1 ⟨31, 35, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_22 :
    lm3LoAT0bbb_odBoxOk 1 ⟨35, 39, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_23 :
    lm3LoAT0bbb_odBoxOk 1 ⟨39, 43, 4, 11, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_24 :
    lm3LoAT0bbb_odBoxOk 1 ⟨43, 47, 4, 10, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_25 :
    lm3LoAT0bbb_odBoxOk 1 ⟨47, 55, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_26 :
    lm3LoAT0bbb_odBoxOk 1 ⟨55, 63, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_27 :
    lm3LoAT0bbb_odBoxOk 1 ⟨63, 71, 4, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_28 :
    lm3LoAT0bbb_odBoxOk 1 ⟨71, 80, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bbb_pPos lm3LoAT0bbb_pNeg
      lm3LoAT0bbb_pPosCol lm3LoAT0bbb_pNegCol 4048 4072 5525 5600 8000 1
      20 1 2 1 lm3LoAT0bbb_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od1_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bbb_od2_0 :
    lm3LoAT0bbb_odBoxOk 2 ⟨48, 49, 16, 17, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od2_1 :
    lm3LoAT0bbb_odBoxOk 2 ⟨49, 50, 16, 17, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od2_2 :
    lm3LoAT0bbb_odBoxOk 2 ⟨25, 26, 8, 17, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od2_3 :
    lm3LoAT0bbb_odBoxOk 2 ⟨26, 27, 8, 17, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od2_4 :
    lm3LoAT0bbb_odBoxOk 2 ⟨27, 29, 8, 17, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od2_5 :
    lm3LoAT0bbb_odBoxOk 2 ⟨29, 31, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od2_6 :
    lm3LoAT0bbb_odBoxOk 2 ⟨31, 33, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od2_7 :
    lm3LoAT0bbb_odBoxOk 2 ⟨33, 35, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od2_8 :
    lm3LoAT0bbb_odBoxOk 2 ⟨35, 37, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od2_9 :
    lm3LoAT0bbb_odBoxOk 2 ⟨37, 39, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od2_10 :
    lm3LoAT0bbb_odBoxOk 2 ⟨39, 41, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od2_11 :
    lm3LoAT0bbb_odBoxOk 2 ⟨41, 43, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od2_12 :
    lm3LoAT0bbb_odBoxOk 2 ⟨43, 47, 8, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od2_13 :
    lm3LoAT0bbb_odBoxOk 2 ⟨47, 51, 8, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od2_14 :
    lm3LoAT0bbb_odBoxOk 2 ⟨51, 55, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od2_15 :
    lm3LoAT0bbb_odBoxOk 2 ⟨55, 59, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od2_16 :
    lm3LoAT0bbb_odBoxOk 2 ⟨59, 67, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od2_17 :
    lm3LoAT0bbb_odBoxOk 2 ⟨67, 75, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od2_18 :
    lm3LoAT0bbb_odBoxOk 2 ⟨75, 83, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od2_19 :
    lm3LoAT0bbb_odBoxOk 2 ⟨83, 91, 8, 10, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od2_20 :
    lm3LoAT0bbb_odBoxOk 2 ⟨91, 99, 8, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od2_21 :
    lm3LoAT0bbb_odBoxOk 2 ⟨99, 115, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od2_22 :
    lm3LoAT0bbb_odBoxOk 2 ⟨115, 131, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od2_23 :
    lm3LoAT0bbb_odBoxOk 2 ⟨262, 291, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od2_24 :
    lm3LoAT0bbb_odBoxOk 2 ⟨291, 320, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bbb_pPos lm3LoAT0bbb_pNeg
      lm3LoAT0bbb_pPosCol lm3LoAT0bbb_pNegCol 4048 4072 5525 5600 8000 2
      20 1 3 1 lm3LoAT0bbb_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od2_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bbb_od3_0 :
    lm3LoAT0bbb_odBoxOk 3 ⟨32, 33, 8, 16, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od3_1 :
    lm3LoAT0bbb_odBoxOk 3 ⟨33, 34, 8, 16, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od3_2 :
    lm3LoAT0bbb_odBoxOk 3 ⟨34, 35, 8, 16, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od3_3 :
    lm3LoAT0bbb_odBoxOk 3 ⟨35, 37, 8, 16, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od3_4 :
    lm3LoAT0bbb_odBoxOk 3 ⟨37, 39, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od3_5 :
    lm3LoAT0bbb_odBoxOk 3 ⟨39, 41, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od3_6 :
    lm3LoAT0bbb_odBoxOk 3 ⟨41, 43, 8, 15, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od3_7 :
    lm3LoAT0bbb_odBoxOk 3 ⟨43, 47, 8, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od3_8 :
    lm3LoAT0bbb_odBoxOk 3 ⟨47, 51, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od3_9 :
    lm3LoAT0bbb_odBoxOk 3 ⟨51, 55, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od3_10 :
    lm3LoAT0bbb_odBoxOk 3 ⟨55, 59, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od3_11 :
    lm3LoAT0bbb_odBoxOk 3 ⟨59, 67, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od3_12 :
    lm3LoAT0bbb_odBoxOk 3 ⟨67, 75, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od3_13 :
    lm3LoAT0bbb_odBoxOk 3 ⟨75, 83, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od3_14 :
    lm3LoAT0bbb_odBoxOk 3 ⟨83, 91, 8, 10, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od3_15 :
    lm3LoAT0bbb_odBoxOk 3 ⟨91, 107, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od3_16 :
    lm3LoAT0bbb_odBoxOk 3 ⟨107, 123, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od3_17 :
    lm3LoAT0bbb_odBoxOk 3 ⟨123, 139, 8, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od3_18 :
    lm3LoAT0bbb_odBoxOk 3 ⟨139, 160, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bbb_pPos lm3LoAT0bbb_pNeg
      lm3LoAT0bbb_pPosCol lm3LoAT0bbb_pNegCol 4048 4072 5525 5600 8000 3
      20 1 4 1 lm3LoAT0bbb_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od3_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bbb_od4_0 :
    lm3LoAT0bbb_odBoxOk 4 ⟨40, 41, 8, 15, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od4_1 :
    lm3LoAT0bbb_odBoxOk 4 ⟨41, 42, 8, 15, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od4_2 :
    lm3LoAT0bbb_odBoxOk 4 ⟨21, 22, 4, 15, 10, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od4_3 :
    lm3LoAT0bbb_odBoxOk 4 ⟨22, 23, 4, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od4_4 :
    lm3LoAT0bbb_odBoxOk 4 ⟨23, 24, 4, 15, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od4_5 :
    lm3LoAT0bbb_odBoxOk 4 ⟨12, 13, 2, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od4_6 :
    lm3LoAT0bbb_odBoxOk 4 ⟨13, 14, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od4_7 :
    lm3LoAT0bbb_odBoxOk 4 ⟨14, 15, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od4_8 :
    lm3LoAT0bbb_odBoxOk 4 ⟨15, 16, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od4_9 :
    lm3LoAT0bbb_odBoxOk 4 ⟨8, 9, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od4_10 :
    lm3LoAT0bbb_odBoxOk 4 ⟨9, 10, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od4_11 :
    lm3LoAT0bbb_odBoxOk 4 ⟨10, 11, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od4_12 :
    lm3LoAT0bbb_odBoxOk 4 ⟨11, 12, 1, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od4_13 :
    lm3LoAT0bbb_odBoxOk 4 ⟨12, 14, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od4_14 :
    lm3LoAT0bbb_odBoxOk 4 ⟨14, 16, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od4_15 :
    lm3LoAT0bbb_odBoxOk 4 ⟨16, 18, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od4_16 :
    lm3LoAT0bbb_odBoxOk 4 ⟨18, 20, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bbb_pPos lm3LoAT0bbb_pNeg
      lm3LoAT0bbb_pPosCol lm3LoAT0bbb_pNegCol 4048 4072 5525 5600 8000 4
      20 1 5 1 lm3LoAT0bbb_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od4_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bbb_od5_0 :
    lm3LoAT0bbb_odBoxOk 5 ⟨24, 25, 4, 14, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od5_1 :
    lm3LoAT0bbb_odBoxOk 5 ⟨25, 26, 4, 14, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od5_2 :
    lm3LoAT0bbb_odBoxOk 5 ⟨26, 27, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od5_3 :
    lm3LoAT0bbb_odBoxOk 5 ⟨27, 29, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od5_4 :
    lm3LoAT0bbb_odBoxOk 5 ⟨29, 31, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od5_5 :
    lm3LoAT0bbb_odBoxOk 5 ⟨31, 33, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od5_6 :
    lm3LoAT0bbb_odBoxOk 5 ⟨33, 37, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od5_7 :
    lm3LoAT0bbb_odBoxOk 5 ⟨37, 41, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od5_8 :
    lm3LoAT0bbb_odBoxOk 5 ⟨41, 45, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od5_9 :
    lm3LoAT0bbb_odBoxOk 5 ⟨45, 49, 4, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od5_10 :
    lm3LoAT0bbb_odBoxOk 5 ⟨49, 57, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od5_11 :
    lm3LoAT0bbb_odBoxOk 5 ⟨57, 65, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od5_12 :
    lm3LoAT0bbb_odBoxOk 5 ⟨130, 145, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od5_13 :
    lm3LoAT0bbb_odBoxOk 5 ⟨145, 160, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bbb_pPos lm3LoAT0bbb_pNeg
      lm3LoAT0bbb_pPosCol lm3LoAT0bbb_pNegCol 4048 4072 5525 5600 8000 5
      20 1 6 1 lm3LoAT0bbb_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od5_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bbb_od6_0 :
    lm3LoAT0bbb_odBoxOk 6 ⟨28, 29, 4, 13, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od6_1 :
    lm3LoAT0bbb_odBoxOk 6 ⟨29, 31, 4, 13, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od6_2 :
    lm3LoAT0bbb_odBoxOk 6 ⟨31, 33, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od6_3 :
    lm3LoAT0bbb_odBoxOk 6 ⟨33, 35, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od6_4 :
    lm3LoAT0bbb_odBoxOk 6 ⟨35, 39, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od6_5 :
    lm3LoAT0bbb_odBoxOk 6 ⟨39, 43, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od6_6 :
    lm3LoAT0bbb_odBoxOk 6 ⟨43, 47, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od6_7 :
    lm3LoAT0bbb_odBoxOk 6 ⟨47, 51, 4, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od6_8 :
    lm3LoAT0bbb_odBoxOk 6 ⟨51, 59, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od6_9 :
    lm3LoAT0bbb_odBoxOk 6 ⟨59, 67, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od6_10 :
    lm3LoAT0bbb_odBoxOk 6 ⟨134, 147, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od6_11 :
    lm3LoAT0bbb_odBoxOk 6 ⟨147, 160, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bbb_pPos lm3LoAT0bbb_pNeg
      lm3LoAT0bbb_pPosCol lm3LoAT0bbb_pNegCol 4048 4072 5525 5600 8000 6
      20 1 7 1 lm3LoAT0bbb_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od6_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bbb_od7_0 :
    lm3LoAT0bbb_odBoxOk 7 ⟨16, 17, 2, 12, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od7_1 :
    lm3LoAT0bbb_odBoxOk 7 ⟨17, 18, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od7_2 :
    lm3LoAT0bbb_odBoxOk 7 ⟨18, 19, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od7_3 :
    lm3LoAT0bbb_odBoxOk 7 ⟨19, 21, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od7_4 :
    lm3LoAT0bbb_odBoxOk 7 ⟨21, 23, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od7_5 :
    lm3LoAT0bbb_odBoxOk 7 ⟨23, 25, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od7_6 :
    lm3LoAT0bbb_odBoxOk 7 ⟨25, 27, 2, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od7_7 :
    lm3LoAT0bbb_odBoxOk 7 ⟨27, 31, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od7_8 :
    lm3LoAT0bbb_odBoxOk 7 ⟨31, 35, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od7_9 :
    lm3LoAT0bbb_odBoxOk 7 ⟨35, 40, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bbb_pPos lm3LoAT0bbb_pNeg
      lm3LoAT0bbb_pPosCol lm3LoAT0bbb_pNegCol 4048 4072 5525 5600 8000 7
      20 1 8 1 lm3LoAT0bbb_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od7_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bbb_od8_0 :
    lm3LoAT0bbb_odBoxOk 8 ⟨18, 19, 2, 11, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od8_1 :
    lm3LoAT0bbb_odBoxOk 8 ⟨19, 20, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od8_2 :
    lm3LoAT0bbb_odBoxOk 8 ⟨20, 21, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od8_3 :
    lm3LoAT0bbb_odBoxOk 8 ⟨21, 23, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od8_4 :
    lm3LoAT0bbb_odBoxOk 8 ⟨23, 25, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od8_5 :
    lm3LoAT0bbb_odBoxOk 8 ⟨25, 27, 2, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od8_6 :
    lm3LoAT0bbb_odBoxOk 8 ⟨27, 31, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od8_7 :
    lm3LoAT0bbb_odBoxOk 8 ⟨31, 35, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od8_8 :
    lm3LoAT0bbb_odBoxOk 8 ⟨35, 40, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bbb_pPos lm3LoAT0bbb_pNeg
      lm3LoAT0bbb_pPosCol lm3LoAT0bbb_pNegCol 4048 4072 5525 5600 8000 8
      20 1 9 1 lm3LoAT0bbb_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od8_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bbb_od9_0 :
    lm3LoAT0bbb_odBoxOk 9 ⟨20, 21, 2, 10, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od9_1 :
    lm3LoAT0bbb_odBoxOk 9 ⟨21, 22, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od9_2 :
    lm3LoAT0bbb_odBoxOk 9 ⟨11, 12, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od9_3 :
    lm3LoAT0bbb_odBoxOk 9 ⟨12, 13, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od9_4 :
    lm3LoAT0bbb_odBoxOk 9 ⟨13, 14, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od9_5 :
    lm3LoAT0bbb_odBoxOk 9 ⟨14, 16, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od9_6 :
    lm3LoAT0bbb_odBoxOk 9 ⟨16, 18, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od9_7 :
    lm3LoAT0bbb_odBoxOk 9 ⟨18, 20, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bbb_pPos lm3LoAT0bbb_pNeg
      lm3LoAT0bbb_pPosCol lm3LoAT0bbb_pNegCol 4048 4072 5525 5600 8000 9
      20 1 10 1 lm3LoAT0bbb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od9_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bbb_od10_0 :
    lm3LoAT0bbb_odBoxOk 10 ⟨22, 23, 2, 9, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od10_1 :
    lm3LoAT0bbb_odBoxOk 10 ⟨23, 24, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od10_2 :
    lm3LoAT0bbb_odBoxOk 10 ⟨12, 13, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od10_3 :
    lm3LoAT0bbb_odBoxOk 10 ⟨13, 14, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od10_4 :
    lm3LoAT0bbb_odBoxOk 10 ⟨14, 15, 1, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od10_5 :
    lm3LoAT0bbb_odBoxOk 10 ⟨15, 17, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od10_6 :
    lm3LoAT0bbb_odBoxOk 10 ⟨17, 20, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bbb_pPos lm3LoAT0bbb_pNeg
      lm3LoAT0bbb_pPosCol lm3LoAT0bbb_pNegCol 4048 4072 5525 5600 8000 10
      20 1 11 1 lm3LoAT0bbb_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od10_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bbb_od11_0 :
    lm3LoAT0bbb_odBoxOk 11 ⟨24, 25, 2, 8, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od11_1 :
    lm3LoAT0bbb_odBoxOk 11 ⟨25, 26, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od11_2 :
    lm3LoAT0bbb_odBoxOk 11 ⟨13, 14, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od11_3 :
    lm3LoAT0bbb_odBoxOk 11 ⟨14, 15, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od11_4 :
    lm3LoAT0bbb_odBoxOk 11 ⟨15, 17, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od11_5 :
    lm3LoAT0bbb_odBoxOk 11 ⟨34, 37, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od11_6 :
    lm3LoAT0bbb_odBoxOk 11 ⟨37, 40, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bbb_pPos lm3LoAT0bbb_pNeg
      lm3LoAT0bbb_pPosCol lm3LoAT0bbb_pNegCol 4048 4072 5525 5600 8000 11
      20 1 12 1 lm3LoAT0bbb_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od11_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bbb_od12_0 :
    lm3LoAT0bbb_odBoxOk 12 ⟨26, 27, 2, 7, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od12_1 :
    lm3LoAT0bbb_odBoxOk 12 ⟨27, 28, 2, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od12_2 :
    lm3LoAT0bbb_odBoxOk 12 ⟨14, 15, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od12_3 :
    lm3LoAT0bbb_odBoxOk 12 ⟨15, 16, 1, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od12_4 :
    lm3LoAT0bbb_odBoxOk 12 ⟨16, 18, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od12_5 :
    lm3LoAT0bbb_odBoxOk 12 ⟨18, 20, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bbb_pPos lm3LoAT0bbb_pNeg
      lm3LoAT0bbb_pPosCol lm3LoAT0bbb_pNegCol 4048 4072 5525 5600 8000 12
      20 1 13 1 lm3LoAT0bbb_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od12_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bbb_od13_0 :
    lm3LoAT0bbb_odBoxOk 13 ⟨28, 29, 2, 6, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od13_1 :
    lm3LoAT0bbb_odBoxOk 13 ⟨29, 30, 2, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od13_2 :
    lm3LoAT0bbb_odBoxOk 13 ⟨15, 16, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od13_3 :
    lm3LoAT0bbb_odBoxOk 13 ⟨16, 17, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od13_4 :
    lm3LoAT0bbb_odBoxOk 13 ⟨17, 19, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od13_5 :
    lm3LoAT0bbb_odBoxOk 13 ⟨19, 20, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od13_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bbb_pPos lm3LoAT0bbb_pNeg
      lm3LoAT0bbb_pPosCol lm3LoAT0bbb_pNegCol 4048 4072 5525 5600 8000 13
      20 1 14 1 lm3LoAT0bbb_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od13_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bbb_od14_0 :
    lm3LoAT0bbb_odBoxOk 14 ⟨30, 31, 2, 5, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od14_1 :
    lm3LoAT0bbb_odBoxOk 14 ⟨31, 32, 2, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od14_2 :
    lm3LoAT0bbb_odBoxOk 14 ⟨16, 17, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od14_3 :
    lm3LoAT0bbb_odBoxOk 14 ⟨17, 19, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od14_4 :
    lm3LoAT0bbb_odBoxOk 14 ⟨19, 20, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od14_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bbb_pPos lm3LoAT0bbb_pNeg
      lm3LoAT0bbb_pPosCol lm3LoAT0bbb_pNegCol 4048 4072 5525 5600 8000 14
      20 1 15 1 lm3LoAT0bbb_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od14_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bbb_od15_0 :
    lm3LoAT0bbb_odBoxOk 15 ⟨32, 33, 2, 4, 3, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od15_1 :
    lm3LoAT0bbb_odBoxOk 15 ⟨33, 34, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od15_2 :
    lm3LoAT0bbb_odBoxOk 15 ⟨17, 18, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od15_3 :
    lm3LoAT0bbb_odBoxOk 15 ⟨18, 20, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od15_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bbb_pPos lm3LoAT0bbb_pNeg
      lm3LoAT0bbb_pPosCol lm3LoAT0bbb_pNegCol 4048 4072 5525 5600 8000 15
      20 1 16 1 lm3LoAT0bbb_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od15_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bbb_od16_0 :
    lm3LoAT0bbb_odBoxOk 16 ⟨34, 35, 2, 3, 3, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od16_1 :
    lm3LoAT0bbb_odBoxOk 16 ⟨35, 36, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od16_2 :
    lm3LoAT0bbb_odBoxOk 16 ⟨18, 19, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od16_3 :
    lm3LoAT0bbb_odBoxOk 16 ⟨19, 20, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od16_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bbb_pPos lm3LoAT0bbb_pNeg
      lm3LoAT0bbb_pPosCol lm3LoAT0bbb_pNegCol 4048 4072 5525 5600 8000 16
      20 1 17 1 lm3LoAT0bbb_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od16_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bbb_od17_0 :
    lm3LoAT0bbb_odBoxOk 17 ⟨36, 37, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od17_1 :
    lm3LoAT0bbb_odBoxOk 17 ⟨37, 38, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od17_2 :
    lm3LoAT0bbb_odBoxOk 17 ⟨19, 20, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od17_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bbb_pPos lm3LoAT0bbb_pNeg
      lm3LoAT0bbb_pPosCol lm3LoAT0bbb_pNegCol 4048 4072 5525 5600 8000 17
      20 1 18 1 lm3LoAT0bbb_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od17_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bbb_od18_0 :
    lm3LoAT0bbb_odBoxOk 18 ⟨38, 39, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od18_1 :
    lm3LoAT0bbb_odBoxOk 18 ⟨39, 40, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT0bbb_od18_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bbb_pPos lm3LoAT0bbb_pNeg
      lm3LoAT0bbb_pPosCol lm3LoAT0bbb_pNegCol 4048 4072 5525 5600 8000 18
      20 1 19 1 lm3LoAT0bbb_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT0bbb_od18_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT0bbb_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      lm3LoAT0bbb_pPos lm3LoAT0bbb_pNeg
      lm3LoAT0bbb_pPosCol lm3LoAT0bbb_pNegCol 4048 4072 5525 5600 8000
      20 1 lm3LoAT0bbb_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm3LoAT0bbb_od0_ok
  | 1 => exact lm3LoAT0bbb_od1_ok
  | 2 => exact lm3LoAT0bbb_od2_ok
  | 3 => exact lm3LoAT0bbb_od3_ok
  | 4 => exact lm3LoAT0bbb_od4_ok
  | 5 => exact lm3LoAT0bbb_od5_ok
  | 6 => exact lm3LoAT0bbb_od6_ok
  | 7 => exact lm3LoAT0bbb_od7_ok
  | 8 => exact lm3LoAT0bbb_od8_ok
  | 9 => exact lm3LoAT0bbb_od9_ok
  | 10 => exact lm3LoAT0bbb_od10_ok
  | 11 => exact lm3LoAT0bbb_od11_ok
  | 12 => exact lm3LoAT0bbb_od12_ok
  | 13 => exact lm3LoAT0bbb_od13_ok
  | 14 => exact lm3LoAT0bbb_od14_ok
  | 15 => exact lm3LoAT0bbb_od15_ok
  | 16 => exact lm3LoAT0bbb_od16_ok
  | 17 => exact lm3LoAT0bbb_od17_ok
  | 18 => exact lm3LoAT0bbb_od18_ok
  | _ + 19 => simp [lm3LoAT0bbb_oddSpins] at hℓ

theorem lm3LoAT0bbb_excluded.{u, v} {ds de : ℝ}
    (hs0 : (4048 : ℝ) / 8000 ≤ ds) (hs1 : ds ≤ (4072 : ℝ) / 8000)
    (he0 : (5525 : ℝ) / 8000 ≤ de) (he1 : de ≤ (5600 : ℝ) / 8000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  lm3LoAT0bbb_excluded_of_cont lm3LoAT0bbb_even_ok lm3LoAT0bbb_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
