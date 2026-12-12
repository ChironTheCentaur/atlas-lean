/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbabaCore

/-!
# Mixed Odd Chunk 10 for `[0.517,0.51735]x[1.31925,1.32]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [11..18]` for `b3b_09bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_09bbaba_od11_0 :
    b3b_09bbaba_odBoxOk 11
      ⟨48, 49, 4, 36, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_1 :
    b3b_09bbaba_odBoxOk 11
      ⟨49, 50, 4, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_2 :
    b3b_09bbaba_odBoxOk 11
      ⟨50, 51, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_3 :
    b3b_09bbaba_odBoxOk 11
      ⟨51, 52, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_4 :
    b3b_09bbaba_odBoxOk 11
      ⟨52, 53, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_5 :
    b3b_09bbaba_odBoxOk 11
      ⟨53, 54, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_6 :
    b3b_09bbaba_odBoxOk 11
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_7 :
    b3b_09bbaba_odBoxOk 11
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_8 :
    b3b_09bbaba_odBoxOk 11
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_9 :
    b3b_09bbaba_odBoxOk 11
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_10 :
    b3b_09bbaba_odBoxOk 11
      ⟨58, 59, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_11 :
    b3b_09bbaba_odBoxOk 11
      ⟨59, 61, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_12 :
    b3b_09bbaba_odBoxOk 11
      ⟨61, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_13 :
    b3b_09bbaba_odBoxOk 11
      ⟨63, 65, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_14 :
    b3b_09bbaba_odBoxOk 11
      ⟨65, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_15 :
    b3b_09bbaba_odBoxOk 11
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_16 :
    b3b_09bbaba_odBoxOk 11
      ⟨69, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_17 :
    b3b_09bbaba_odBoxOk 11
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_18 :
    b3b_09bbaba_odBoxOk 11
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_19 :
    b3b_09bbaba_odBoxOk 11
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_20 :
    b3b_09bbaba_odBoxOk 11
      ⟨77, 81, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_21 :
    b3b_09bbaba_odBoxOk 11
      ⟨81, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_22 :
    b3b_09bbaba_odBoxOk 11
      ⟨85, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_23 :
    b3b_09bbaba_odBoxOk 11
      ⟨89, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_24 :
    b3b_09bbaba_odBoxOk 11
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_25 :
    b3b_09bbaba_odBoxOk 11
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_26 :
    b3b_09bbaba_odBoxOk 11
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_27 :
    b3b_09bbaba_odBoxOk 11
      ⟨105, 109, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_28 :
    b3b_09bbaba_odBoxOk 11
      ⟨109, 113, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_29 :
    b3b_09bbaba_odBoxOk 11
      ⟨113, 121, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_30 :
    b3b_09bbaba_odBoxOk 11
      ⟨121, 129, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_31 :
    b3b_09bbaba_odBoxOk 11
      ⟨129, 137, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_32 :
    b3b_09bbaba_odBoxOk 11
      ⟨137, 145, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_33 :
    b3b_09bbaba_odBoxOk 11
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_34 :
    b3b_09bbaba_odBoxOk 11
      ⟨153, 161, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_35 :
    b3b_09bbaba_odBoxOk 11
      ⟨161, 169, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_36 :
    b3b_09bbaba_odBoxOk 11
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od11_37 :
    b3b_09bbaba_odBoxOk 11
      ⟨177, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem b3b_09bbaba_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 11
      48 1 12 1 b3b_09bbaba_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od11_37 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3b_09bbaba_od12_0 :
    b3b_09bbaba_odBoxOk 12
      ⟨52, 53, 4, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_1 :
    b3b_09bbaba_odBoxOk 12
      ⟨53, 54, 4, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_2 :
    b3b_09bbaba_odBoxOk 12
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_3 :
    b3b_09bbaba_odBoxOk 12
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_4 :
    b3b_09bbaba_odBoxOk 12
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_5 :
    b3b_09bbaba_odBoxOk 12
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_6 :
    b3b_09bbaba_odBoxOk 12
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_7 :
    b3b_09bbaba_odBoxOk 12
      ⟨59, 60, 4, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_8 :
    b3b_09bbaba_odBoxOk 12
      ⟨30, 31, 2, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_9 :
    b3b_09bbaba_odBoxOk 12
      ⟨31, 32, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_10 :
    b3b_09bbaba_odBoxOk 12
      ⟨32, 33, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_11 :
    b3b_09bbaba_odBoxOk 12
      ⟨33, 34, 2, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_12 :
    b3b_09bbaba_odBoxOk 12
      ⟨34, 35, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_13 :
    b3b_09bbaba_odBoxOk 12
      ⟨35, 36, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_14 :
    b3b_09bbaba_odBoxOk 12
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_15 :
    b3b_09bbaba_odBoxOk 12
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_16 :
    b3b_09bbaba_odBoxOk 12
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_17 :
    b3b_09bbaba_odBoxOk 12
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_18 :
    b3b_09bbaba_odBoxOk 12
      ⟨20, 21, 1, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_19 :
    b3b_09bbaba_odBoxOk 12
      ⟨21, 22, 1, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_20 :
    b3b_09bbaba_odBoxOk 12
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_21 :
    b3b_09bbaba_odBoxOk 12
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_22 :
    b3b_09bbaba_odBoxOk 12
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_23 :
    b3b_09bbaba_odBoxOk 12
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_24 :
    b3b_09bbaba_odBoxOk 12
      ⟨26, 27, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_25 :
    b3b_09bbaba_odBoxOk 12
      ⟨27, 28, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_26 :
    b3b_09bbaba_odBoxOk 12
      ⟨28, 30, 1, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_27 :
    b3b_09bbaba_odBoxOk 12
      ⟨30, 32, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_28 :
    b3b_09bbaba_odBoxOk 12
      ⟨32, 34, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_29 :
    b3b_09bbaba_odBoxOk 12
      ⟨34, 36, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_30 :
    b3b_09bbaba_odBoxOk 12
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_31 :
    b3b_09bbaba_odBoxOk 12
      ⟨38, 40, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_32 :
    b3b_09bbaba_odBoxOk 12
      ⟨40, 42, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_33 :
    b3b_09bbaba_odBoxOk 12
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od12_34 :
    b3b_09bbaba_odBoxOk 12
      ⟨44, 48, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem b3b_09bbaba_od12_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 12
      48 1 13 1 b3b_09bbaba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od12_34 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3b_09bbaba_od13_0 :
    b3b_09bbaba_odBoxOk 13
      ⟨56, 57, 4, 34, 8, 3, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_1 :
    b3b_09bbaba_odBoxOk 13
      ⟨57, 59, 4, 34, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_2 :
    b3b_09bbaba_odBoxOk 13
      ⟨59, 60, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_3 :
    b3b_09bbaba_odBoxOk 13
      ⟨30, 31, 2, 33, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_4 :
    b3b_09bbaba_odBoxOk 13
      ⟨31, 32, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_5 :
    b3b_09bbaba_odBoxOk 13
      ⟨32, 33, 2, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_6 :
    b3b_09bbaba_odBoxOk 13
      ⟨33, 34, 2, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_7 :
    b3b_09bbaba_odBoxOk 13
      ⟨34, 35, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_8 :
    b3b_09bbaba_odBoxOk 13
      ⟨35, 36, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_9 :
    b3b_09bbaba_odBoxOk 13
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_10 :
    b3b_09bbaba_odBoxOk 13
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_11 :
    b3b_09bbaba_odBoxOk 13
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_12 :
    b3b_09bbaba_odBoxOk 13
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_13 :
    b3b_09bbaba_odBoxOk 13
      ⟨20, 21, 1, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_14 :
    b3b_09bbaba_odBoxOk 13
      ⟨21, 22, 1, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_15 :
    b3b_09bbaba_odBoxOk 13
      ⟨22, 23, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_16 :
    b3b_09bbaba_odBoxOk 13
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_17 :
    b3b_09bbaba_odBoxOk 13
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_18 :
    b3b_09bbaba_odBoxOk 13
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_19 :
    b3b_09bbaba_odBoxOk 13
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_20 :
    b3b_09bbaba_odBoxOk 13
      ⟨27, 28, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_21 :
    b3b_09bbaba_odBoxOk 13
      ⟨28, 29, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_22 :
    b3b_09bbaba_odBoxOk 13
      ⟨29, 31, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_23 :
    b3b_09bbaba_odBoxOk 13
      ⟨31, 33, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_24 :
    b3b_09bbaba_odBoxOk 13
      ⟨33, 35, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_25 :
    b3b_09bbaba_odBoxOk 13
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_26 :
    b3b_09bbaba_odBoxOk 13
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_27 :
    b3b_09bbaba_odBoxOk 13
      ⟨39, 41, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_28 :
    b3b_09bbaba_odBoxOk 13
      ⟨41, 43, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_29 :
    b3b_09bbaba_odBoxOk 13
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od13_30 :
    b3b_09bbaba_odBoxOk 13
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b3b_09bbaba_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 13
      48 1 14 1 b3b_09bbaba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od13_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3b_09bbaba_od14_0 :
    b3b_09bbaba_odBoxOk 14
      ⟨60, 61, 4, 33, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_1 :
    b3b_09bbaba_odBoxOk 14
      ⟨61, 63, 4, 33, 10, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_2 :
    b3b_09bbaba_odBoxOk 14
      ⟨63, 65, 4, 33, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_3 :
    b3b_09bbaba_odBoxOk 14
      ⟨65, 67, 4, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_4 :
    b3b_09bbaba_odBoxOk 14
      ⟨67, 69, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_5 :
    b3b_09bbaba_odBoxOk 14
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_6 :
    b3b_09bbaba_odBoxOk 14
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_7 :
    b3b_09bbaba_odBoxOk 14
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_8 :
    b3b_09bbaba_odBoxOk 14
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_9 :
    b3b_09bbaba_odBoxOk 14
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_10 :
    b3b_09bbaba_odBoxOk 14
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_11 :
    b3b_09bbaba_odBoxOk 14
      ⟨81, 85, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_12 :
    b3b_09bbaba_odBoxOk 14
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_13 :
    b3b_09bbaba_odBoxOk 14
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_14 :
    b3b_09bbaba_odBoxOk 14
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_15 :
    b3b_09bbaba_odBoxOk 14
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_16 :
    b3b_09bbaba_odBoxOk 14
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_17 :
    b3b_09bbaba_odBoxOk 14
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_18 :
    b3b_09bbaba_odBoxOk 14
      ⟨109, 113, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_19 :
    b3b_09bbaba_odBoxOk 14
      ⟨113, 117, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_20 :
    b3b_09bbaba_odBoxOk 14
      ⟨117, 125, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_21 :
    b3b_09bbaba_odBoxOk 14
      ⟨125, 133, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_22 :
    b3b_09bbaba_odBoxOk 14
      ⟨133, 141, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_23 :
    b3b_09bbaba_odBoxOk 14
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_24 :
    b3b_09bbaba_odBoxOk 14
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_25 :
    b3b_09bbaba_odBoxOk 14
      ⟨157, 165, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_26 :
    b3b_09bbaba_odBoxOk 14
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_27 :
    b3b_09bbaba_odBoxOk 14
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od14_28 :
    b3b_09bbaba_odBoxOk 14
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b3b_09bbaba_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 14
      48 1 15 1 b3b_09bbaba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od14_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3b_09bbaba_od15_0 :
    b3b_09bbaba_odBoxOk 15
      ⟨32, 33, 2, 32, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_1 :
    b3b_09bbaba_odBoxOk 15
      ⟨66, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_2 :
    b3b_09bbaba_odBoxOk 15
      ⟨67, 69, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_3 :
    b3b_09bbaba_odBoxOk 15
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_4 :
    b3b_09bbaba_odBoxOk 15
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_5 :
    b3b_09bbaba_odBoxOk 15
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_6 :
    b3b_09bbaba_odBoxOk 15
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_7 :
    b3b_09bbaba_odBoxOk 15
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_8 :
    b3b_09bbaba_odBoxOk 15
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_9 :
    b3b_09bbaba_odBoxOk 15
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_10 :
    b3b_09bbaba_odBoxOk 15
      ⟨83, 87, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_11 :
    b3b_09bbaba_odBoxOk 15
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_12 :
    b3b_09bbaba_odBoxOk 15
      ⟨91, 95, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_13 :
    b3b_09bbaba_odBoxOk 15
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_14 :
    b3b_09bbaba_odBoxOk 15
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_15 :
    b3b_09bbaba_odBoxOk 15
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_16 :
    b3b_09bbaba_odBoxOk 15
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_17 :
    b3b_09bbaba_odBoxOk 15
      ⟨111, 115, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_18 :
    b3b_09bbaba_odBoxOk 15
      ⟨115, 123, 4, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_19 :
    b3b_09bbaba_odBoxOk 15
      ⟨123, 131, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_20 :
    b3b_09bbaba_odBoxOk 15
      ⟨131, 139, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_21 :
    b3b_09bbaba_odBoxOk 15
      ⟨139, 147, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_22 :
    b3b_09bbaba_odBoxOk 15
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_23 :
    b3b_09bbaba_odBoxOk 15
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_24 :
    b3b_09bbaba_odBoxOk 15
      ⟨163, 171, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_25 :
    b3b_09bbaba_odBoxOk 15
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od15_26 :
    b3b_09bbaba_odBoxOk 15
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem b3b_09bbaba_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 15
      48 1 16 1 b3b_09bbaba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od15_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3b_09bbaba_od16_0 :
    b3b_09bbaba_odBoxOk 16
      ⟨34, 35, 2, 31, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od16_1 :
    b3b_09bbaba_odBoxOk 16
      ⟨70, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od16_2 :
    b3b_09bbaba_odBoxOk 16
      ⟨71, 73, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od16_3 :
    b3b_09bbaba_odBoxOk 16
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od16_4 :
    b3b_09bbaba_odBoxOk 16
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od16_5 :
    b3b_09bbaba_odBoxOk 16
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od16_6 :
    b3b_09bbaba_odBoxOk 16
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od16_7 :
    b3b_09bbaba_odBoxOk 16
      ⟨81, 85, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od16_8 :
    b3b_09bbaba_odBoxOk 16
      ⟨85, 89, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od16_9 :
    b3b_09bbaba_odBoxOk 16
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od16_10 :
    b3b_09bbaba_odBoxOk 16
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od16_11 :
    b3b_09bbaba_odBoxOk 16
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od16_12 :
    b3b_09bbaba_odBoxOk 16
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od16_13 :
    b3b_09bbaba_odBoxOk 16
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od16_14 :
    b3b_09bbaba_odBoxOk 16
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od16_15 :
    b3b_09bbaba_odBoxOk 16
      ⟨113, 117, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od16_16 :
    b3b_09bbaba_odBoxOk 16
      ⟨117, 125, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od16_17 :
    b3b_09bbaba_odBoxOk 16
      ⟨125, 133, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od16_18 :
    b3b_09bbaba_odBoxOk 16
      ⟨133, 141, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od16_19 :
    b3b_09bbaba_odBoxOk 16
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od16_20 :
    b3b_09bbaba_odBoxOk 16
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od16_21 :
    b3b_09bbaba_odBoxOk 16
      ⟨157, 165, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od16_22 :
    b3b_09bbaba_odBoxOk 16
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od16_23 :
    b3b_09bbaba_odBoxOk 16
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od16_24 :
    b3b_09bbaba_odBoxOk 16
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b3b_09bbaba_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 16
      48 1 17 1 b3b_09bbaba_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od16_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3b_09bbaba_od17_0 :
    b3b_09bbaba_odBoxOk 17
      ⟨36, 37, 2, 30, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od17_1 :
    b3b_09bbaba_odBoxOk 17
      ⟨37, 38, 2, 30, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od17_2 :
    b3b_09bbaba_odBoxOk 17
      ⟨38, 39, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od17_3 :
    b3b_09bbaba_odBoxOk 17
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od17_4 :
    b3b_09bbaba_odBoxOk 17
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od17_5 :
    b3b_09bbaba_odBoxOk 17
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od17_6 :
    b3b_09bbaba_odBoxOk 17
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od17_7 :
    b3b_09bbaba_odBoxOk 17
      ⟨43, 45, 2, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od17_8 :
    b3b_09bbaba_odBoxOk 17
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od17_9 :
    b3b_09bbaba_odBoxOk 17
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od17_10 :
    b3b_09bbaba_odBoxOk 17
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od17_11 :
    b3b_09bbaba_odBoxOk 17
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od17_12 :
    b3b_09bbaba_odBoxOk 17
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od17_13 :
    b3b_09bbaba_odBoxOk 17
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od17_14 :
    b3b_09bbaba_odBoxOk 17
      ⟨57, 59, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od17_15 :
    b3b_09bbaba_odBoxOk 17
      ⟨59, 63, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od17_16 :
    b3b_09bbaba_odBoxOk 17
      ⟨63, 67, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od17_17 :
    b3b_09bbaba_odBoxOk 17
      ⟨67, 71, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od17_18 :
    b3b_09bbaba_odBoxOk 17
      ⟨71, 75, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od17_19 :
    b3b_09bbaba_odBoxOk 17
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od17_20 :
    b3b_09bbaba_odBoxOk 17
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od17_21 :
    b3b_09bbaba_odBoxOk 17
      ⟨83, 87, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od17_22 :
    b3b_09bbaba_odBoxOk 17
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od17_23 :
    b3b_09bbaba_odBoxOk 17
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b3b_09bbaba_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 17
      48 1 18 1 b3b_09bbaba_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od17_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od17_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3b_09bbaba_od18_0 :
    b3b_09bbaba_odBoxOk 18
      ⟨38, 39, 2, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od18_1 :
    b3b_09bbaba_odBoxOk 18
      ⟨39, 40, 2, 29, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od18_2 :
    b3b_09bbaba_odBoxOk 18
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od18_3 :
    b3b_09bbaba_odBoxOk 18
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od18_4 :
    b3b_09bbaba_odBoxOk 18
      ⟨21, 22, 1, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od18_5 :
    b3b_09bbaba_odBoxOk 18
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od18_6 :
    b3b_09bbaba_odBoxOk 18
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od18_7 :
    b3b_09bbaba_odBoxOk 18
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od18_8 :
    b3b_09bbaba_odBoxOk 18
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od18_9 :
    b3b_09bbaba_odBoxOk 18
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od18_10 :
    b3b_09bbaba_odBoxOk 18
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od18_11 :
    b3b_09bbaba_odBoxOk 18
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od18_12 :
    b3b_09bbaba_odBoxOk 18
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od18_13 :
    b3b_09bbaba_odBoxOk 18
      ⟨30, 32, 1, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od18_14 :
    b3b_09bbaba_odBoxOk 18
      ⟨32, 34, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od18_15 :
    b3b_09bbaba_odBoxOk 18
      ⟨34, 36, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od18_16 :
    b3b_09bbaba_odBoxOk 18
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od18_17 :
    b3b_09bbaba_odBoxOk 18
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od18_18 :
    b3b_09bbaba_odBoxOk 18
      ⟨40, 42, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od18_19 :
    b3b_09bbaba_odBoxOk 18
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od18_20 :
    b3b_09bbaba_odBoxOk 18
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbaba_od18_21 :
    b3b_09bbaba_odBoxOk 18
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b3b_09bbaba_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbaba_pPos b3b_09bbaba_pNeg b3b_09bbaba_pPosCol b3b_09bbaba_pNegCol
      10340 10347 26385 26400 20000 18
      48 1 19 1 b3b_09bbaba_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbaba_od18_21 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
