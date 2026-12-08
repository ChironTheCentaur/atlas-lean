/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1baa1aCore

/-!
# Single Spin Chunk 8 for `[0.5016875, 0.50178125] x [1.09, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [20..26]` for `ltS1baa1a` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1baa1a_sp20_0 :
    ltS1baa1a_boxOk 20 ⟨336, 337, 16, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_1 :
    ltS1baa1a_boxOk 20 ⟨337, 338, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_2 :
    ltS1baa1a_boxOk 20 ⟨338, 339, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_3 :
    ltS1baa1a_boxOk 20 ⟨339, 340, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_4 :
    ltS1baa1a_boxOk 20 ⟨340, 341, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_5 :
    ltS1baa1a_boxOk 20 ⟨341, 342, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_6 :
    ltS1baa1a_boxOk 20 ⟨342, 343, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_7 :
    ltS1baa1a_boxOk 20 ⟨343, 344, 16, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_8 :
    ltS1baa1a_boxOk 20 ⟨172, 173, 8, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_9 :
    ltS1baa1a_boxOk 20 ⟨173, 174, 8, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_10 :
    ltS1baa1a_boxOk 20 ⟨174, 175, 8, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_11 :
    ltS1baa1a_boxOk 20 ⟨175, 176, 8, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_12 :
    ltS1baa1a_boxOk 20 ⟨176, 177, 8, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_13 :
    ltS1baa1a_boxOk 20 ⟨177, 178, 8, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_14 :
    ltS1baa1a_boxOk 20 ⟨178, 179, 8, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_15 :
    ltS1baa1a_boxOk 20 ⟨179, 180, 8, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_16 :
    ltS1baa1a_boxOk 20 ⟨180, 181, 8, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_17 :
    ltS1baa1a_boxOk 20 ⟨181, 182, 8, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_18 :
    ltS1baa1a_boxOk 20 ⟨91, 92, 4, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_19 :
    ltS1baa1a_boxOk 20 ⟨92, 93, 4, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_20 :
    ltS1baa1a_boxOk 20 ⟨93, 94, 4, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_21 :
    ltS1baa1a_boxOk 20 ⟨94, 95, 4, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_22 :
    ltS1baa1a_boxOk 20 ⟨95, 96, 4, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_23 :
    ltS1baa1a_boxOk 20 ⟨96, 97, 4, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_24 :
    ltS1baa1a_boxOk 20 ⟨97, 98, 4, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_25 :
    ltS1baa1a_boxOk 20 ⟨98, 99, 4, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_26 :
    ltS1baa1a_boxOk 20 ⟨99, 100, 4, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_27 :
    ltS1baa1a_boxOk 20 ⟨100, 101, 4, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_28 :
    ltS1baa1a_boxOk 20 ⟨101, 102, 4, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_29 :
    ltS1baa1a_boxOk 20 ⟨51, 52, 2, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_30 :
    ltS1baa1a_boxOk 20 ⟨52, 53, 2, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_31 :
    ltS1baa1a_boxOk 20 ⟨53, 54, 2, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_32 :
    ltS1baa1a_boxOk 20 ⟨54, 55, 2, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_33 :
    ltS1baa1a_boxOk 20 ⟨55, 56, 2, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_34 :
    ltS1baa1a_boxOk 20 ⟨56, 57, 2, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_35 :
    ltS1baa1a_boxOk 20 ⟨57, 58, 2, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_36 :
    ltS1baa1a_boxOk 20 ⟨58, 59, 2, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_37 :
    ltS1baa1a_boxOk 20 ⟨59, 60, 2, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_38 :
    ltS1baa1a_boxOk 20 ⟨60, 61, 2, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_39 :
    ltS1baa1a_boxOk 20 ⟨61, 62, 2, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_40 :
    ltS1baa1a_boxOk 20 ⟨31, 32, 1, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_41 :
    ltS1baa1a_boxOk 20 ⟨32, 33, 1, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_42 :
    ltS1baa1a_boxOk 20 ⟨33, 34, 1, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_43 :
    ltS1baa1a_boxOk 20 ⟨34, 35, 1, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_44 :
    ltS1baa1a_boxOk 20 ⟨35, 36, 1, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_45 :
    ltS1baa1a_boxOk 20 ⟨36, 37, 1, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_46 :
    ltS1baa1a_boxOk 20 ⟨37, 38, 1, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_47 :
    ltS1baa1a_boxOk 20 ⟨38, 39, 1, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_48 :
    ltS1baa1a_boxOk 20 ⟨39, 40, 1, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_49 :
    ltS1baa1a_boxOk 20 ⟨40, 41, 1, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_50 :
    ltS1baa1a_boxOk 20 ⟨41, 42, 1, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_51 :
    ltS1baa1a_boxOk 20 ⟨42, 44, 1, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_52 :
    ltS1baa1a_boxOk 20 ⟨44, 46, 1, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_53 :
    ltS1baa1a_boxOk 20 ⟨46, 48, 1, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_54 :
    ltS1baa1a_boxOk 20 ⟨48, 50, 1, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_55 :
    ltS1baa1a_boxOk 20 ⟨50, 52, 1, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_56 :
    ltS1baa1a_boxOk 20 ⟨52, 54, 1, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_57 :
    ltS1baa1a_boxOk 20 ⟨54, 56, 1, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_58 :
    ltS1baa1a_boxOk 20 ⟨56, 58, 1, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_59 :
    ltS1baa1a_boxOk 20 ⟨58, 60, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_60 :
    ltS1baa1a_boxOk 20 ⟨60, 62, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_61 :
    ltS1baa1a_boxOk 20 ⟨62, 66, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp20_62 :
    ltS1baa1a_boxOk 20 ⟨66, 70, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS1baa1a_sp20_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      20 70 1 21 1 ltS1baa1a_sp20_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp20_62 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1a_sp22_0 :
    ltS1baa1a_boxOk 22 ⟨368, 369, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_1 :
    ltS1baa1a_boxOk 22 ⟨369, 370, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_2 :
    ltS1baa1a_boxOk 22 ⟨370, 371, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_3 :
    ltS1baa1a_boxOk 22 ⟨371, 372, 16, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_4 :
    ltS1baa1a_boxOk 22 ⟨372, 373, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_5 :
    ltS1baa1a_boxOk 22 ⟨373, 374, 16, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_6 :
    ltS1baa1a_boxOk 22 ⟨187, 188, 8, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_7 :
    ltS1baa1a_boxOk 22 ⟨188, 189, 8, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_8 :
    ltS1baa1a_boxOk 22 ⟨189, 190, 8, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_9 :
    ltS1baa1a_boxOk 22 ⟨190, 191, 8, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_10 :
    ltS1baa1a_boxOk 22 ⟨191, 192, 8, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_11 :
    ltS1baa1a_boxOk 22 ⟨192, 193, 8, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_12 :
    ltS1baa1a_boxOk 22 ⟨193, 194, 8, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_13 :
    ltS1baa1a_boxOk 22 ⟨194, 195, 8, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_14 :
    ltS1baa1a_boxOk 22 ⟨195, 196, 8, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_15 :
    ltS1baa1a_boxOk 22 ⟨98, 99, 4, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_16 :
    ltS1baa1a_boxOk 22 ⟨99, 100, 4, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_17 :
    ltS1baa1a_boxOk 22 ⟨100, 101, 4, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_18 :
    ltS1baa1a_boxOk 22 ⟨101, 102, 4, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_19 :
    ltS1baa1a_boxOk 22 ⟨102, 103, 4, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_20 :
    ltS1baa1a_boxOk 22 ⟨103, 104, 4, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_21 :
    ltS1baa1a_boxOk 22 ⟨104, 105, 4, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_22 :
    ltS1baa1a_boxOk 22 ⟨105, 106, 4, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_23 :
    ltS1baa1a_boxOk 22 ⟨106, 107, 4, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_24 :
    ltS1baa1a_boxOk 22 ⟨107, 108, 4, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_25 :
    ltS1baa1a_boxOk 22 ⟨108, 109, 4, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_26 :
    ltS1baa1a_boxOk 22 ⟨109, 111, 4, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_27 :
    ltS1baa1a_boxOk 22 ⟨111, 113, 4, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_28 :
    ltS1baa1a_boxOk 22 ⟨113, 115, 4, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_29 :
    ltS1baa1a_boxOk 22 ⟨115, 117, 4, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_30 :
    ltS1baa1a_boxOk 22 ⟨117, 119, 4, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_31 :
    ltS1baa1a_boxOk 22 ⟨119, 121, 4, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_32 :
    ltS1baa1a_boxOk 22 ⟨121, 123, 4, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_33 :
    ltS1baa1a_boxOk 22 ⟨123, 125, 4, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_34 :
    ltS1baa1a_boxOk 22 ⟨125, 127, 4, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_35 :
    ltS1baa1a_boxOk 22 ⟨127, 129, 4, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_36 :
    ltS1baa1a_boxOk 22 ⟨129, 131, 4, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_37 :
    ltS1baa1a_boxOk 22 ⟨131, 135, 4, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_38 :
    ltS1baa1a_boxOk 22 ⟨135, 139, 4, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_39 :
    ltS1baa1a_boxOk 22 ⟨139, 143, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_40 :
    ltS1baa1a_boxOk 22 ⟨143, 147, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_41 :
    ltS1baa1a_boxOk 22 ⟨147, 151, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_42 :
    ltS1baa1a_boxOk 22 ⟨151, 155, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_43 :
    ltS1baa1a_boxOk 22 ⟨155, 159, 4, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_44 :
    ltS1baa1a_boxOk 22 ⟨159, 163, 4, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_45 :
    ltS1baa1a_boxOk 22 ⟨163, 167, 4, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_46 :
    ltS1baa1a_boxOk 22 ⟨167, 171, 4, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_47 :
    ltS1baa1a_boxOk 22 ⟨171, 179, 4, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_48 :
    ltS1baa1a_boxOk 22 ⟨179, 187, 4, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_49 :
    ltS1baa1a_boxOk 22 ⟨187, 195, 4, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_50 :
    ltS1baa1a_boxOk 22 ⟨195, 203, 4, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_51 :
    ltS1baa1a_boxOk 22 ⟨203, 211, 4, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_52 :
    ltS1baa1a_boxOk 22 ⟨211, 219, 4, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_53 :
    ltS1baa1a_boxOk 22 ⟨219, 227, 4, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_54 :
    ltS1baa1a_boxOk 22 ⟨227, 235, 4, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_55 :
    ltS1baa1a_boxOk 22 ⟨235, 243, 4, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_56 :
    ltS1baa1a_boxOk 22 ⟨243, 251, 4, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_57 :
    ltS1baa1a_boxOk 22 ⟨251, 267, 4, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp22_58 :
    ltS1baa1a_boxOk 22 ⟨267, 280, 4, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS1baa1a_sp22_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      22 70 1 23 1 ltS1baa1a_sp22_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp22_58 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1a_sp24_0 :
    ltS1baa1a_boxOk 24 ⟨400, 401, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_1 :
    ltS1baa1a_boxOk 24 ⟨401, 402, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_2 :
    ltS1baa1a_boxOk 24 ⟨402, 403, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_3 :
    ltS1baa1a_boxOk 24 ⟨403, 405, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_4 :
    ltS1baa1a_boxOk 24 ⟨405, 407, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_5 :
    ltS1baa1a_boxOk 24 ⟨407, 409, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_6 :
    ltS1baa1a_boxOk 24 ⟨409, 411, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_7 :
    ltS1baa1a_boxOk 24 ⟨411, 413, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_8 :
    ltS1baa1a_boxOk 24 ⟨413, 415, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_9 :
    ltS1baa1a_boxOk 24 ⟨415, 417, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_10 :
    ltS1baa1a_boxOk 24 ⟨417, 419, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_11 :
    ltS1baa1a_boxOk 24 ⟨419, 421, 16, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_12 :
    ltS1baa1a_boxOk 24 ⟨421, 425, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_13 :
    ltS1baa1a_boxOk 24 ⟨425, 429, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_14 :
    ltS1baa1a_boxOk 24 ⟨429, 433, 16, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_15 :
    ltS1baa1a_boxOk 24 ⟨433, 437, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_16 :
    ltS1baa1a_boxOk 24 ⟨437, 441, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_17 :
    ltS1baa1a_boxOk 24 ⟨441, 445, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_18 :
    ltS1baa1a_boxOk 24 ⟨445, 449, 16, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_19 :
    ltS1baa1a_boxOk 24 ⟨449, 453, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_20 :
    ltS1baa1a_boxOk 24 ⟨453, 457, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_21 :
    ltS1baa1a_boxOk 24 ⟨457, 461, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_22 :
    ltS1baa1a_boxOk 24 ⟨461, 469, 16, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_23 :
    ltS1baa1a_boxOk 24 ⟨469, 477, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_24 :
    ltS1baa1a_boxOk 24 ⟨477, 485, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_25 :
    ltS1baa1a_boxOk 24 ⟨485, 493, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_26 :
    ltS1baa1a_boxOk 24 ⟨493, 501, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_27 :
    ltS1baa1a_boxOk 24 ⟨501, 509, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_28 :
    ltS1baa1a_boxOk 24 ⟨509, 517, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_29 :
    ltS1baa1a_boxOk 24 ⟨517, 525, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_30 :
    ltS1baa1a_boxOk 24 ⟨525, 533, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_31 :
    ltS1baa1a_boxOk 24 ⟨533, 541, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_32 :
    ltS1baa1a_boxOk 24 ⟨541, 557, 16, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_33 :
    ltS1baa1a_boxOk 24 ⟨557, 573, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_34 :
    ltS1baa1a_boxOk 24 ⟨573, 589, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_35 :
    ltS1baa1a_boxOk 24 ⟨589, 605, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_36 :
    ltS1baa1a_boxOk 24 ⟨605, 621, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_37 :
    ltS1baa1a_boxOk 24 ⟨621, 637, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_38 :
    ltS1baa1a_boxOk 24 ⟨637, 653, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_39 :
    ltS1baa1a_boxOk 24 ⟨653, 669, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_40 :
    ltS1baa1a_boxOk 24 ⟨669, 685, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_41 :
    ltS1baa1a_boxOk 24 ⟨685, 701, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_42 :
    ltS1baa1a_boxOk 24 ⟨701, 733, 16, 14, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_43 :
    ltS1baa1a_boxOk 24 ⟨733, 765, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_44 :
    ltS1baa1a_boxOk 24 ⟨765, 797, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_45 :
    ltS1baa1a_boxOk 24 ⟨797, 829, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_46 :
    ltS1baa1a_boxOk 24 ⟨829, 861, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_47 :
    ltS1baa1a_boxOk 24 ⟨861, 893, 16, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_48 :
    ltS1baa1a_boxOk 24 ⟨893, 925, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_49 :
    ltS1baa1a_boxOk 24 ⟨925, 957, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_50 :
    ltS1baa1a_boxOk 24 ⟨957, 989, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_51 :
    ltS1baa1a_boxOk 24 ⟨989, 1021, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_52 :
    ltS1baa1a_boxOk 24 ⟨1021, 1053, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_53 :
    ltS1baa1a_boxOk 24 ⟨1053, 1117, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp24_54 :
    ltS1baa1a_boxOk 24 ⟨1117, 1120, 16, 1, 0, 0⟩ = true := by
  decide +kernel
theorem ltS1baa1a_sp24_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      24 70 1 25 1 ltS1baa1a_sp24_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp24_54 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS1baa1a_sp26_0 :
    ltS1baa1a_boxOk 26 ⟨432, 433, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_1 :
    ltS1baa1a_boxOk 26 ⟨433, 434, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_2 :
    ltS1baa1a_boxOk 26 ⟨217, 218, 8, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_3 :
    ltS1baa1a_boxOk 26 ⟨218, 219, 8, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_4 :
    ltS1baa1a_boxOk 26 ⟨219, 220, 8, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_5 :
    ltS1baa1a_boxOk 26 ⟨220, 221, 8, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_6 :
    ltS1baa1a_boxOk 26 ⟨221, 222, 8, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_7 :
    ltS1baa1a_boxOk 26 ⟨222, 223, 8, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_8 :
    ltS1baa1a_boxOk 26 ⟨223, 224, 8, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_9 :
    ltS1baa1a_boxOk 26 ⟨224, 225, 8, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_10 :
    ltS1baa1a_boxOk 26 ⟨225, 227, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_11 :
    ltS1baa1a_boxOk 26 ⟨227, 229, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_12 :
    ltS1baa1a_boxOk 26 ⟨229, 231, 8, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_13 :
    ltS1baa1a_boxOk 26 ⟨231, 233, 8, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_14 :
    ltS1baa1a_boxOk 26 ⟨233, 235, 8, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_15 :
    ltS1baa1a_boxOk 26 ⟨235, 237, 8, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_16 :
    ltS1baa1a_boxOk 26 ⟨237, 239, 8, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_17 :
    ltS1baa1a_boxOk 26 ⟨239, 241, 8, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_18 :
    ltS1baa1a_boxOk 26 ⟨241, 243, 8, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_19 :
    ltS1baa1a_boxOk 26 ⟨243, 247, 8, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_20 :
    ltS1baa1a_boxOk 26 ⟨247, 251, 8, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_21 :
    ltS1baa1a_boxOk 26 ⟨251, 255, 8, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_22 :
    ltS1baa1a_boxOk 26 ⟨255, 259, 8, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_23 :
    ltS1baa1a_boxOk 26 ⟨259, 263, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_24 :
    ltS1baa1a_boxOk 26 ⟨263, 267, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_25 :
    ltS1baa1a_boxOk 26 ⟨267, 271, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_26 :
    ltS1baa1a_boxOk 26 ⟨271, 275, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_27 :
    ltS1baa1a_boxOk 26 ⟨275, 279, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_28 :
    ltS1baa1a_boxOk 26 ⟨279, 283, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_29 :
    ltS1baa1a_boxOk 26 ⟨283, 291, 8, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_30 :
    ltS1baa1a_boxOk 26 ⟨291, 299, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_31 :
    ltS1baa1a_boxOk 26 ⟨299, 307, 8, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_32 :
    ltS1baa1a_boxOk 26 ⟨307, 315, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_33 :
    ltS1baa1a_boxOk 26 ⟨315, 323, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_34 :
    ltS1baa1a_boxOk 26 ⟨323, 331, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_35 :
    ltS1baa1a_boxOk 26 ⟨331, 339, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_36 :
    ltS1baa1a_boxOk 26 ⟨339, 347, 8, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_37 :
    ltS1baa1a_boxOk 26 ⟨347, 355, 8, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_38 :
    ltS1baa1a_boxOk 26 ⟨355, 363, 8, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_39 :
    ltS1baa1a_boxOk 26 ⟨363, 379, 8, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_40 :
    ltS1baa1a_boxOk 26 ⟨379, 395, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_41 :
    ltS1baa1a_boxOk 26 ⟨395, 411, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_42 :
    ltS1baa1a_boxOk 26 ⟨411, 427, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_43 :
    ltS1baa1a_boxOk 26 ⟨427, 443, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_44 :
    ltS1baa1a_boxOk 26 ⟨443, 459, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_45 :
    ltS1baa1a_boxOk 26 ⟨459, 475, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_46 :
    ltS1baa1a_boxOk 26 ⟨475, 491, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_47 :
    ltS1baa1a_boxOk 26 ⟨491, 507, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_48 :
    ltS1baa1a_boxOk 26 ⟨507, 523, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_49 :
    ltS1baa1a_boxOk 26 ⟨523, 555, 8, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1baa1a_sp26_50 :
    ltS1baa1a_boxOk 26 ⟨555, 560, 8, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS1baa1a_sp26_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1baa1a_m11 ltS1baa1a_m11Col ltS1baa1a_hsI
      26 70 1 27 1 ltS1baa1a_sp26_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1baa1a_sp26_50 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
