/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Core

/-!
# Single Spin Chunk 19 for `[0.5030, 0.5035] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [40..40]` for `ltS20` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS20_sp40_0 :
    ltS20_boxOk 40 ⟨656, 657, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_1 :
    ltS20_boxOk 40 ⟨657, 658, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_2 :
    ltS20_boxOk 40 ⟨658, 659, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_3 :
    ltS20_boxOk 40 ⟨659, 660, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_4 :
    ltS20_boxOk 40 ⟨660, 661, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_5 :
    ltS20_boxOk 40 ⟨661, 662, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_6 :
    ltS20_boxOk 40 ⟨662, 663, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_7 :
    ltS20_boxOk 40 ⟨663, 664, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_8 :
    ltS20_boxOk 40 ⟨664, 665, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_9 :
    ltS20_boxOk 40 ⟨665, 666, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_10 :
    ltS20_boxOk 40 ⟨666, 667, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_11 :
    ltS20_boxOk 40 ⟨667, 668, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_12 :
    ltS20_boxOk 40 ⟨668, 669, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_13 :
    ltS20_boxOk 40 ⟨669, 670, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_14 :
    ltS20_boxOk 40 ⟨670, 671, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_15 :
    ltS20_boxOk 40 ⟨671, 672, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_16 :
    ltS20_boxOk 40 ⟨672, 673, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_17 :
    ltS20_boxOk 40 ⟨673, 674, 16, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_18 :
    ltS20_boxOk 40 ⟨337, 338, 8, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_19 :
    ltS20_boxOk 40 ⟨338, 339, 8, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_20 :
    ltS20_boxOk 40 ⟨339, 340, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_21 :
    ltS20_boxOk 40 ⟨340, 341, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_22 :
    ltS20_boxOk 40 ⟨341, 342, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_23 :
    ltS20_boxOk 40 ⟨342, 343, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_24 :
    ltS20_boxOk 40 ⟨343, 344, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_25 :
    ltS20_boxOk 40 ⟨344, 345, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_26 :
    ltS20_boxOk 40 ⟨345, 346, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_27 :
    ltS20_boxOk 40 ⟨346, 347, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_28 :
    ltS20_boxOk 40 ⟨347, 348, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_29 :
    ltS20_boxOk 40 ⟨348, 349, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_30 :
    ltS20_boxOk 40 ⟨349, 350, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_31 :
    ltS20_boxOk 40 ⟨350, 351, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_32 :
    ltS20_boxOk 40 ⟨351, 352, 8, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_33 :
    ltS20_boxOk 40 ⟨352, 353, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_34 :
    ltS20_boxOk 40 ⟨353, 354, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_35 :
    ltS20_boxOk 40 ⟨354, 355, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_36 :
    ltS20_boxOk 40 ⟨355, 356, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_37 :
    ltS20_boxOk 40 ⟨356, 357, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_38 :
    ltS20_boxOk 40 ⟨357, 358, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_39 :
    ltS20_boxOk 40 ⟨358, 359, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_40 :
    ltS20_boxOk 40 ⟨359, 360, 8, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_41 :
    ltS20_boxOk 40 ⟨360, 361, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_42 :
    ltS20_boxOk 40 ⟨361, 362, 8, 6, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_43 :
    ltS20_boxOk 40 ⟨181, 182, 4, 6, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_44 :
    ltS20_boxOk 40 ⟨182, 183, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_45 :
    ltS20_boxOk 40 ⟨183, 184, 4, 6, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_46 :
    ltS20_boxOk 40 ⟨184, 185, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_47 :
    ltS20_boxOk 40 ⟨185, 186, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_48 :
    ltS20_boxOk 40 ⟨186, 187, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_49 :
    ltS20_boxOk 40 ⟨187, 188, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_50 :
    ltS20_boxOk 40 ⟨188, 189, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_51 :
    ltS20_boxOk 40 ⟨189, 190, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_52 :
    ltS20_boxOk 40 ⟨190, 191, 4, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_53 :
    ltS20_boxOk 40 ⟨191, 192, 4, 5, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_54 :
    ltS20_boxOk 40 ⟨192, 193, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_55 :
    ltS20_boxOk 40 ⟨193, 194, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_56 :
    ltS20_boxOk 40 ⟨194, 195, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_57 :
    ltS20_boxOk 40 ⟨195, 196, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_58 :
    ltS20_boxOk 40 ⟨196, 197, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_59 :
    ltS20_boxOk 40 ⟨197, 198, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_60 :
    ltS20_boxOk 40 ⟨198, 199, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_61 :
    ltS20_boxOk 40 ⟨199, 200, 4, 4, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_62 :
    ltS20_boxOk 40 ⟨200, 201, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_63 :
    ltS20_boxOk 40 ⟨201, 202, 4, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_64 :
    ltS20_boxOk 40 ⟨101, 102, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_65 :
    ltS20_boxOk 40 ⟨102, 103, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_66 :
    ltS20_boxOk 40 ⟨103, 104, 2, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_67 :
    ltS20_boxOk 40 ⟨104, 105, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_68 :
    ltS20_boxOk 40 ⟨105, 106, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_69 :
    ltS20_boxOk 40 ⟨106, 107, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_70 :
    ltS20_boxOk 40 ⟨107, 108, 2, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_71 :
    ltS20_boxOk 40 ⟨108, 109, 2, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_72 :
    ltS20_boxOk 40 ⟨109, 110, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_73 :
    ltS20_boxOk 40 ⟨110, 111, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp40_74 :
    ltS20_boxOk 40 ⟨111, 112, 2, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS20_sp40_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      40 56 1 41 1 ltS20_sp40_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_59 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp40_74 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
