/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS55Core

/-!
# Single Spin Chunk 8 for `[0.51450, 0.51485] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [20..26]` for `ltS55` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS55_sp20_0 :
    ltS55_boxOk 20 ⟨336, 337, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_1 :
    ltS55_boxOk 20 ⟨337, 338, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_2 :
    ltS55_boxOk 20 ⟨338, 339, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_3 :
    ltS55_boxOk 20 ⟨339, 341, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_4 :
    ltS55_boxOk 20 ⟨341, 343, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_5 :
    ltS55_boxOk 20 ⟨343, 345, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_6 :
    ltS55_boxOk 20 ⟨345, 347, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_7 :
    ltS55_boxOk 20 ⟨347, 349, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_8 :
    ltS55_boxOk 20 ⟨349, 351, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_9 :
    ltS55_boxOk 20 ⟨351, 353, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_10 :
    ltS55_boxOk 20 ⟨353, 355, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_11 :
    ltS55_boxOk 20 ⟨355, 357, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_12 :
    ltS55_boxOk 20 ⟨357, 359, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_13 :
    ltS55_boxOk 20 ⟨359, 361, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_14 :
    ltS55_boxOk 20 ⟨361, 363, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_15 :
    ltS55_boxOk 20 ⟨363, 367, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_16 :
    ltS55_boxOk 20 ⟨367, 371, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_17 :
    ltS55_boxOk 20 ⟨371, 375, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_18 :
    ltS55_boxOk 20 ⟨375, 379, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_19 :
    ltS55_boxOk 20 ⟨379, 383, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_20 :
    ltS55_boxOk 20 ⟨383, 387, 16, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_21 :
    ltS55_boxOk 20 ⟨387, 391, 16, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_22 :
    ltS55_boxOk 20 ⟨391, 395, 16, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_23 :
    ltS55_boxOk 20 ⟨395, 399, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_24 :
    ltS55_boxOk 20 ⟨399, 403, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_25 :
    ltS55_boxOk 20 ⟨403, 407, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_26 :
    ltS55_boxOk 20 ⟨407, 411, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_27 :
    ltS55_boxOk 20 ⟨411, 419, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_28 :
    ltS55_boxOk 20 ⟨419, 427, 16, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_29 :
    ltS55_boxOk 20 ⟨427, 435, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_30 :
    ltS55_boxOk 20 ⟨435, 443, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_31 :
    ltS55_boxOk 20 ⟨443, 451, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_32 :
    ltS55_boxOk 20 ⟨451, 459, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_33 :
    ltS55_boxOk 20 ⟨459, 467, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_34 :
    ltS55_boxOk 20 ⟨467, 475, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_35 :
    ltS55_boxOk 20 ⟨475, 483, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_36 :
    ltS55_boxOk 20 ⟨483, 491, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_37 :
    ltS55_boxOk 20 ⟨491, 499, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_38 :
    ltS55_boxOk 20 ⟨499, 515, 16, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_39 :
    ltS55_boxOk 20 ⟨515, 531, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_40 :
    ltS55_boxOk 20 ⟨531, 547, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_41 :
    ltS55_boxOk 20 ⟨547, 563, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_42 :
    ltS55_boxOk 20 ⟨563, 579, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_43 :
    ltS55_boxOk 20 ⟨579, 595, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_44 :
    ltS55_boxOk 20 ⟨595, 611, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_45 :
    ltS55_boxOk 20 ⟨611, 627, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_46 :
    ltS55_boxOk 20 ⟨627, 643, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_47 :
    ltS55_boxOk 20 ⟨643, 659, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_48 :
    ltS55_boxOk 20 ⟨659, 691, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_49 :
    ltS55_boxOk 20 ⟨691, 723, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_50 :
    ltS55_boxOk 20 ⟨723, 755, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_51 :
    ltS55_boxOk 20 ⟨755, 787, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_52 :
    ltS55_boxOk 20 ⟨787, 819, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_53 :
    ltS55_boxOk 20 ⟨819, 851, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_54 :
    ltS55_boxOk 20 ⟨851, 883, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_55 :
    ltS55_boxOk 20 ⟨883, 915, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp20_56 :
    ltS55_boxOk 20 ⟨915, 960, 16, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS55_sp20_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      20 60 1 21 1 ltS55_sp20_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp20_56 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS55_sp22_0 :
    ltS55_boxOk 22 ⟨184, 185, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_1 :
    ltS55_boxOk 22 ⟨185, 186, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_2 :
    ltS55_boxOk 22 ⟨186, 187, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_3 :
    ltS55_boxOk 22 ⟨187, 188, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_4 :
    ltS55_boxOk 22 ⟨188, 189, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_5 :
    ltS55_boxOk 22 ⟨189, 190, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_6 :
    ltS55_boxOk 22 ⟨190, 191, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_7 :
    ltS55_boxOk 22 ⟨191, 192, 8, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_8 :
    ltS55_boxOk 22 ⟨192, 193, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_9 :
    ltS55_boxOk 22 ⟨193, 194, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_10 :
    ltS55_boxOk 22 ⟨97, 98, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_11 :
    ltS55_boxOk 22 ⟨98, 99, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_12 :
    ltS55_boxOk 22 ⟨99, 100, 4, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_13 :
    ltS55_boxOk 22 ⟨100, 101, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_14 :
    ltS55_boxOk 22 ⟨101, 102, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_15 :
    ltS55_boxOk 22 ⟨102, 103, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_16 :
    ltS55_boxOk 22 ⟨103, 104, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_17 :
    ltS55_boxOk 22 ⟨104, 105, 4, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_18 :
    ltS55_boxOk 22 ⟨105, 106, 4, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_19 :
    ltS55_boxOk 22 ⟨106, 107, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_20 :
    ltS55_boxOk 22 ⟨107, 108, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_21 :
    ltS55_boxOk 22 ⟨54, 55, 2, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_22 :
    ltS55_boxOk 22 ⟨55, 56, 2, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_23 :
    ltS55_boxOk 22 ⟨56, 57, 2, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_24 :
    ltS55_boxOk 22 ⟨57, 58, 2, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_25 :
    ltS55_boxOk 22 ⟨58, 59, 2, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_26 :
    ltS55_boxOk 22 ⟨59, 60, 2, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_27 :
    ltS55_boxOk 22 ⟨60, 61, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_28 :
    ltS55_boxOk 22 ⟨61, 62, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_29 :
    ltS55_boxOk 22 ⟨62, 63, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_30 :
    ltS55_boxOk 22 ⟨63, 64, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_31 :
    ltS55_boxOk 22 ⟨64, 65, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_32 :
    ltS55_boxOk 22 ⟨65, 67, 2, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_33 :
    ltS55_boxOk 22 ⟨67, 69, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_34 :
    ltS55_boxOk 22 ⟨69, 71, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_35 :
    ltS55_boxOk 22 ⟨71, 73, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_36 :
    ltS55_boxOk 22 ⟨73, 75, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_37 :
    ltS55_boxOk 22 ⟨75, 77, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_38 :
    ltS55_boxOk 22 ⟨77, 79, 2, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_39 :
    ltS55_boxOk 22 ⟨79, 81, 2, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_40 :
    ltS55_boxOk 22 ⟨81, 83, 2, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_41 :
    ltS55_boxOk 22 ⟨83, 85, 2, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_42 :
    ltS55_boxOk 22 ⟨85, 89, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_43 :
    ltS55_boxOk 22 ⟨89, 93, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_44 :
    ltS55_boxOk 22 ⟨93, 97, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_45 :
    ltS55_boxOk 22 ⟨97, 101, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_46 :
    ltS55_boxOk 22 ⟨101, 105, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_47 :
    ltS55_boxOk 22 ⟨105, 109, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_48 :
    ltS55_boxOk 22 ⟨109, 113, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_49 :
    ltS55_boxOk 22 ⟨226, 233, 4, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp22_50 :
    ltS55_boxOk 22 ⟨233, 240, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS55_sp22_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      22 60 1 23 1 ltS55_sp22_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp22_50 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS55_sp24_0 :
    ltS55_boxOk 24 ⟨200, 201, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_1 :
    ltS55_boxOk 24 ⟨201, 202, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_2 :
    ltS55_boxOk 24 ⟨202, 203, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_3 :
    ltS55_boxOk 24 ⟨203, 204, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_4 :
    ltS55_boxOk 24 ⟨204, 205, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_5 :
    ltS55_boxOk 24 ⟨205, 206, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_6 :
    ltS55_boxOk 24 ⟨206, 207, 8, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_7 :
    ltS55_boxOk 24 ⟨207, 209, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_8 :
    ltS55_boxOk 24 ⟨209, 211, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_9 :
    ltS55_boxOk 24 ⟨211, 213, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_10 :
    ltS55_boxOk 24 ⟨213, 215, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_11 :
    ltS55_boxOk 24 ⟨215, 217, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_12 :
    ltS55_boxOk 24 ⟨217, 219, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_13 :
    ltS55_boxOk 24 ⟨219, 221, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_14 :
    ltS55_boxOk 24 ⟨221, 223, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_15 :
    ltS55_boxOk 24 ⟨223, 225, 8, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_16 :
    ltS55_boxOk 24 ⟨225, 227, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_17 :
    ltS55_boxOk 24 ⟨227, 229, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_18 :
    ltS55_boxOk 24 ⟨229, 233, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_19 :
    ltS55_boxOk 24 ⟨233, 237, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_20 :
    ltS55_boxOk 24 ⟨237, 241, 8, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_21 :
    ltS55_boxOk 24 ⟨241, 245, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_22 :
    ltS55_boxOk 24 ⟨245, 249, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_23 :
    ltS55_boxOk 24 ⟨249, 253, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_24 :
    ltS55_boxOk 24 ⟨253, 257, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_25 :
    ltS55_boxOk 24 ⟨257, 261, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_26 :
    ltS55_boxOk 24 ⟨261, 265, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_27 :
    ltS55_boxOk 24 ⟨265, 269, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_28 :
    ltS55_boxOk 24 ⟨269, 273, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_29 :
    ltS55_boxOk 24 ⟨273, 281, 8, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_30 :
    ltS55_boxOk 24 ⟨281, 289, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_31 :
    ltS55_boxOk 24 ⟨289, 297, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_32 :
    ltS55_boxOk 24 ⟨297, 305, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_33 :
    ltS55_boxOk 24 ⟨305, 313, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_34 :
    ltS55_boxOk 24 ⟨313, 321, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_35 :
    ltS55_boxOk 24 ⟨321, 329, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_36 :
    ltS55_boxOk 24 ⟨329, 337, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_37 :
    ltS55_boxOk 24 ⟨337, 345, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_38 :
    ltS55_boxOk 24 ⟨345, 353, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_39 :
    ltS55_boxOk 24 ⟨353, 369, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_40 :
    ltS55_boxOk 24 ⟨369, 385, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_41 :
    ltS55_boxOk 24 ⟨385, 401, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_42 :
    ltS55_boxOk 24 ⟨401, 417, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_43 :
    ltS55_boxOk 24 ⟨417, 433, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_44 :
    ltS55_boxOk 24 ⟨433, 449, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_45 :
    ltS55_boxOk 24 ⟨898, 929, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp24_46 :
    ltS55_boxOk 24 ⟨929, 960, 16, 1, 1, 0⟩ = true := by
  decide +kernel
theorem ltS55_sp24_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      24 60 1 25 1 ltS55_sp24_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp24_46 <|
  checkSingleSpinBoxesFast_nil (by decide)

private theorem ltS55_sp26_0 :
    ltS55_boxOk 26 ⟨216, 217, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_1 :
    ltS55_boxOk 26 ⟨217, 218, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_2 :
    ltS55_boxOk 26 ⟨218, 219, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_3 :
    ltS55_boxOk 26 ⟨219, 220, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_4 :
    ltS55_boxOk 26 ⟨220, 221, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_5 :
    ltS55_boxOk 26 ⟨221, 223, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_6 :
    ltS55_boxOk 26 ⟨223, 225, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_7 :
    ltS55_boxOk 26 ⟨225, 227, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_8 :
    ltS55_boxOk 26 ⟨227, 229, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_9 :
    ltS55_boxOk 26 ⟨229, 231, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_10 :
    ltS55_boxOk 26 ⟨231, 233, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_11 :
    ltS55_boxOk 26 ⟨233, 235, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_12 :
    ltS55_boxOk 26 ⟨235, 237, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_13 :
    ltS55_boxOk 26 ⟨237, 239, 8, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_14 :
    ltS55_boxOk 26 ⟨239, 241, 8, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_15 :
    ltS55_boxOk 26 ⟨241, 243, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_16 :
    ltS55_boxOk 26 ⟨243, 247, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_17 :
    ltS55_boxOk 26 ⟨247, 251, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_18 :
    ltS55_boxOk 26 ⟨251, 255, 8, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_19 :
    ltS55_boxOk 26 ⟨255, 259, 8, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_20 :
    ltS55_boxOk 26 ⟨259, 263, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_21 :
    ltS55_boxOk 26 ⟨263, 267, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_22 :
    ltS55_boxOk 26 ⟨267, 271, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_23 :
    ltS55_boxOk 26 ⟨271, 275, 8, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_24 :
    ltS55_boxOk 26 ⟨275, 279, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_25 :
    ltS55_boxOk 26 ⟨279, 283, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_26 :
    ltS55_boxOk 26 ⟨283, 291, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_27 :
    ltS55_boxOk 26 ⟨291, 299, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_28 :
    ltS55_boxOk 26 ⟨299, 307, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_29 :
    ltS55_boxOk 26 ⟨307, 315, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_30 :
    ltS55_boxOk 26 ⟨315, 323, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_31 :
    ltS55_boxOk 26 ⟨323, 331, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_32 :
    ltS55_boxOk 26 ⟨331, 339, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_33 :
    ltS55_boxOk 26 ⟨339, 347, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_34 :
    ltS55_boxOk 26 ⟨347, 355, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_35 :
    ltS55_boxOk 26 ⟨355, 363, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_36 :
    ltS55_boxOk 26 ⟨363, 379, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_37 :
    ltS55_boxOk 26 ⟨379, 395, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_38 :
    ltS55_boxOk 26 ⟨395, 411, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_39 :
    ltS55_boxOk 26 ⟨411, 427, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_40 :
    ltS55_boxOk 26 ⟨427, 443, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_41 :
    ltS55_boxOk 26 ⟨443, 459, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS55_sp26_42 :
    ltS55_boxOk 26 ⟨459, 480, 8, 2, 2, 0⟩ = true := by
  decide +kernel
theorem ltS55_sp26_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS55_m11 ltS55_m11Col ltS55_hsI
      26 60 1 27 1 ltS55_sp26_boxes = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS55_sp26_42 <|
  checkSingleSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
