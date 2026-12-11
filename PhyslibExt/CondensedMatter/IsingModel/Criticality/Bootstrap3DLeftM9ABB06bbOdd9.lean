/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB06bbCore

/-!
# Mixed Odd Chunk 9 for `[0.5165,0.517]x[1.382656,1.383438]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9abb_06bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9abb_06bb_od9_0 :
    m9abb_06bb_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_1 :
    m9abb_06bb_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_2 :
    m9abb_06bb_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_3 :
    m9abb_06bb_odBoxOk 9
      ⟨163, 164, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_4 :
    m9abb_06bb_odBoxOk 9
      ⟨164, 165, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_5 :
    m9abb_06bb_odBoxOk 9
      ⟨165, 166, 16, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_6 :
    m9abb_06bb_odBoxOk 9
      ⟨332, 333, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_7 :
    m9abb_06bb_odBoxOk 9
      ⟨333, 334, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_8 :
    m9abb_06bb_odBoxOk 9
      ⟨334, 335, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_9 :
    m9abb_06bb_odBoxOk 9
      ⟨335, 336, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_10 :
    m9abb_06bb_odBoxOk 9
      ⟨672, 673, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_11 :
    m9abb_06bb_odBoxOk 9
      ⟨673, 674, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_12 :
    m9abb_06bb_odBoxOk 9
      ⟨674, 675, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_13 :
    m9abb_06bb_odBoxOk 9
      ⟨675, 676, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_14 :
    m9abb_06bb_odBoxOk 9
      ⟨676, 677, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_15 :
    m9abb_06bb_odBoxOk 9
      ⟨677, 678, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_16 :
    m9abb_06bb_odBoxOk 9
      ⟨339, 340, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_17 :
    m9abb_06bb_odBoxOk 9
      ⟨340, 341, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_18 :
    m9abb_06bb_odBoxOk 9
      ⟨341, 342, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_19 :
    m9abb_06bb_odBoxOk 9
      ⟨342, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_20 :
    m9abb_06bb_odBoxOk 9
      ⟨343, 345, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_21 :
    m9abb_06bb_odBoxOk 9
      ⟨345, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_22 :
    m9abb_06bb_odBoxOk 9
      ⟨347, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_23 :
    m9abb_06bb_odBoxOk 9
      ⟨349, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_24 :
    m9abb_06bb_odBoxOk 9
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_25 :
    m9abb_06bb_odBoxOk 9
      ⟨353, 357, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_26 :
    m9abb_06bb_odBoxOk 9
      ⟨357, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_27 :
    m9abb_06bb_odBoxOk 9
      ⟨361, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_28 :
    m9abb_06bb_odBoxOk 9
      ⟨365, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_29 :
    m9abb_06bb_odBoxOk 9
      ⟨369, 373, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_30 :
    m9abb_06bb_odBoxOk 9
      ⟨373, 377, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_31 :
    m9abb_06bb_odBoxOk 9
      ⟨377, 381, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_32 :
    m9abb_06bb_odBoxOk 9
      ⟨381, 389, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_33 :
    m9abb_06bb_odBoxOk 9
      ⟨389, 397, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_34 :
    m9abb_06bb_odBoxOk 9
      ⟨397, 405, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_35 :
    m9abb_06bb_odBoxOk 9
      ⟨405, 413, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_36 :
    m9abb_06bb_odBoxOk 9
      ⟨413, 421, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_37 :
    m9abb_06bb_odBoxOk 9
      ⟨421, 429, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_38 :
    m9abb_06bb_odBoxOk 9
      ⟨429, 437, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_39 :
    m9abb_06bb_odBoxOk 9
      ⟨437, 445, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_40 :
    m9abb_06bb_odBoxOk 9
      ⟨445, 453, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_41 :
    m9abb_06bb_odBoxOk 9
      ⟨453, 461, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_42 :
    m9abb_06bb_odBoxOk 9
      ⟨461, 469, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_43 :
    m9abb_06bb_odBoxOk 9
      ⟨469, 485, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_44 :
    m9abb_06bb_odBoxOk 9
      ⟨485, 501, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_45 :
    m9abb_06bb_odBoxOk 9
      ⟨501, 517, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_46 :
    m9abb_06bb_odBoxOk 9
      ⟨517, 533, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_47 :
    m9abb_06bb_odBoxOk 9
      ⟨533, 549, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_48 :
    m9abb_06bb_odBoxOk 9
      ⟨549, 565, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_49 :
    m9abb_06bb_odBoxOk 9
      ⟨565, 581, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_50 :
    m9abb_06bb_odBoxOk 9
      ⟨581, 597, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_51 :
    m9abb_06bb_odBoxOk 9
      ⟨597, 613, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_52 :
    m9abb_06bb_odBoxOk 9
      ⟨613, 629, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_53 :
    m9abb_06bb_odBoxOk 9
      ⟨629, 645, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_54 :
    m9abb_06bb_odBoxOk 9
      ⟨645, 661, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_55 :
    m9abb_06bb_odBoxOk 9
      ⟨661, 677, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_56 :
    m9abb_06bb_odBoxOk 9
      ⟨677, 693, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_57 :
    m9abb_06bb_odBoxOk 9
      ⟨693, 709, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_58 :
    m9abb_06bb_odBoxOk 9
      ⟨709, 725, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_59 :
    m9abb_06bb_odBoxOk 9
      ⟨725, 741, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_60 :
    m9abb_06bb_odBoxOk 9
      ⟨741, 757, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_61 :
    m9abb_06bb_odBoxOk 9
      ⟨757, 789, 32, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_62 :
    m9abb_06bb_odBoxOk 9
      ⟨789, 821, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_63 :
    m9abb_06bb_odBoxOk 9
      ⟨821, 853, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_64 :
    m9abb_06bb_odBoxOk 9
      ⟨853, 885, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_65 :
    m9abb_06bb_odBoxOk 9
      ⟨885, 917, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_66 :
    m9abb_06bb_odBoxOk 9
      ⟨917, 949, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_67 :
    m9abb_06bb_odBoxOk 9
      ⟨949, 981, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_68 :
    m9abb_06bb_odBoxOk 9
      ⟨981, 1013, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_69 :
    m9abb_06bb_odBoxOk 9
      ⟨1013, 1045, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_70 :
    m9abb_06bb_odBoxOk 9
      ⟨1045, 1077, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_71 :
    m9abb_06bb_odBoxOk 9
      ⟨1077, 1109, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_72 :
    m9abb_06bb_odBoxOk 9
      ⟨1109, 1141, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_73 :
    m9abb_06bb_odBoxOk 9
      ⟨1141, 1173, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_74 :
    m9abb_06bb_odBoxOk 9
      ⟨1173, 1205, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_75 :
    m9abb_06bb_odBoxOk 9
      ⟨1205, 1269, 32, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_76 :
    m9abb_06bb_odBoxOk 9
      ⟨1269, 1333, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_77 :
    m9abb_06bb_odBoxOk 9
      ⟨1333, 1397, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_78 :
    m9abb_06bb_odBoxOk 9
      ⟨1397, 1461, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od9_79 :
    m9abb_06bb_odBoxOk 9
      ⟨1461, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9abb_06bb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 9
      48 1 10 1 m9abb_06bb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od9_79 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
