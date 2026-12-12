/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B34bbCore

/-!
# Mixed Odd Chunk 9 for `[0.51125,0.512]x[1.3225,1.325]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m5b_34bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_34bb_od9_0 :
    m5b_34bb_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_1 :
    m5b_34bb_odBoxOk 9
      ⟨161, 162, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_2 :
    m5b_34bb_odBoxOk 9
      ⟨162, 163, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_3 :
    m5b_34bb_odBoxOk 9
      ⟨163, 164, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_4 :
    m5b_34bb_odBoxOk 9
      ⟨164, 165, 16, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_5 :
    m5b_34bb_odBoxOk 9
      ⟨330, 331, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_6 :
    m5b_34bb_odBoxOk 9
      ⟨331, 332, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_7 :
    m5b_34bb_odBoxOk 9
      ⟨332, 333, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_8 :
    m5b_34bb_odBoxOk 9
      ⟨333, 334, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_9 :
    m5b_34bb_odBoxOk 9
      ⟨334, 335, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_10 :
    m5b_34bb_odBoxOk 9
      ⟨335, 336, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_11 :
    m5b_34bb_odBoxOk 9
      ⟨336, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_12 :
    m5b_34bb_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_13 :
    m5b_34bb_odBoxOk 9
      ⟨338, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_14 :
    m5b_34bb_odBoxOk 9
      ⟨339, 340, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_15 :
    m5b_34bb_odBoxOk 9
      ⟨340, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_16 :
    m5b_34bb_odBoxOk 9
      ⟨341, 342, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_17 :
    m5b_34bb_odBoxOk 9
      ⟨342, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_18 :
    m5b_34bb_odBoxOk 9
      ⟨343, 345, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_19 :
    m5b_34bb_odBoxOk 9
      ⟨345, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_20 :
    m5b_34bb_odBoxOk 9
      ⟨347, 349, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_21 :
    m5b_34bb_odBoxOk 9
      ⟨349, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_22 :
    m5b_34bb_odBoxOk 9
      ⟨351, 353, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_23 :
    m5b_34bb_odBoxOk 9
      ⟨353, 355, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_24 :
    m5b_34bb_odBoxOk 9
      ⟨355, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_25 :
    m5b_34bb_odBoxOk 9
      ⟨357, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_26 :
    m5b_34bb_odBoxOk 9
      ⟨359, 363, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_27 :
    m5b_34bb_odBoxOk 9
      ⟨363, 367, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_28 :
    m5b_34bb_odBoxOk 9
      ⟨367, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_29 :
    m5b_34bb_odBoxOk 9
      ⟨371, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_30 :
    m5b_34bb_odBoxOk 9
      ⟨375, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_31 :
    m5b_34bb_odBoxOk 9
      ⟨379, 383, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_32 :
    m5b_34bb_odBoxOk 9
      ⟨383, 387, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_33 :
    m5b_34bb_odBoxOk 9
      ⟨387, 391, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_34 :
    m5b_34bb_odBoxOk 9
      ⟨391, 399, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_35 :
    m5b_34bb_odBoxOk 9
      ⟨399, 407, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_36 :
    m5b_34bb_odBoxOk 9
      ⟨407, 415, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_37 :
    m5b_34bb_odBoxOk 9
      ⟨415, 423, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_38 :
    m5b_34bb_odBoxOk 9
      ⟨423, 431, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_39 :
    m5b_34bb_odBoxOk 9
      ⟨431, 439, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_40 :
    m5b_34bb_odBoxOk 9
      ⟨439, 447, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_41 :
    m5b_34bb_odBoxOk 9
      ⟨447, 455, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_42 :
    m5b_34bb_odBoxOk 9
      ⟨455, 463, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_43 :
    m5b_34bb_odBoxOk 9
      ⟨463, 479, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_44 :
    m5b_34bb_odBoxOk 9
      ⟨479, 495, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_45 :
    m5b_34bb_odBoxOk 9
      ⟨495, 511, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_46 :
    m5b_34bb_odBoxOk 9
      ⟨511, 527, 32, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_47 :
    m5b_34bb_odBoxOk 9
      ⟨527, 543, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_48 :
    m5b_34bb_odBoxOk 9
      ⟨543, 559, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_49 :
    m5b_34bb_odBoxOk 9
      ⟨559, 575, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_50 :
    m5b_34bb_odBoxOk 9
      ⟨575, 591, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_51 :
    m5b_34bb_odBoxOk 9
      ⟨591, 607, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_52 :
    m5b_34bb_odBoxOk 9
      ⟨607, 623, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_53 :
    m5b_34bb_odBoxOk 9
      ⟨623, 655, 32, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_54 :
    m5b_34bb_odBoxOk 9
      ⟨655, 687, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_55 :
    m5b_34bb_odBoxOk 9
      ⟨687, 719, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_56 :
    m5b_34bb_odBoxOk 9
      ⟨719, 751, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_57 :
    m5b_34bb_odBoxOk 9
      ⟨751, 783, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_58 :
    m5b_34bb_odBoxOk 9
      ⟨783, 815, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_59 :
    m5b_34bb_odBoxOk 9
      ⟨815, 847, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_60 :
    m5b_34bb_odBoxOk 9
      ⟨847, 879, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_61 :
    m5b_34bb_odBoxOk 9
      ⟨879, 911, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_62 :
    m5b_34bb_odBoxOk 9
      ⟨911, 943, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_63 :
    m5b_34bb_odBoxOk 9
      ⟨943, 1007, 32, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_64 :
    m5b_34bb_odBoxOk 9
      ⟨1007, 1071, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_65 :
    m5b_34bb_odBoxOk 9
      ⟨1071, 1135, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_66 :
    m5b_34bb_odBoxOk 9
      ⟨1135, 1199, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_67 :
    m5b_34bb_odBoxOk 9
      ⟨1199, 1263, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_68 :
    m5b_34bb_odBoxOk 9
      ⟨1263, 1327, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_69 :
    m5b_34bb_odBoxOk 9
      ⟨1327, 1391, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_70 :
    m5b_34bb_odBoxOk 9
      ⟨1391, 1455, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_34bb_od9_71 :
    m5b_34bb_odBoxOk 9
      ⟨1455, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5b_34bb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_34bb_pPos m5b_34bb_pNeg m5b_34bb_pPosCol m5b_34bb_pNegCol
      2045 2048 5290 5300 4000 9
      48 1 10 1 m5b_34bb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_34bb_od9_71 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
