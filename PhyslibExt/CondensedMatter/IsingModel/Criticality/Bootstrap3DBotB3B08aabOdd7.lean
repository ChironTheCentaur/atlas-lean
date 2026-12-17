/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B08aabCore

/-!
# Mixed Odd Chunk 7 for `[0.5177,0.5184]x[1.308,1.3095]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b3b_08aab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_08aab_od7_0 :
    b3b_08aab_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_1 :
    b3b_08aab_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_2 :
    b3b_08aab_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_3 :
    b3b_08aab_odBoxOk 7
      ⟨132, 133, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_4 :
    b3b_08aab_odBoxOk 7
      ⟨133, 134, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_5 :
    b3b_08aab_odBoxOk 7
      ⟨134, 135, 16, 40, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_6 :
    b3b_08aab_odBoxOk 7
      ⟨270, 271, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_7 :
    b3b_08aab_odBoxOk 7
      ⟨271, 272, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_8 :
    b3b_08aab_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_9 :
    b3b_08aab_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_10 :
    b3b_08aab_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_11 :
    b3b_08aab_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_12 :
    b3b_08aab_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_13 :
    b3b_08aab_odBoxOk 7
      ⟨277, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_14 :
    b3b_08aab_odBoxOk 7
      ⟨279, 281, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_15 :
    b3b_08aab_odBoxOk 7
      ⟨281, 283, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_16 :
    b3b_08aab_odBoxOk 7
      ⟨283, 285, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_17 :
    b3b_08aab_odBoxOk 7
      ⟨285, 287, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_18 :
    b3b_08aab_odBoxOk 7
      ⟨287, 289, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_19 :
    b3b_08aab_odBoxOk 7
      ⟨289, 291, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_20 :
    b3b_08aab_odBoxOk 7
      ⟨291, 293, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_21 :
    b3b_08aab_odBoxOk 7
      ⟨293, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_22 :
    b3b_08aab_odBoxOk 7
      ⟨295, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_23 :
    b3b_08aab_odBoxOk 7
      ⟨297, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_24 :
    b3b_08aab_odBoxOk 7
      ⟨299, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_25 :
    b3b_08aab_odBoxOk 7
      ⟨301, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_26 :
    b3b_08aab_odBoxOk 7
      ⟨303, 307, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_27 :
    b3b_08aab_odBoxOk 7
      ⟨307, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_28 :
    b3b_08aab_odBoxOk 7
      ⟨311, 315, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_29 :
    b3b_08aab_odBoxOk 7
      ⟨315, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_30 :
    b3b_08aab_odBoxOk 7
      ⟨319, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_31 :
    b3b_08aab_odBoxOk 7
      ⟨323, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_32 :
    b3b_08aab_odBoxOk 7
      ⟨327, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_33 :
    b3b_08aab_odBoxOk 7
      ⟨331, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_34 :
    b3b_08aab_odBoxOk 7
      ⟨335, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_35 :
    b3b_08aab_odBoxOk 7
      ⟨339, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_36 :
    b3b_08aab_odBoxOk 7
      ⟨343, 347, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_37 :
    b3b_08aab_odBoxOk 7
      ⟨347, 351, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_38 :
    b3b_08aab_odBoxOk 7
      ⟨351, 355, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_39 :
    b3b_08aab_odBoxOk 7
      ⟨355, 359, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_40 :
    b3b_08aab_odBoxOk 7
      ⟨359, 367, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_41 :
    b3b_08aab_odBoxOk 7
      ⟨367, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_42 :
    b3b_08aab_odBoxOk 7
      ⟨375, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_43 :
    b3b_08aab_odBoxOk 7
      ⟨383, 391, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_44 :
    b3b_08aab_odBoxOk 7
      ⟨391, 399, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_45 :
    b3b_08aab_odBoxOk 7
      ⟨399, 407, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_46 :
    b3b_08aab_odBoxOk 7
      ⟨407, 415, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_47 :
    b3b_08aab_odBoxOk 7
      ⟨415, 423, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_48 :
    b3b_08aab_odBoxOk 7
      ⟨423, 431, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_49 :
    b3b_08aab_odBoxOk 7
      ⟨431, 439, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_50 :
    b3b_08aab_odBoxOk 7
      ⟨439, 447, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_51 :
    b3b_08aab_odBoxOk 7
      ⟨447, 455, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_52 :
    b3b_08aab_odBoxOk 7
      ⟨455, 463, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_53 :
    b3b_08aab_odBoxOk 7
      ⟨463, 479, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_54 :
    b3b_08aab_odBoxOk 7
      ⟨479, 495, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_55 :
    b3b_08aab_odBoxOk 7
      ⟨495, 511, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_56 :
    b3b_08aab_odBoxOk 7
      ⟨511, 527, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_57 :
    b3b_08aab_odBoxOk 7
      ⟨527, 543, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_58 :
    b3b_08aab_odBoxOk 7
      ⟨543, 559, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_59 :
    b3b_08aab_odBoxOk 7
      ⟨559, 575, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_60 :
    b3b_08aab_odBoxOk 7
      ⟨575, 591, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_61 :
    b3b_08aab_odBoxOk 7
      ⟨591, 607, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_62 :
    b3b_08aab_odBoxOk 7
      ⟨607, 623, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_63 :
    b3b_08aab_odBoxOk 7
      ⟨623, 639, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_64 :
    b3b_08aab_odBoxOk 7
      ⟨639, 655, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_65 :
    b3b_08aab_odBoxOk 7
      ⟨655, 671, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_66 :
    b3b_08aab_odBoxOk 7
      ⟨671, 703, 32, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_67 :
    b3b_08aab_odBoxOk 7
      ⟨703, 735, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_68 :
    b3b_08aab_odBoxOk 7
      ⟨735, 767, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_69 :
    b3b_08aab_odBoxOk 7
      ⟨767, 799, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_70 :
    b3b_08aab_odBoxOk 7
      ⟨799, 831, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_71 :
    b3b_08aab_odBoxOk 7
      ⟨831, 863, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_72 :
    b3b_08aab_odBoxOk 7
      ⟨863, 895, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_73 :
    b3b_08aab_odBoxOk 7
      ⟨895, 927, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_74 :
    b3b_08aab_odBoxOk 7
      ⟨927, 959, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_75 :
    b3b_08aab_odBoxOk 7
      ⟨959, 991, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_76 :
    b3b_08aab_odBoxOk 7
      ⟨991, 1023, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_77 :
    b3b_08aab_odBoxOk 7
      ⟨1023, 1055, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_78 :
    b3b_08aab_odBoxOk 7
      ⟨1055, 1087, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_79 :
    b3b_08aab_odBoxOk 7
      ⟨1087, 1151, 32, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_80 :
    b3b_08aab_odBoxOk 7
      ⟨1151, 1215, 32, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_81 :
    b3b_08aab_odBoxOk 7
      ⟨1215, 1279, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_82 :
    b3b_08aab_odBoxOk 7
      ⟨1279, 1343, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_83 :
    b3b_08aab_odBoxOk 7
      ⟨1343, 1407, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_84 :
    b3b_08aab_odBoxOk 7
      ⟨1407, 1471, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_85 :
    b3b_08aab_odBoxOk 7
      ⟨1471, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_08aab_pPos b3b_08aab_pNeg b3b_08aab_pPosCol b3b_08aab_pNegCol
      5177 5184 13080 13095 10000 7
      48 1
      575 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_08aab_pPos b3b_08aab_pNeg b3b_08aab_pPosCol b3b_08aab_pNegCol
      5177 5184 13080 13095 10000 7
      48 1
      8 1 (b3b_08aab_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_59 <|
  hr
private theorem b3b_08aab_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_08aab_pPos b3b_08aab_pNeg b3b_08aab_pPosCol b3b_08aab_pNegCol
      5177 5184 13080 13095 10000 7
      48 1
      575 32 b3b_08aab_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od7_85 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_08aab_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_08aab_pPos b3b_08aab_pNeg b3b_08aab_pPosCol b3b_08aab_pNegCol
      5177 5184 13080 13095 10000 7
      48 1
      8 1 b3b_08aab_od7_boxes = true :=
  b3b_08aab_od7_ok_s0 <|
  b3b_08aab_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
