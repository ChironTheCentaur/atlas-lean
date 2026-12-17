/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB06bbCore

/-!
# Mixed Odd Chunk 7 for `[0.5165,0.517]x[1.382656,1.383438]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9abb_06bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9abb_06bb_od7_0 :
    m9abb_06bb_odBoxOk 7
      ⟨64, 65, 8, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_1 :
    m9abb_06bb_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_2 :
    m9abb_06bb_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_3 :
    m9abb_06bb_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_4 :
    m9abb_06bb_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_5 :
    m9abb_06bb_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_6 :
    m9abb_06bb_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_7 :
    m9abb_06bb_odBoxOk 7
      ⟨136, 137, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_8 :
    m9abb_06bb_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_9 :
    m9abb_06bb_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_10 :
    m9abb_06bb_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_11 :
    m9abb_06bb_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_12 :
    m9abb_06bb_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_13 :
    m9abb_06bb_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_14 :
    m9abb_06bb_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_15 :
    m9abb_06bb_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_16 :
    m9abb_06bb_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_17 :
    m9abb_06bb_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_18 :
    m9abb_06bb_odBoxOk 7
      ⟨565, 566, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_19 :
    m9abb_06bb_odBoxOk 7
      ⟨566, 567, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_20 :
    m9abb_06bb_odBoxOk 7
      ⟨567, 568, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_21 :
    m9abb_06bb_odBoxOk 7
      ⟨568, 569, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_22 :
    m9abb_06bb_odBoxOk 7
      ⟨569, 570, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_23 :
    m9abb_06bb_odBoxOk 7
      ⟨570, 571, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_24 :
    m9abb_06bb_odBoxOk 7
      ⟨571, 572, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_25 :
    m9abb_06bb_odBoxOk 7
      ⟨286, 287, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_26 :
    m9abb_06bb_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_27 :
    m9abb_06bb_odBoxOk 7
      ⟨288, 289, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_28 :
    m9abb_06bb_odBoxOk 7
      ⟨289, 290, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_29 :
    m9abb_06bb_odBoxOk 7
      ⟨290, 291, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_30 :
    m9abb_06bb_odBoxOk 7
      ⟨291, 293, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_31 :
    m9abb_06bb_odBoxOk 7
      ⟨293, 295, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_32 :
    m9abb_06bb_odBoxOk 7
      ⟨295, 297, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_33 :
    m9abb_06bb_odBoxOk 7
      ⟨297, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_34 :
    m9abb_06bb_odBoxOk 7
      ⟨299, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_35 :
    m9abb_06bb_odBoxOk 7
      ⟨301, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_36 :
    m9abb_06bb_odBoxOk 7
      ⟨303, 307, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_37 :
    m9abb_06bb_odBoxOk 7
      ⟨307, 311, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_38 :
    m9abb_06bb_odBoxOk 7
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_39 :
    m9abb_06bb_odBoxOk 7
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_40 :
    m9abb_06bb_odBoxOk 7
      ⟨319, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_41 :
    m9abb_06bb_odBoxOk 7
      ⟨323, 327, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_42 :
    m9abb_06bb_odBoxOk 7
      ⟨327, 331, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_43 :
    m9abb_06bb_odBoxOk 7
      ⟨331, 335, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_44 :
    m9abb_06bb_odBoxOk 7
      ⟨335, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_45 :
    m9abb_06bb_odBoxOk 7
      ⟨343, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_46 :
    m9abb_06bb_odBoxOk 7
      ⟨351, 359, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_47 :
    m9abb_06bb_odBoxOk 7
      ⟨359, 367, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_48 :
    m9abb_06bb_odBoxOk 7
      ⟨367, 375, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_49 :
    m9abb_06bb_odBoxOk 7
      ⟨375, 383, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_50 :
    m9abb_06bb_odBoxOk 7
      ⟨383, 391, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_51 :
    m9abb_06bb_odBoxOk 7
      ⟨391, 399, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_52 :
    m9abb_06bb_odBoxOk 7
      ⟨399, 407, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_53 :
    m9abb_06bb_odBoxOk 7
      ⟨407, 415, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_54 :
    m9abb_06bb_odBoxOk 7
      ⟨415, 423, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_55 :
    m9abb_06bb_odBoxOk 7
      ⟨423, 431, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_56 :
    m9abb_06bb_odBoxOk 7
      ⟨431, 439, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_57 :
    m9abb_06bb_odBoxOk 7
      ⟨439, 447, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_58 :
    m9abb_06bb_odBoxOk 7
      ⟨447, 463, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_59 :
    m9abb_06bb_odBoxOk 7
      ⟨463, 479, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_60 :
    m9abb_06bb_odBoxOk 7
      ⟨479, 495, 32, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_61 :
    m9abb_06bb_odBoxOk 7
      ⟨495, 511, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_62 :
    m9abb_06bb_odBoxOk 7
      ⟨511, 527, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_63 :
    m9abb_06bb_odBoxOk 7
      ⟨527, 543, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_64 :
    m9abb_06bb_odBoxOk 7
      ⟨543, 559, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_65 :
    m9abb_06bb_odBoxOk 7
      ⟨559, 575, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_66 :
    m9abb_06bb_odBoxOk 7
      ⟨575, 591, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_67 :
    m9abb_06bb_odBoxOk 7
      ⟨591, 607, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_68 :
    m9abb_06bb_odBoxOk 7
      ⟨607, 623, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_69 :
    m9abb_06bb_odBoxOk 7
      ⟨623, 639, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_70 :
    m9abb_06bb_odBoxOk 7
      ⟨639, 655, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_71 :
    m9abb_06bb_odBoxOk 7
      ⟨655, 671, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_72 :
    m9abb_06bb_odBoxOk 7
      ⟨671, 687, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_73 :
    m9abb_06bb_odBoxOk 7
      ⟨687, 703, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_74 :
    m9abb_06bb_odBoxOk 7
      ⟨703, 719, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_75 :
    m9abb_06bb_odBoxOk 7
      ⟨719, 735, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_76 :
    m9abb_06bb_odBoxOk 7
      ⟨735, 767, 32, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_77 :
    m9abb_06bb_odBoxOk 7
      ⟨767, 799, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_78 :
    m9abb_06bb_odBoxOk 7
      ⟨799, 831, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_79 :
    m9abb_06bb_odBoxOk 7
      ⟨831, 863, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_80 :
    m9abb_06bb_odBoxOk 7
      ⟨863, 895, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_81 :
    m9abb_06bb_odBoxOk 7
      ⟨895, 927, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_82 :
    m9abb_06bb_odBoxOk 7
      ⟨927, 959, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_83 :
    m9abb_06bb_odBoxOk 7
      ⟨959, 991, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_84 :
    m9abb_06bb_odBoxOk 7
      ⟨991, 1023, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_85 :
    m9abb_06bb_odBoxOk 7
      ⟨1023, 1055, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_86 :
    m9abb_06bb_odBoxOk 7
      ⟨1055, 1087, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_87 :
    m9abb_06bb_odBoxOk 7
      ⟨1087, 1119, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_88 :
    m9abb_06bb_odBoxOk 7
      ⟨1119, 1151, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_89 :
    m9abb_06bb_odBoxOk 7
      ⟨1151, 1183, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_90 :
    m9abb_06bb_odBoxOk 7
      ⟨1183, 1247, 32, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_91 :
    m9abb_06bb_odBoxOk 7
      ⟨1247, 1311, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_92 :
    m9abb_06bb_odBoxOk 7
      ⟨1311, 1375, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_93 :
    m9abb_06bb_odBoxOk 7
      ⟨1375, 1439, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_94 :
    m9abb_06bb_odBoxOk 7
      ⟨2878, 2975, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_95 :
    m9abb_06bb_odBoxOk 7
      ⟨2975, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 7
      48 1
      479 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 7
      48 1
      8 1 (m9abb_06bb_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_59 <|
  hr
private theorem m9abb_06bb_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 7
      48 1
      479 32 m9abb_06bb_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od7_95 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9abb_06bb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 7
      48 1
      8 1 m9abb_06bb_od7_boxes = true :=
  m9abb_06bb_od7_ok_s0 <|
  m9abb_06bb_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
