/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9B5SL03Core

/-!
# Mixed Odd Chunk 7 for `[0.5165,0.51675]x[1.379609,1.380313]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9b5sl_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9b5sl_03_od7_0 :
    m9b5sl_03_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_1 :
    m9b5sl_03_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_2 :
    m9b5sl_03_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_3 :
    m9b5sl_03_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_4 :
    m9b5sl_03_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_5 :
    m9b5sl_03_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_6 :
    m9b5sl_03_odBoxOk 7
      ⟨134, 135, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_7 :
    m9b5sl_03_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_8 :
    m9b5sl_03_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_9 :
    m9b5sl_03_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_10 :
    m9b5sl_03_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_11 :
    m9b5sl_03_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_12 :
    m9b5sl_03_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_13 :
    m9b5sl_03_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_14 :
    m9b5sl_03_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_15 :
    m9b5sl_03_odBoxOk 7
      ⟨279, 280, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_16 :
    m9b5sl_03_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_17 :
    m9b5sl_03_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_18 :
    m9b5sl_03_odBoxOk 7
      ⟨563, 564, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_19 :
    m9b5sl_03_odBoxOk 7
      ⟨564, 565, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_20 :
    m9b5sl_03_odBoxOk 7
      ⟨565, 566, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_21 :
    m9b5sl_03_odBoxOk 7
      ⟨566, 567, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_22 :
    m9b5sl_03_odBoxOk 7
      ⟨567, 568, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_23 :
    m9b5sl_03_odBoxOk 7
      ⟨568, 569, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_24 :
    m9b5sl_03_odBoxOk 7
      ⟨569, 570, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_25 :
    m9b5sl_03_odBoxOk 7
      ⟨285, 286, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_26 :
    m9b5sl_03_odBoxOk 7
      ⟨286, 287, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_27 :
    m9b5sl_03_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_28 :
    m9b5sl_03_odBoxOk 7
      ⟨288, 289, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_29 :
    m9b5sl_03_odBoxOk 7
      ⟨289, 290, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_30 :
    m9b5sl_03_odBoxOk 7
      ⟨290, 291, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_31 :
    m9b5sl_03_odBoxOk 7
      ⟨291, 293, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_32 :
    m9b5sl_03_odBoxOk 7
      ⟨293, 295, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_33 :
    m9b5sl_03_odBoxOk 7
      ⟨295, 297, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_34 :
    m9b5sl_03_odBoxOk 7
      ⟨297, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_35 :
    m9b5sl_03_odBoxOk 7
      ⟨299, 301, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_36 :
    m9b5sl_03_odBoxOk 7
      ⟨301, 303, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_37 :
    m9b5sl_03_odBoxOk 7
      ⟨303, 307, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_38 :
    m9b5sl_03_odBoxOk 7
      ⟨307, 311, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_39 :
    m9b5sl_03_odBoxOk 7
      ⟨311, 315, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_40 :
    m9b5sl_03_odBoxOk 7
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_41 :
    m9b5sl_03_odBoxOk 7
      ⟨319, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_42 :
    m9b5sl_03_odBoxOk 7
      ⟨323, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_43 :
    m9b5sl_03_odBoxOk 7
      ⟨327, 331, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_44 :
    m9b5sl_03_odBoxOk 7
      ⟨331, 335, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_45 :
    m9b5sl_03_odBoxOk 7
      ⟨335, 343, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_46 :
    m9b5sl_03_odBoxOk 7
      ⟨343, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_47 :
    m9b5sl_03_odBoxOk 7
      ⟨351, 359, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_48 :
    m9b5sl_03_odBoxOk 7
      ⟨359, 367, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_49 :
    m9b5sl_03_odBoxOk 7
      ⟨367, 375, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_50 :
    m9b5sl_03_odBoxOk 7
      ⟨375, 383, 32, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_51 :
    m9b5sl_03_odBoxOk 7
      ⟨383, 391, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_52 :
    m9b5sl_03_odBoxOk 7
      ⟨391, 399, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_53 :
    m9b5sl_03_odBoxOk 7
      ⟨399, 407, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_54 :
    m9b5sl_03_odBoxOk 7
      ⟨407, 415, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_55 :
    m9b5sl_03_odBoxOk 7
      ⟨415, 431, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_56 :
    m9b5sl_03_odBoxOk 7
      ⟨431, 447, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_57 :
    m9b5sl_03_odBoxOk 7
      ⟨447, 463, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_58 :
    m9b5sl_03_odBoxOk 7
      ⟨463, 479, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_59 :
    m9b5sl_03_odBoxOk 7
      ⟨479, 495, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_60 :
    m9b5sl_03_odBoxOk 7
      ⟨495, 511, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_61 :
    m9b5sl_03_odBoxOk 7
      ⟨511, 527, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_62 :
    m9b5sl_03_odBoxOk 7
      ⟨527, 543, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_63 :
    m9b5sl_03_odBoxOk 7
      ⟨543, 559, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_64 :
    m9b5sl_03_odBoxOk 7
      ⟨559, 575, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_65 :
    m9b5sl_03_odBoxOk 7
      ⟨575, 591, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_66 :
    m9b5sl_03_odBoxOk 7
      ⟨591, 607, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_67 :
    m9b5sl_03_odBoxOk 7
      ⟨607, 623, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_68 :
    m9b5sl_03_odBoxOk 7
      ⟨623, 655, 32, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_69 :
    m9b5sl_03_odBoxOk 7
      ⟨655, 687, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_70 :
    m9b5sl_03_odBoxOk 7
      ⟨687, 719, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_71 :
    m9b5sl_03_odBoxOk 7
      ⟨719, 751, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_72 :
    m9b5sl_03_odBoxOk 7
      ⟨751, 783, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_73 :
    m9b5sl_03_odBoxOk 7
      ⟨783, 815, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_74 :
    m9b5sl_03_odBoxOk 7
      ⟨815, 847, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_75 :
    m9b5sl_03_odBoxOk 7
      ⟨847, 879, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_76 :
    m9b5sl_03_odBoxOk 7
      ⟨879, 911, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_77 :
    m9b5sl_03_odBoxOk 7
      ⟨911, 943, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_78 :
    m9b5sl_03_odBoxOk 7
      ⟨943, 975, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_79 :
    m9b5sl_03_odBoxOk 7
      ⟨975, 1039, 32, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_80 :
    m9b5sl_03_odBoxOk 7
      ⟨1039, 1103, 32, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_81 :
    m9b5sl_03_odBoxOk 7
      ⟨1103, 1167, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_82 :
    m9b5sl_03_odBoxOk 7
      ⟨1167, 1231, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_83 :
    m9b5sl_03_odBoxOk 7
      ⟨1231, 1295, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_84 :
    m9b5sl_03_odBoxOk 7
      ⟨1295, 1359, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_85 :
    m9b5sl_03_odBoxOk 7
      ⟨1359, 1423, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_86 :
    m9b5sl_03_odBoxOk 7
      ⟨1423, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_03_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_03_pPos m9b5sl_03_pNeg m9b5sl_03_pPosCol m9b5sl_03_pNegCol
      33056 33072 88295 88340 64000 7
      48 1
      495 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_03_pPos m9b5sl_03_pNeg m9b5sl_03_pPosCol m9b5sl_03_pNegCol
      33056 33072 88295 88340 64000 7
      48 1
      8 1 (m9b5sl_03_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_59 <|
  hr
private theorem m9b5sl_03_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_03_pPos m9b5sl_03_pNeg m9b5sl_03_pPosCol m9b5sl_03_pNegCol
      33056 33072 88295 88340 64000 7
      48 1
      495 32 m9b5sl_03_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_03_od7_86 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9b5sl_03_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_03_pPos m9b5sl_03_pNeg m9b5sl_03_pPosCol m9b5sl_03_pNegCol
      33056 33072 88295 88340 64000 7
      48 1
      8 1 m9b5sl_03_od7_boxes = true :=
  m9b5sl_03_od7_ok_s0 <|
  m9b5sl_03_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
