/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A4R00Core

/-!
# Mixed Odd Chunk 7 for `[0.5165,0.517]x[1.36625,1.367813]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9a4r_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9a4r_00_od7_0 :
    m9a4r_00_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_1 :
    m9a4r_00_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_2 :
    m9a4r_00_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_3 :
    m9a4r_00_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_4 :
    m9a4r_00_odBoxOk 7
      ⟨264, 265, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_5 :
    m9a4r_00_odBoxOk 7
      ⟨265, 266, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_6 :
    m9a4r_00_odBoxOk 7
      ⟨266, 267, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_7 :
    m9a4r_00_odBoxOk 7
      ⟨267, 268, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_8 :
    m9a4r_00_odBoxOk 7
      ⟨268, 269, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_9 :
    m9a4r_00_odBoxOk 7
      ⟨269, 270, 32, 40, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_10 :
    m9a4r_00_odBoxOk 7
      ⟨540, 541, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_11 :
    m9a4r_00_odBoxOk 7
      ⟨541, 542, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_12 :
    m9a4r_00_odBoxOk 7
      ⟨542, 543, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_13 :
    m9a4r_00_odBoxOk 7
      ⟨543, 544, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_14 :
    m9a4r_00_odBoxOk 7
      ⟨544, 545, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_15 :
    m9a4r_00_odBoxOk 7
      ⟨545, 546, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_16 :
    m9a4r_00_odBoxOk 7
      ⟨546, 547, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_17 :
    m9a4r_00_odBoxOk 7
      ⟨547, 548, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_18 :
    m9a4r_00_odBoxOk 7
      ⟨548, 549, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_19 :
    m9a4r_00_odBoxOk 7
      ⟨549, 550, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_20 :
    m9a4r_00_odBoxOk 7
      ⟨275, 276, 32, 40, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_21 :
    m9a4r_00_odBoxOk 7
      ⟨276, 277, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_22 :
    m9a4r_00_odBoxOk 7
      ⟨277, 278, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_23 :
    m9a4r_00_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_24 :
    m9a4r_00_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_25 :
    m9a4r_00_odBoxOk 7
      ⟨280, 281, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_26 :
    m9a4r_00_odBoxOk 7
      ⟨281, 282, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_27 :
    m9a4r_00_odBoxOk 7
      ⟨282, 283, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_28 :
    m9a4r_00_odBoxOk 7
      ⟨283, 284, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_29 :
    m9a4r_00_odBoxOk 7
      ⟨284, 285, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_30 :
    m9a4r_00_odBoxOk 7
      ⟨285, 287, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_31 :
    m9a4r_00_odBoxOk 7
      ⟨287, 289, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_32 :
    m9a4r_00_odBoxOk 7
      ⟨289, 291, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_33 :
    m9a4r_00_odBoxOk 7
      ⟨291, 293, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_34 :
    m9a4r_00_odBoxOk 7
      ⟨293, 295, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_35 :
    m9a4r_00_odBoxOk 7
      ⟨295, 297, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_36 :
    m9a4r_00_odBoxOk 7
      ⟨297, 299, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_37 :
    m9a4r_00_odBoxOk 7
      ⟨299, 301, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_38 :
    m9a4r_00_odBoxOk 7
      ⟨301, 303, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_39 :
    m9a4r_00_odBoxOk 7
      ⟨303, 305, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_40 :
    m9a4r_00_odBoxOk 7
      ⟨305, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_41 :
    m9a4r_00_odBoxOk 7
      ⟨307, 309, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_42 :
    m9a4r_00_odBoxOk 7
      ⟨309, 311, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_43 :
    m9a4r_00_odBoxOk 7
      ⟨311, 313, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_44 :
    m9a4r_00_odBoxOk 7
      ⟨313, 315, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_45 :
    m9a4r_00_odBoxOk 7
      ⟨315, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_46 :
    m9a4r_00_odBoxOk 7
      ⟨317, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_47 :
    m9a4r_00_odBoxOk 7
      ⟨319, 323, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_48 :
    m9a4r_00_odBoxOk 7
      ⟨323, 327, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_49 :
    m9a4r_00_odBoxOk 7
      ⟨327, 331, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_50 :
    m9a4r_00_odBoxOk 7
      ⟨331, 335, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_51 :
    m9a4r_00_odBoxOk 7
      ⟨335, 339, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_52 :
    m9a4r_00_odBoxOk 7
      ⟨339, 343, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_53 :
    m9a4r_00_odBoxOk 7
      ⟨343, 347, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_54 :
    m9a4r_00_odBoxOk 7
      ⟨347, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_55 :
    m9a4r_00_odBoxOk 7
      ⟨351, 355, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_56 :
    m9a4r_00_odBoxOk 7
      ⟨355, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_57 :
    m9a4r_00_odBoxOk 7
      ⟨359, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_58 :
    m9a4r_00_odBoxOk 7
      ⟨363, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_59 :
    m9a4r_00_odBoxOk 7
      ⟨367, 371, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_60 :
    m9a4r_00_odBoxOk 7
      ⟨371, 375, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_61 :
    m9a4r_00_odBoxOk 7
      ⟨375, 379, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_62 :
    m9a4r_00_odBoxOk 7
      ⟨379, 387, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_63 :
    m9a4r_00_odBoxOk 7
      ⟨387, 395, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_64 :
    m9a4r_00_odBoxOk 7
      ⟨395, 403, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_65 :
    m9a4r_00_odBoxOk 7
      ⟨403, 411, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_66 :
    m9a4r_00_odBoxOk 7
      ⟨411, 419, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_67 :
    m9a4r_00_odBoxOk 7
      ⟨419, 427, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_68 :
    m9a4r_00_odBoxOk 7
      ⟨427, 435, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_69 :
    m9a4r_00_odBoxOk 7
      ⟨435, 443, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_70 :
    m9a4r_00_odBoxOk 7
      ⟨443, 451, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_71 :
    m9a4r_00_odBoxOk 7
      ⟨451, 459, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_72 :
    m9a4r_00_odBoxOk 7
      ⟨459, 467, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_73 :
    m9a4r_00_odBoxOk 7
      ⟨467, 483, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_74 :
    m9a4r_00_odBoxOk 7
      ⟨483, 499, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_75 :
    m9a4r_00_odBoxOk 7
      ⟨499, 515, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_76 :
    m9a4r_00_odBoxOk 7
      ⟨515, 531, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_77 :
    m9a4r_00_odBoxOk 7
      ⟨531, 547, 32, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_78 :
    m9a4r_00_odBoxOk 7
      ⟨547, 563, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_79 :
    m9a4r_00_odBoxOk 7
      ⟨563, 579, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_80 :
    m9a4r_00_odBoxOk 7
      ⟨579, 595, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_81 :
    m9a4r_00_odBoxOk 7
      ⟨595, 611, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_82 :
    m9a4r_00_odBoxOk 7
      ⟨611, 627, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_83 :
    m9a4r_00_odBoxOk 7
      ⟨627, 659, 32, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_84 :
    m9a4r_00_odBoxOk 7
      ⟨659, 691, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_85 :
    m9a4r_00_odBoxOk 7
      ⟨691, 723, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_86 :
    m9a4r_00_odBoxOk 7
      ⟨723, 755, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_87 :
    m9a4r_00_odBoxOk 7
      ⟨755, 787, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_88 :
    m9a4r_00_odBoxOk 7
      ⟨787, 819, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_89 :
    m9a4r_00_odBoxOk 7
      ⟨819, 851, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_90 :
    m9a4r_00_odBoxOk 7
      ⟨851, 883, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_91 :
    m9a4r_00_odBoxOk 7
      ⟨883, 915, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_92 :
    m9a4r_00_odBoxOk 7
      ⟨915, 979, 32, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_93 :
    m9a4r_00_odBoxOk 7
      ⟨979, 1043, 32, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_94 :
    m9a4r_00_odBoxOk 7
      ⟨1043, 1107, 32, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_95 :
    m9a4r_00_odBoxOk 7
      ⟨1107, 1171, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_96 :
    m9a4r_00_odBoxOk 7
      ⟨1171, 1235, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_97 :
    m9a4r_00_odBoxOk 7
      ⟨1235, 1299, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_98 :
    m9a4r_00_odBoxOk 7
      ⟨1299, 1363, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_99 :
    m9a4r_00_odBoxOk 7
      ⟨1363, 1427, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_100 :
    m9a4r_00_odBoxOk 7
      ⟨1427, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a4r_00_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 7
      48 1
      371 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 7
      48 1
      8 1 (m9a4r_00_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_59 <|
  hr
private theorem m9a4r_00_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 7
      48 1
      371 32 m9a4r_00_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a4r_00_od7_100 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9a4r_00_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a4r_00_pPos m9a4r_00_pNeg m9a4r_00_pPosCol m9a4r_00_pNegCol
      8264 8272 21860 21885 16000 7
      48 1
      8 1 m9a4r_00_od7_boxes = true :=
  m9a4r_00_od7_ok_s0 <|
  m9a4r_00_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
