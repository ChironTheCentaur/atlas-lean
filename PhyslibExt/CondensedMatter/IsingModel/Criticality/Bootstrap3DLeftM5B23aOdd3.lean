/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B23aCore

/-!
# Mixed Odd Chunk 3 for `[0.5105,0.512]x[1.265,1.2675]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m5b_23a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_23a_od3_0 :
    m5b_23a_odBoxOk 3
      ⟨64, 65, 16, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_1 :
    m5b_23a_odBoxOk 3
      ⟨65, 66, 16, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_2 :
    m5b_23a_odBoxOk 3
      ⟨132, 133, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_3 :
    m5b_23a_odBoxOk 3
      ⟨133, 134, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_4 :
    m5b_23a_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_5 :
    m5b_23a_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_6 :
    m5b_23a_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_7 :
    m5b_23a_odBoxOk 3
      ⟨137, 138, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_8 :
    m5b_23a_odBoxOk 3
      ⟨138, 139, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_9 :
    m5b_23a_odBoxOk 3
      ⟨139, 140, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_10 :
    m5b_23a_odBoxOk 3
      ⟨280, 281, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_11 :
    m5b_23a_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_12 :
    m5b_23a_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_13 :
    m5b_23a_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_14 :
    m5b_23a_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_15 :
    m5b_23a_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_16 :
    m5b_23a_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_17 :
    m5b_23a_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_18 :
    m5b_23a_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_19 :
    m5b_23a_odBoxOk 3
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_20 :
    m5b_23a_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_21 :
    m5b_23a_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_22 :
    m5b_23a_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_23 :
    m5b_23a_odBoxOk 3
      ⟨293, 294, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_24 :
    m5b_23a_odBoxOk 3
      ⟨294, 295, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_25 :
    m5b_23a_odBoxOk 3
      ⟨295, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_26 :
    m5b_23a_odBoxOk 3
      ⟨297, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_27 :
    m5b_23a_odBoxOk 3
      ⟨299, 301, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_28 :
    m5b_23a_odBoxOk 3
      ⟨301, 303, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_29 :
    m5b_23a_odBoxOk 3
      ⟨303, 305, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_30 :
    m5b_23a_odBoxOk 3
      ⟨305, 307, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_31 :
    m5b_23a_odBoxOk 3
      ⟨307, 309, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_32 :
    m5b_23a_odBoxOk 3
      ⟨309, 311, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_33 :
    m5b_23a_odBoxOk 3
      ⟨311, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_34 :
    m5b_23a_odBoxOk 3
      ⟨315, 319, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_35 :
    m5b_23a_odBoxOk 3
      ⟨319, 323, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_36 :
    m5b_23a_odBoxOk 3
      ⟨323, 327, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_37 :
    m5b_23a_odBoxOk 3
      ⟨327, 331, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_38 :
    m5b_23a_odBoxOk 3
      ⟨331, 335, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_39 :
    m5b_23a_odBoxOk 3
      ⟨335, 339, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_40 :
    m5b_23a_odBoxOk 3
      ⟨339, 343, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_41 :
    m5b_23a_odBoxOk 3
      ⟨343, 347, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_42 :
    m5b_23a_odBoxOk 3
      ⟨347, 351, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_43 :
    m5b_23a_odBoxOk 3
      ⟨351, 355, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_44 :
    m5b_23a_odBoxOk 3
      ⟨355, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_45 :
    m5b_23a_odBoxOk 3
      ⟨363, 371, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_46 :
    m5b_23a_odBoxOk 3
      ⟨371, 379, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_47 :
    m5b_23a_odBoxOk 3
      ⟨379, 387, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_48 :
    m5b_23a_odBoxOk 3
      ⟨387, 395, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_49 :
    m5b_23a_odBoxOk 3
      ⟨395, 403, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_50 :
    m5b_23a_odBoxOk 3
      ⟨403, 411, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_51 :
    m5b_23a_odBoxOk 3
      ⟨411, 419, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_52 :
    m5b_23a_odBoxOk 3
      ⟨419, 427, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_53 :
    m5b_23a_odBoxOk 3
      ⟨427, 435, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_54 :
    m5b_23a_odBoxOk 3
      ⟨435, 443, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_55 :
    m5b_23a_odBoxOk 3
      ⟨443, 451, 64, 42, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_56 :
    m5b_23a_odBoxOk 3
      ⟨451, 467, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_57 :
    m5b_23a_odBoxOk 3
      ⟨467, 483, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_58 :
    m5b_23a_odBoxOk 3
      ⟨483, 499, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_59 :
    m5b_23a_odBoxOk 3
      ⟨499, 515, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_60 :
    m5b_23a_odBoxOk 3
      ⟨515, 531, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_61 :
    m5b_23a_odBoxOk 3
      ⟨531, 547, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_62 :
    m5b_23a_odBoxOk 3
      ⟨547, 563, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_63 :
    m5b_23a_odBoxOk 3
      ⟨563, 579, 64, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_64 :
    m5b_23a_odBoxOk 3
      ⟨579, 595, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_65 :
    m5b_23a_odBoxOk 3
      ⟨595, 611, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_66 :
    m5b_23a_odBoxOk 3
      ⟨611, 627, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_67 :
    m5b_23a_odBoxOk 3
      ⟨627, 643, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_68 :
    m5b_23a_odBoxOk 3
      ⟨643, 675, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_69 :
    m5b_23a_odBoxOk 3
      ⟨675, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_70 :
    m5b_23a_odBoxOk 3
      ⟨707, 739, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_71 :
    m5b_23a_odBoxOk 3
      ⟨739, 771, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_72 :
    m5b_23a_odBoxOk 3
      ⟨771, 803, 64, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_73 :
    m5b_23a_odBoxOk 3
      ⟨803, 835, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_74 :
    m5b_23a_odBoxOk 3
      ⟨835, 867, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_75 :
    m5b_23a_odBoxOk 3
      ⟨867, 899, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_76 :
    m5b_23a_odBoxOk 3
      ⟨899, 931, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_77 :
    m5b_23a_odBoxOk 3
      ⟨931, 963, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_78 :
    m5b_23a_odBoxOk 3
      ⟨963, 995, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_79 :
    m5b_23a_odBoxOk 3
      ⟨995, 1027, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_80 :
    m5b_23a_odBoxOk 3
      ⟨1027, 1091, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_81 :
    m5b_23a_odBoxOk 3
      ⟨1091, 1155, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_82 :
    m5b_23a_odBoxOk 3
      ⟨1155, 1219, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_83 :
    m5b_23a_odBoxOk 3
      ⟨1219, 1283, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_84 :
    m5b_23a_odBoxOk 3
      ⟨1283, 1347, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_85 :
    m5b_23a_odBoxOk 3
      ⟨1347, 1411, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_86 :
    m5b_23a_odBoxOk 3
      ⟨1411, 1475, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_87 :
    m5b_23a_odBoxOk 3
      ⟨1475, 1539, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_88 :
    m5b_23a_odBoxOk 3
      ⟨1539, 1603, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_89 :
    m5b_23a_odBoxOk 3
      ⟨1603, 1667, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_90 :
    m5b_23a_odBoxOk 3
      ⟨1667, 1731, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_91 :
    m5b_23a_odBoxOk 3
      ⟨1731, 1795, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_92 :
    m5b_23a_odBoxOk 3
      ⟨1795, 1923, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_93 :
    m5b_23a_odBoxOk 3
      ⟨1923, 2051, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_94 :
    m5b_23a_odBoxOk 3
      ⟨2051, 2179, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_95 :
    m5b_23a_odBoxOk 3
      ⟨2179, 2307, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_96 :
    m5b_23a_odBoxOk 3
      ⟨2307, 2435, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_97 :
    m5b_23a_odBoxOk 3
      ⟨2435, 2563, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_98 :
    m5b_23a_odBoxOk 3
      ⟨2563, 2691, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_99 :
    m5b_23a_odBoxOk 3
      ⟨2691, 2819, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_100 :
    m5b_23a_odBoxOk 3
      ⟨5638, 5891, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_101 :
    m5b_23a_odBoxOk 3
      ⟨5891, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_23a_pPos m5b_23a_pNeg m5b_23a_pPosCol m5b_23a_pNegCol
      1021 1024 2530 2535 2000 3
      48 1
      515 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_23a_pPos m5b_23a_pNeg m5b_23a_pPosCol m5b_23a_pNegCol
      1021 1024 2530 2535 2000 3
      48 1
      4 1 (m5b_23a_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_59 <|
  hr
private theorem m5b_23a_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_23a_pPos m5b_23a_pNeg m5b_23a_pPosCol m5b_23a_pNegCol
      1021 1024 2530 2535 2000 3
      48 1
      515 64 m5b_23a_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od3_101 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_23a_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_23a_pPos m5b_23a_pNeg m5b_23a_pPosCol m5b_23a_pNegCol
      1021 1024 2530 2535 2000 3
      48 1
      4 1 m5b_23a_od3_boxes = true :=
  m5b_23a_od3_ok_s0 <|
  m5b_23a_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
