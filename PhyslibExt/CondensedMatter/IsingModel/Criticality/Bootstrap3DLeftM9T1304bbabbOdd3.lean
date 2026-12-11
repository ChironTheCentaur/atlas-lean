/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1304bbabbCore

/-!
# Mixed Odd Chunk 3 for `[0.516875,0.517]x[1.408125,1.40825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t13_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t13_04bbabb_od3_0 :
    m9t13_04bbabb_odBoxOk 3
      ⟨64, 65, 16, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_1 :
    m9t13_04bbabb_odBoxOk 3
      ⟨65, 66, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_2 :
    m9t13_04bbabb_odBoxOk 3
      ⟨66, 67, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_3 :
    m9t13_04bbabb_odBoxOk 3
      ⟨67, 68, 16, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_4 :
    m9t13_04bbabb_odBoxOk 3
      ⟨68, 69, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_5 :
    m9t13_04bbabb_odBoxOk 3
      ⟨69, 70, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_6 :
    m9t13_04bbabb_odBoxOk 3
      ⟨140, 141, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_7 :
    m9t13_04bbabb_odBoxOk 3
      ⟨141, 142, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_8 :
    m9t13_04bbabb_odBoxOk 3
      ⟨142, 143, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_9 :
    m9t13_04bbabb_odBoxOk 3
      ⟨143, 144, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_10 :
    m9t13_04bbabb_odBoxOk 3
      ⟨288, 289, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_11 :
    m9t13_04bbabb_odBoxOk 3
      ⟨289, 290, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_12 :
    m9t13_04bbabb_odBoxOk 3
      ⟨290, 291, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_13 :
    m9t13_04bbabb_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_14 :
    m9t13_04bbabb_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_15 :
    m9t13_04bbabb_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_16 :
    m9t13_04bbabb_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_17 :
    m9t13_04bbabb_odBoxOk 3
      ⟨295, 296, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_18 :
    m9t13_04bbabb_odBoxOk 3
      ⟨296, 297, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_19 :
    m9t13_04bbabb_odBoxOk 3
      ⟨594, 595, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_20 :
    m9t13_04bbabb_odBoxOk 3
      ⟨595, 596, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_21 :
    m9t13_04bbabb_odBoxOk 3
      ⟨596, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_22 :
    m9t13_04bbabb_odBoxOk 3
      ⟨597, 598, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_23 :
    m9t13_04bbabb_odBoxOk 3
      ⟨598, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_24 :
    m9t13_04bbabb_odBoxOk 3
      ⟨599, 600, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_25 :
    m9t13_04bbabb_odBoxOk 3
      ⟨600, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_26 :
    m9t13_04bbabb_odBoxOk 3
      ⟨601, 602, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_27 :
    m9t13_04bbabb_odBoxOk 3
      ⟨301, 302, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_28 :
    m9t13_04bbabb_odBoxOk 3
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_29 :
    m9t13_04bbabb_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_30 :
    m9t13_04bbabb_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_31 :
    m9t13_04bbabb_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_32 :
    m9t13_04bbabb_odBoxOk 3
      ⟨306, 307, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_33 :
    m9t13_04bbabb_odBoxOk 3
      ⟨307, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_34 :
    m9t13_04bbabb_odBoxOk 3
      ⟨309, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_35 :
    m9t13_04bbabb_odBoxOk 3
      ⟨311, 313, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_36 :
    m9t13_04bbabb_odBoxOk 3
      ⟨313, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_37 :
    m9t13_04bbabb_odBoxOk 3
      ⟨315, 317, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_38 :
    m9t13_04bbabb_odBoxOk 3
      ⟨317, 319, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_39 :
    m9t13_04bbabb_odBoxOk 3
      ⟨319, 323, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_40 :
    m9t13_04bbabb_odBoxOk 3
      ⟨323, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_41 :
    m9t13_04bbabb_odBoxOk 3
      ⟨327, 331, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_42 :
    m9t13_04bbabb_odBoxOk 3
      ⟨331, 335, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_43 :
    m9t13_04bbabb_odBoxOk 3
      ⟨335, 339, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_44 :
    m9t13_04bbabb_odBoxOk 3
      ⟨339, 343, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_45 :
    m9t13_04bbabb_odBoxOk 3
      ⟨343, 347, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_46 :
    m9t13_04bbabb_odBoxOk 3
      ⟨347, 355, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_47 :
    m9t13_04bbabb_odBoxOk 3
      ⟨355, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_48 :
    m9t13_04bbabb_odBoxOk 3
      ⟨363, 371, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_49 :
    m9t13_04bbabb_odBoxOk 3
      ⟨371, 379, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_50 :
    m9t13_04bbabb_odBoxOk 3
      ⟨379, 387, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_51 :
    m9t13_04bbabb_odBoxOk 3
      ⟨387, 395, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_52 :
    m9t13_04bbabb_odBoxOk 3
      ⟨395, 403, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_53 :
    m9t13_04bbabb_odBoxOk 3
      ⟨403, 411, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_54 :
    m9t13_04bbabb_odBoxOk 3
      ⟨411, 419, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_55 :
    m9t13_04bbabb_odBoxOk 3
      ⟨419, 427, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_56 :
    m9t13_04bbabb_odBoxOk 3
      ⟨427, 435, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_57 :
    m9t13_04bbabb_odBoxOk 3
      ⟨435, 451, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_58 :
    m9t13_04bbabb_odBoxOk 3
      ⟨451, 467, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_59 :
    m9t13_04bbabb_odBoxOk 3
      ⟨467, 483, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_60 :
    m9t13_04bbabb_odBoxOk 3
      ⟨483, 499, 64, 41, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_61 :
    m9t13_04bbabb_odBoxOk 3
      ⟨499, 515, 64, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_62 :
    m9t13_04bbabb_odBoxOk 3
      ⟨515, 531, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_63 :
    m9t13_04bbabb_odBoxOk 3
      ⟨531, 547, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_64 :
    m9t13_04bbabb_odBoxOk 3
      ⟨547, 563, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_65 :
    m9t13_04bbabb_odBoxOk 3
      ⟨563, 579, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_66 :
    m9t13_04bbabb_odBoxOk 3
      ⟨579, 595, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_67 :
    m9t13_04bbabb_odBoxOk 3
      ⟨595, 611, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_68 :
    m9t13_04bbabb_odBoxOk 3
      ⟨611, 627, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_69 :
    m9t13_04bbabb_odBoxOk 3
      ⟨627, 643, 64, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_70 :
    m9t13_04bbabb_odBoxOk 3
      ⟨643, 675, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_71 :
    m9t13_04bbabb_odBoxOk 3
      ⟨675, 707, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_72 :
    m9t13_04bbabb_odBoxOk 3
      ⟨707, 739, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_73 :
    m9t13_04bbabb_odBoxOk 3
      ⟨739, 771, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_74 :
    m9t13_04bbabb_odBoxOk 3
      ⟨771, 803, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_75 :
    m9t13_04bbabb_odBoxOk 3
      ⟨803, 835, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_76 :
    m9t13_04bbabb_odBoxOk 3
      ⟨835, 867, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_77 :
    m9t13_04bbabb_odBoxOk 3
      ⟨867, 899, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_78 :
    m9t13_04bbabb_odBoxOk 3
      ⟨899, 931, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_79 :
    m9t13_04bbabb_odBoxOk 3
      ⟨931, 963, 64, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_80 :
    m9t13_04bbabb_odBoxOk 3
      ⟨963, 1027, 64, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_81 :
    m9t13_04bbabb_odBoxOk 3
      ⟨1027, 1091, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_82 :
    m9t13_04bbabb_odBoxOk 3
      ⟨1091, 1155, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_83 :
    m9t13_04bbabb_odBoxOk 3
      ⟨1155, 1219, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_84 :
    m9t13_04bbabb_odBoxOk 3
      ⟨1219, 1283, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_85 :
    m9t13_04bbabb_odBoxOk 3
      ⟨1283, 1347, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_86 :
    m9t13_04bbabb_odBoxOk 3
      ⟨1347, 1411, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_87 :
    m9t13_04bbabb_odBoxOk 3
      ⟨1411, 1475, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_88 :
    m9t13_04bbabb_odBoxOk 3
      ⟨1475, 1539, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_89 :
    m9t13_04bbabb_odBoxOk 3
      ⟨1539, 1667, 64, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_90 :
    m9t13_04bbabb_odBoxOk 3
      ⟨1667, 1795, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_91 :
    m9t13_04bbabb_odBoxOk 3
      ⟨1795, 1923, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_92 :
    m9t13_04bbabb_odBoxOk 3
      ⟨1923, 2051, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_93 :
    m9t13_04bbabb_odBoxOk 3
      ⟨2051, 2179, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_94 :
    m9t13_04bbabb_odBoxOk 3
      ⟨2179, 2307, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_95 :
    m9t13_04bbabb_odBoxOk 3
      ⟨2307, 2435, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_96 :
    m9t13_04bbabb_odBoxOk 3
      ⟨2435, 2563, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_97 :
    m9t13_04bbabb_odBoxOk 3
      ⟨2563, 2691, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_98 :
    m9t13_04bbabb_odBoxOk 3
      ⟨2691, 2947, 64, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_99 :
    m9t13_04bbabb_odBoxOk 3
      ⟨2947, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbabb_pPos m9t13_04bbabb_pNeg m9t13_04bbabb_pPosCol m9t13_04bbabb_pNegCol
      4135 4136 11265 11266 8000 3
      48 1
      483 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbabb_pPos m9t13_04bbabb_pNeg m9t13_04bbabb_pPosCol m9t13_04bbabb_pNegCol
      4135 4136 11265 11266 8000 3
      48 1
      4 1 (m9t13_04bbabb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_59 <|
  hr
private theorem m9t13_04bbabb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbabb_pPos m9t13_04bbabb_pNeg m9t13_04bbabb_pPosCol m9t13_04bbabb_pNegCol
      4135 4136 11265 11266 8000 3
      48 1
      483 64 m9t13_04bbabb_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od3_99 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t13_04bbabb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbabb_pPos m9t13_04bbabb_pNeg m9t13_04bbabb_pPosCol m9t13_04bbabb_pNegCol
      4135 4136 11265 11266 8000 3
      48 1
      4 1 m9t13_04bbabb_od3_boxes = true :=
  m9t13_04bbabb_od3_ok_s0 <|
  m9t13_04bbabb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
