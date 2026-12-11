/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1300Core

/-!
# Mixed Odd Chunk 3 for `[0.515,0.516]x[1.408,1.4085]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t13_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t13_00_od3_0 :
    m9t13_00_odBoxOk 3
      ⟨64, 65, 16, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_1 :
    m9t13_00_odBoxOk 3
      ⟨65, 66, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_2 :
    m9t13_00_odBoxOk 3
      ⟨66, 67, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_3 :
    m9t13_00_odBoxOk 3
      ⟨67, 68, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_4 :
    m9t13_00_odBoxOk 3
      ⟨68, 69, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_5 :
    m9t13_00_odBoxOk 3
      ⟨69, 70, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_6 :
    m9t13_00_odBoxOk 3
      ⟨140, 141, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_7 :
    m9t13_00_odBoxOk 3
      ⟨141, 142, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_8 :
    m9t13_00_odBoxOk 3
      ⟨142, 143, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_9 :
    m9t13_00_odBoxOk 3
      ⟨143, 144, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_10 :
    m9t13_00_odBoxOk 3
      ⟨288, 289, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_11 :
    m9t13_00_odBoxOk 3
      ⟨289, 290, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_12 :
    m9t13_00_odBoxOk 3
      ⟨290, 291, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_13 :
    m9t13_00_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_14 :
    m9t13_00_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_15 :
    m9t13_00_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_16 :
    m9t13_00_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_17 :
    m9t13_00_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_18 :
    m9t13_00_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_19 :
    m9t13_00_odBoxOk 3
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_20 :
    m9t13_00_odBoxOk 3
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_21 :
    m9t13_00_odBoxOk 3
      ⟨299, 300, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_22 :
    m9t13_00_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_23 :
    m9t13_00_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_24 :
    m9t13_00_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_25 :
    m9t13_00_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_26 :
    m9t13_00_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_27 :
    m9t13_00_odBoxOk 3
      ⟨305, 306, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_28 :
    m9t13_00_odBoxOk 3
      ⟨153, 154, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_29 :
    m9t13_00_odBoxOk 3
      ⟨154, 155, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_30 :
    m9t13_00_odBoxOk 3
      ⟨155, 156, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_31 :
    m9t13_00_odBoxOk 3
      ⟨156, 157, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_32 :
    m9t13_00_odBoxOk 3
      ⟨157, 158, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_33 :
    m9t13_00_odBoxOk 3
      ⟨158, 159, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_34 :
    m9t13_00_odBoxOk 3
      ⟨159, 161, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_35 :
    m9t13_00_odBoxOk 3
      ⟨161, 163, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_36 :
    m9t13_00_odBoxOk 3
      ⟨163, 165, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_37 :
    m9t13_00_odBoxOk 3
      ⟨165, 167, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_38 :
    m9t13_00_odBoxOk 3
      ⟨167, 169, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_39 :
    m9t13_00_odBoxOk 3
      ⟨169, 171, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_40 :
    m9t13_00_odBoxOk 3
      ⟨171, 173, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_41 :
    m9t13_00_odBoxOk 3
      ⟨173, 177, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_42 :
    m9t13_00_odBoxOk 3
      ⟨177, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_43 :
    m9t13_00_odBoxOk 3
      ⟨181, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_44 :
    m9t13_00_odBoxOk 3
      ⟨185, 189, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_45 :
    m9t13_00_odBoxOk 3
      ⟨189, 193, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_46 :
    m9t13_00_odBoxOk 3
      ⟨193, 197, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_47 :
    m9t13_00_odBoxOk 3
      ⟨197, 201, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_48 :
    m9t13_00_odBoxOk 3
      ⟨201, 205, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_49 :
    m9t13_00_odBoxOk 3
      ⟨205, 209, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_50 :
    m9t13_00_odBoxOk 3
      ⟨209, 213, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_51 :
    m9t13_00_odBoxOk 3
      ⟨213, 217, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_52 :
    m9t13_00_odBoxOk 3
      ⟨217, 225, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_53 :
    m9t13_00_odBoxOk 3
      ⟨225, 233, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_54 :
    m9t13_00_odBoxOk 3
      ⟨233, 241, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_55 :
    m9t13_00_odBoxOk 3
      ⟨241, 249, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_56 :
    m9t13_00_odBoxOk 3
      ⟨249, 257, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_57 :
    m9t13_00_odBoxOk 3
      ⟨257, 265, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_58 :
    m9t13_00_odBoxOk 3
      ⟨265, 273, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_59 :
    m9t13_00_odBoxOk 3
      ⟨273, 281, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_60 :
    m9t13_00_odBoxOk 3
      ⟨281, 289, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_61 :
    m9t13_00_odBoxOk 3
      ⟨289, 297, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_62 :
    m9t13_00_odBoxOk 3
      ⟨297, 305, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_63 :
    m9t13_00_odBoxOk 3
      ⟨305, 313, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_64 :
    m9t13_00_odBoxOk 3
      ⟨313, 321, 32, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_65 :
    m9t13_00_odBoxOk 3
      ⟨321, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_66 :
    m9t13_00_odBoxOk 3
      ⟨337, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_67 :
    m9t13_00_odBoxOk 3
      ⟨353, 369, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_68 :
    m9t13_00_odBoxOk 3
      ⟨369, 385, 32, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_69 :
    m9t13_00_odBoxOk 3
      ⟨385, 401, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_70 :
    m9t13_00_odBoxOk 3
      ⟨401, 417, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_71 :
    m9t13_00_odBoxOk 3
      ⟨417, 433, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_72 :
    m9t13_00_odBoxOk 3
      ⟨433, 449, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_73 :
    m9t13_00_odBoxOk 3
      ⟨449, 465, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_74 :
    m9t13_00_odBoxOk 3
      ⟨465, 481, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_75 :
    m9t13_00_odBoxOk 3
      ⟨481, 513, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_76 :
    m9t13_00_odBoxOk 3
      ⟨513, 545, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_77 :
    m9t13_00_odBoxOk 3
      ⟨545, 577, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_78 :
    m9t13_00_odBoxOk 3
      ⟨577, 609, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_79 :
    m9t13_00_odBoxOk 3
      ⟨609, 641, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_80 :
    m9t13_00_odBoxOk 3
      ⟨641, 673, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_81 :
    m9t13_00_odBoxOk 3
      ⟨673, 705, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_82 :
    m9t13_00_odBoxOk 3
      ⟨705, 737, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_83 :
    m9t13_00_odBoxOk 3
      ⟨737, 769, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_84 :
    m9t13_00_odBoxOk 3
      ⟨769, 833, 32, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_85 :
    m9t13_00_odBoxOk 3
      ⟨833, 897, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_86 :
    m9t13_00_odBoxOk 3
      ⟨897, 961, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_87 :
    m9t13_00_odBoxOk 3
      ⟨961, 1025, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_88 :
    m9t13_00_odBoxOk 3
      ⟨1025, 1089, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_89 :
    m9t13_00_odBoxOk 3
      ⟨1089, 1153, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_90 :
    m9t13_00_odBoxOk 3
      ⟨1153, 1217, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_91 :
    m9t13_00_odBoxOk 3
      ⟨1217, 1281, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_92 :
    m9t13_00_odBoxOk 3
      ⟨1281, 1345, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_93 :
    m9t13_00_odBoxOk 3
      ⟨1345, 1473, 32, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_94 :
    m9t13_00_odBoxOk 3
      ⟨1473, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_00_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_00_pPos m9t13_00_pNeg m9t13_00_pPosCol m9t13_00_pNegCol
      1030 1032 2816 2817 2000 3
      48 1
      281 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_00_pPos m9t13_00_pNeg m9t13_00_pPosCol m9t13_00_pNegCol
      1030 1032 2816 2817 2000 3
      48 1
      4 1 (m9t13_00_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_59 <|
  hr
private theorem m9t13_00_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_00_pPos m9t13_00_pNeg m9t13_00_pPosCol m9t13_00_pNegCol
      1030 1032 2816 2817 2000 3
      48 1
      281 32 m9t13_00_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_00_od3_94 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t13_00_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_00_pPos m9t13_00_pNeg m9t13_00_pPosCol m9t13_00_pNegCol
      1030 1032 2816 2817 2000 3
      48 1
      4 1 m9t13_00_od3_boxes = true :=
  m9t13_00_od3_ok_s0 <|
  m9t13_00_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
