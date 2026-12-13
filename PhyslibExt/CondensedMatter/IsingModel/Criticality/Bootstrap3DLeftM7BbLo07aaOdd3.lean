/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo07aaCore

/-!
# Mixed Odd Chunk 3 for `[0.5135,0.51425]x[1.33875,1.340625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7bblo_07aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_07aa_od3_0 :
    m7bblo_07aa_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_1 :
    m7bblo_07aa_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_2 :
    m7bblo_07aa_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_3 :
    m7bblo_07aa_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_4 :
    m7bblo_07aa_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_5 :
    m7bblo_07aa_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_6 :
    m7bblo_07aa_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_7 :
    m7bblo_07aa_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_8 :
    m7bblo_07aa_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_9 :
    m7bblo_07aa_odBoxOk 3
      ⟨137, 138, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_10 :
    m7bblo_07aa_odBoxOk 3
      ⟨138, 139, 32, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_11 :
    m7bblo_07aa_odBoxOk 3
      ⟨139, 140, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_12 :
    m7bblo_07aa_odBoxOk 3
      ⟨280, 281, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_13 :
    m7bblo_07aa_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_14 :
    m7bblo_07aa_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_15 :
    m7bblo_07aa_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_16 :
    m7bblo_07aa_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_17 :
    m7bblo_07aa_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_18 :
    m7bblo_07aa_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_19 :
    m7bblo_07aa_odBoxOk 3
      ⟨287, 289, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_20 :
    m7bblo_07aa_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_21 :
    m7bblo_07aa_odBoxOk 3
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_22 :
    m7bblo_07aa_odBoxOk 3
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_23 :
    m7bblo_07aa_odBoxOk 3
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_24 :
    m7bblo_07aa_odBoxOk 3
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_25 :
    m7bblo_07aa_odBoxOk 3
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_26 :
    m7bblo_07aa_odBoxOk 3
      ⟨295, 296, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_27 :
    m7bblo_07aa_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_28 :
    m7bblo_07aa_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_29 :
    m7bblo_07aa_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_30 :
    m7bblo_07aa_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_31 :
    m7bblo_07aa_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_32 :
    m7bblo_07aa_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_33 :
    m7bblo_07aa_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_34 :
    m7bblo_07aa_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_35 :
    m7bblo_07aa_odBoxOk 3
      ⟨152, 153, 32, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_36 :
    m7bblo_07aa_odBoxOk 3
      ⟨153, 154, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_37 :
    m7bblo_07aa_odBoxOk 3
      ⟨154, 155, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_38 :
    m7bblo_07aa_odBoxOk 3
      ⟨155, 156, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_39 :
    m7bblo_07aa_odBoxOk 3
      ⟨156, 157, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_40 :
    m7bblo_07aa_odBoxOk 3
      ⟨157, 158, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_41 :
    m7bblo_07aa_odBoxOk 3
      ⟨158, 159, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_42 :
    m7bblo_07aa_odBoxOk 3
      ⟨159, 160, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_43 :
    m7bblo_07aa_odBoxOk 3
      ⟨160, 161, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_44 :
    m7bblo_07aa_odBoxOk 3
      ⟨161, 162, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_45 :
    m7bblo_07aa_odBoxOk 3
      ⟨162, 163, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_46 :
    m7bblo_07aa_odBoxOk 3
      ⟨163, 164, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_47 :
    m7bblo_07aa_odBoxOk 3
      ⟨164, 165, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_48 :
    m7bblo_07aa_odBoxOk 3
      ⟨165, 166, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_49 :
    m7bblo_07aa_odBoxOk 3
      ⟨166, 167, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_50 :
    m7bblo_07aa_odBoxOk 3
      ⟨167, 168, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_51 :
    m7bblo_07aa_odBoxOk 3
      ⟨168, 169, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_52 :
    m7bblo_07aa_odBoxOk 3
      ⟨169, 170, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_53 :
    m7bblo_07aa_odBoxOk 3
      ⟨85, 86, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_54 :
    m7bblo_07aa_odBoxOk 3
      ⟨86, 87, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_55 :
    m7bblo_07aa_odBoxOk 3
      ⟨87, 88, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_56 :
    m7bblo_07aa_odBoxOk 3
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_57 :
    m7bblo_07aa_odBoxOk 3
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_58 :
    m7bblo_07aa_odBoxOk 3
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_59 :
    m7bblo_07aa_odBoxOk 3
      ⟨91, 92, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_60 :
    m7bblo_07aa_odBoxOk 3
      ⟨92, 93, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_61 :
    m7bblo_07aa_odBoxOk 3
      ⟨93, 95, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_62 :
    m7bblo_07aa_odBoxOk 3
      ⟨95, 97, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_63 :
    m7bblo_07aa_odBoxOk 3
      ⟨97, 99, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_64 :
    m7bblo_07aa_odBoxOk 3
      ⟨99, 101, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_65 :
    m7bblo_07aa_odBoxOk 3
      ⟨101, 103, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_66 :
    m7bblo_07aa_odBoxOk 3
      ⟨103, 105, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_67 :
    m7bblo_07aa_odBoxOk 3
      ⟨105, 107, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_68 :
    m7bblo_07aa_odBoxOk 3
      ⟨107, 111, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_69 :
    m7bblo_07aa_odBoxOk 3
      ⟨111, 115, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_70 :
    m7bblo_07aa_odBoxOk 3
      ⟨115, 119, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_71 :
    m7bblo_07aa_odBoxOk 3
      ⟨119, 123, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_72 :
    m7bblo_07aa_odBoxOk 3
      ⟨123, 127, 16, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_73 :
    m7bblo_07aa_odBoxOk 3
      ⟨127, 131, 16, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_74 :
    m7bblo_07aa_odBoxOk 3
      ⟨131, 135, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_75 :
    m7bblo_07aa_odBoxOk 3
      ⟨135, 139, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_76 :
    m7bblo_07aa_odBoxOk 3
      ⟨139, 147, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_77 :
    m7bblo_07aa_odBoxOk 3
      ⟨147, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_78 :
    m7bblo_07aa_odBoxOk 3
      ⟨155, 163, 16, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_79 :
    m7bblo_07aa_odBoxOk 3
      ⟨163, 171, 16, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_80 :
    m7bblo_07aa_odBoxOk 3
      ⟨171, 179, 16, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_81 :
    m7bblo_07aa_odBoxOk 3
      ⟨179, 187, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_82 :
    m7bblo_07aa_odBoxOk 3
      ⟨187, 195, 16, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_83 :
    m7bblo_07aa_odBoxOk 3
      ⟨195, 203, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_84 :
    m7bblo_07aa_odBoxOk 3
      ⟨203, 219, 16, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_85 :
    m7bblo_07aa_odBoxOk 3
      ⟨219, 235, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_86 :
    m7bblo_07aa_odBoxOk 3
      ⟨235, 251, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_87 :
    m7bblo_07aa_odBoxOk 3
      ⟨251, 267, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_88 :
    m7bblo_07aa_odBoxOk 3
      ⟨267, 283, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_89 :
    m7bblo_07aa_odBoxOk 3
      ⟨283, 299, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_90 :
    m7bblo_07aa_odBoxOk 3
      ⟨299, 315, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_91 :
    m7bblo_07aa_odBoxOk 3
      ⟨315, 331, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_92 :
    m7bblo_07aa_odBoxOk 3
      ⟨331, 363, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_93 :
    m7bblo_07aa_odBoxOk 3
      ⟨363, 395, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_94 :
    m7bblo_07aa_odBoxOk 3
      ⟨395, 427, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_95 :
    m7bblo_07aa_odBoxOk 3
      ⟨427, 459, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_96 :
    m7bblo_07aa_odBoxOk 3
      ⟨459, 491, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_97 :
    m7bblo_07aa_odBoxOk 3
      ⟨491, 523, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_98 :
    m7bblo_07aa_odBoxOk 3
      ⟨523, 555, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_99 :
    m7bblo_07aa_odBoxOk 3
      ⟨555, 587, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_100 :
    m7bblo_07aa_odBoxOk 3
      ⟨587, 651, 16, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_101 :
    m7bblo_07aa_odBoxOk 3
      ⟨651, 715, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_102 :
    m7bblo_07aa_odBoxOk 3
      ⟨715, 768, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_07aa_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_07aa_pPos m7bblo_07aa_pNeg m7bblo_07aa_pPosCol m7bblo_07aa_pNegCol
      4108 4114 10710 10725 8000 3
      48 1
      92 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_07aa_pPos m7bblo_07aa_pNeg m7bblo_07aa_pPosCol m7bblo_07aa_pNegCol
      4108 4114 10710 10725 8000 3
      48 1
      4 1 (m7bblo_07aa_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_59 <|
  hr
private theorem m7bblo_07aa_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_07aa_pPos m7bblo_07aa_pNeg m7bblo_07aa_pPosCol m7bblo_07aa_pNegCol
      4108 4114 10710 10725 8000 3
      48 1
      92 16 m7bblo_07aa_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_07aa_od3_102 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bblo_07aa_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_07aa_pPos m7bblo_07aa_pNeg m7bblo_07aa_pPosCol m7bblo_07aa_pNegCol
      4108 4114 10710 10725 8000 3
      48 1
      4 1 m7bblo_07aa_od3_boxes = true :=
  m7bblo_07aa_od3_ok_s0 <|
  m7bblo_07aa_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
