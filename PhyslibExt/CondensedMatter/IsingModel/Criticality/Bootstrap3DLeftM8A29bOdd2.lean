/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A29bCore

/-!
# Mixed Odd Chunk 2 for `[0.516,0.517]x[1.2675,1.27]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m8a_29b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_29b_od2_0 :
    m8a_29b_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_1 :
    m8a_29b_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_2 :
    m8a_29b_odBoxOk 2
      ⟨50, 51, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_3 :
    m8a_29b_odBoxOk 2
      ⟨102, 103, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_4 :
    m8a_29b_odBoxOk 2
      ⟨103, 104, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_5 :
    m8a_29b_odBoxOk 2
      ⟨104, 105, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_6 :
    m8a_29b_odBoxOk 2
      ⟨105, 106, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_7 :
    m8a_29b_odBoxOk 2
      ⟨106, 107, 32, 45, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_8 :
    m8a_29b_odBoxOk 2
      ⟨214, 215, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_9 :
    m8a_29b_odBoxOk 2
      ⟨215, 216, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_10 :
    m8a_29b_odBoxOk 2
      ⟨216, 217, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_11 :
    m8a_29b_odBoxOk 2
      ⟨217, 218, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_12 :
    m8a_29b_odBoxOk 2
      ⟨218, 219, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_13 :
    m8a_29b_odBoxOk 2
      ⟨219, 220, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_14 :
    m8a_29b_odBoxOk 2
      ⟨110, 111, 32, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_15 :
    m8a_29b_odBoxOk 2
      ⟨111, 112, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_16 :
    m8a_29b_odBoxOk 2
      ⟨224, 225, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_17 :
    m8a_29b_odBoxOk 2
      ⟨225, 226, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_18 :
    m8a_29b_odBoxOk 2
      ⟨226, 227, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_19 :
    m8a_29b_odBoxOk 2
      ⟨227, 229, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_20 :
    m8a_29b_odBoxOk 2
      ⟨229, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_21 :
    m8a_29b_odBoxOk 2
      ⟨231, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_22 :
    m8a_29b_odBoxOk 2
      ⟨233, 235, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_23 :
    m8a_29b_odBoxOk 2
      ⟨235, 237, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_24 :
    m8a_29b_odBoxOk 2
      ⟨237, 239, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_25 :
    m8a_29b_odBoxOk 2
      ⟨239, 241, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_26 :
    m8a_29b_odBoxOk 2
      ⟨241, 243, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_27 :
    m8a_29b_odBoxOk 2
      ⟨243, 245, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_28 :
    m8a_29b_odBoxOk 2
      ⟨245, 247, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_29 :
    m8a_29b_odBoxOk 2
      ⟨247, 251, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_30 :
    m8a_29b_odBoxOk 2
      ⟨251, 255, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_31 :
    m8a_29b_odBoxOk 2
      ⟨255, 259, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_32 :
    m8a_29b_odBoxOk 2
      ⟨259, 263, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_33 :
    m8a_29b_odBoxOk 2
      ⟨263, 267, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_34 :
    m8a_29b_odBoxOk 2
      ⟨267, 271, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_35 :
    m8a_29b_odBoxOk 2
      ⟨271, 275, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_36 :
    m8a_29b_odBoxOk 2
      ⟨275, 279, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_37 :
    m8a_29b_odBoxOk 2
      ⟨279, 283, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_38 :
    m8a_29b_odBoxOk 2
      ⟨283, 287, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_39 :
    m8a_29b_odBoxOk 2
      ⟨287, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_40 :
    m8a_29b_odBoxOk 2
      ⟨291, 293, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_41 :
    m8a_29b_odBoxOk 2
      ⟨293, 295, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_42 :
    m8a_29b_odBoxOk 2
      ⟨295, 297, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_43 :
    m8a_29b_odBoxOk 2
      ⟨297, 299, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_44 :
    m8a_29b_odBoxOk 2
      ⟨299, 301, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_45 :
    m8a_29b_odBoxOk 2
      ⟨301, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_46 :
    m8a_29b_odBoxOk 2
      ⟨303, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_47 :
    m8a_29b_odBoxOk 2
      ⟨305, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_48 :
    m8a_29b_odBoxOk 2
      ⟨307, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_49 :
    m8a_29b_odBoxOk 2
      ⟨309, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_50 :
    m8a_29b_odBoxOk 2
      ⟨311, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_51 :
    m8a_29b_odBoxOk 2
      ⟨313, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_52 :
    m8a_29b_odBoxOk 2
      ⟨315, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_53 :
    m8a_29b_odBoxOk 2
      ⟨317, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_54 :
    m8a_29b_odBoxOk 2
      ⟨319, 321, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_55 :
    m8a_29b_odBoxOk 2
      ⟨321, 323, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_56 :
    m8a_29b_odBoxOk 2
      ⟨323, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_57 :
    m8a_29b_odBoxOk 2
      ⟨325, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_58 :
    m8a_29b_odBoxOk 2
      ⟨327, 331, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_59 :
    m8a_29b_odBoxOk 2
      ⟨331, 335, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_60 :
    m8a_29b_odBoxOk 2
      ⟨335, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_61 :
    m8a_29b_odBoxOk 2
      ⟨339, 343, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_62 :
    m8a_29b_odBoxOk 2
      ⟨343, 347, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_63 :
    m8a_29b_odBoxOk 2
      ⟨347, 351, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_64 :
    m8a_29b_odBoxOk 2
      ⟨351, 355, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_65 :
    m8a_29b_odBoxOk 2
      ⟨355, 363, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_66 :
    m8a_29b_odBoxOk 2
      ⟨363, 371, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_67 :
    m8a_29b_odBoxOk 2
      ⟨371, 379, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_68 :
    m8a_29b_odBoxOk 2
      ⟨379, 387, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_69 :
    m8a_29b_odBoxOk 2
      ⟨387, 395, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_70 :
    m8a_29b_odBoxOk 2
      ⟨395, 403, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_71 :
    m8a_29b_odBoxOk 2
      ⟨403, 411, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_72 :
    m8a_29b_odBoxOk 2
      ⟨411, 419, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_73 :
    m8a_29b_odBoxOk 2
      ⟨419, 435, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_74 :
    m8a_29b_odBoxOk 2
      ⟨435, 451, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_75 :
    m8a_29b_odBoxOk 2
      ⟨451, 467, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_76 :
    m8a_29b_odBoxOk 2
      ⟨467, 483, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_77 :
    m8a_29b_odBoxOk 2
      ⟨483, 499, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_78 :
    m8a_29b_odBoxOk 2
      ⟨499, 515, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_79 :
    m8a_29b_odBoxOk 2
      ⟨515, 531, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_80 :
    m8a_29b_odBoxOk 2
      ⟨531, 547, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_81 :
    m8a_29b_odBoxOk 2
      ⟨547, 563, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_82 :
    m8a_29b_odBoxOk 2
      ⟨563, 595, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_83 :
    m8a_29b_odBoxOk 2
      ⟨595, 627, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_84 :
    m8a_29b_odBoxOk 2
      ⟨627, 659, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_85 :
    m8a_29b_odBoxOk 2
      ⟨659, 691, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_86 :
    m8a_29b_odBoxOk 2
      ⟨691, 723, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_87 :
    m8a_29b_odBoxOk 2
      ⟨723, 755, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_88 :
    m8a_29b_odBoxOk 2
      ⟨755, 787, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_89 :
    m8a_29b_odBoxOk 2
      ⟨787, 819, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_90 :
    m8a_29b_odBoxOk 2
      ⟨819, 883, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_91 :
    m8a_29b_odBoxOk 2
      ⟨883, 947, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_92 :
    m8a_29b_odBoxOk 2
      ⟨947, 1011, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_93 :
    m8a_29b_odBoxOk 2
      ⟨1011, 1075, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_94 :
    m8a_29b_odBoxOk 2
      ⟨1075, 1139, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_95 :
    m8a_29b_odBoxOk 2
      ⟨1139, 1203, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_96 :
    m8a_29b_odBoxOk 2
      ⟨1203, 1267, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_97 :
    m8a_29b_odBoxOk 2
      ⟨1267, 1331, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_98 :
    m8a_29b_odBoxOk 2
      ⟨1331, 1459, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_99 :
    m8a_29b_odBoxOk 2
      ⟨1459, 1587, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_100 :
    m8a_29b_odBoxOk 2
      ⟨1587, 1715, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_101 :
    m8a_29b_odBoxOk 2
      ⟨1715, 1843, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_102 :
    m8a_29b_odBoxOk 2
      ⟨1843, 1971, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_103 :
    m8a_29b_odBoxOk 2
      ⟨1971, 2099, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_104 :
    m8a_29b_odBoxOk 2
      ⟨2099, 2227, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_105 :
    m8a_29b_odBoxOk 2
      ⟨2227, 2483, 64, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_106 :
    m8a_29b_odBoxOk 2
      ⟨2483, 2739, 64, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_107 :
    m8a_29b_odBoxOk 2
      ⟨2739, 2995, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_108 :
    m8a_29b_odBoxOk 2
      ⟨2995, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_29b_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_29b_pPos m8a_29b_pNeg m8a_29b_pPosCol m8a_29b_pNegCol
      1032 1034 2535 2540 2000 2
      48 1
      335 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_29b_pPos m8a_29b_pNeg m8a_29b_pPosCol m8a_29b_pNegCol
      1032 1034 2535 2540 2000 2
      48 1
      3 1 (m8a_29b_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_59 <|
  hr
private theorem m8a_29b_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_29b_pPos m8a_29b_pNeg m8a_29b_pPosCol m8a_29b_pNegCol
      1032 1034 2535 2540 2000 2
      48 1
      335 64 m8a_29b_od2_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_29b_od2_108 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8a_29b_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_29b_pPos m8a_29b_pNeg m8a_29b_pPosCol m8a_29b_pNegCol
      1032 1034 2535 2540 2000 2
      48 1
      3 1 m8a_29b_od2_boxes = true :=
  m8a_29b_od2_ok_s0 <|
  m8a_29b_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
