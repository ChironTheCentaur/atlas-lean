/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba10abbCore

/-!
# Mixed Odd Chunk 3 for `[0.51425,0.515]x[1.29625,1.2975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7ba_10abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_10abb_od3_0 :
    m7ba_10abb_odBoxOk 3
      ⟨64, 65, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_1 :
    m7ba_10abb_odBoxOk 3
      ⟨130, 131, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_2 :
    m7ba_10abb_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_3 :
    m7ba_10abb_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_4 :
    m7ba_10abb_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_5 :
    m7ba_10abb_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_6 :
    m7ba_10abb_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_7 :
    m7ba_10abb_odBoxOk 3
      ⟨136, 137, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_8 :
    m7ba_10abb_odBoxOk 3
      ⟨137, 138, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_9 :
    m7ba_10abb_odBoxOk 3
      ⟨138, 139, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_10 :
    m7ba_10abb_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_11 :
    m7ba_10abb_odBoxOk 3
      ⟨140, 141, 32, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_12 :
    m7ba_10abb_odBoxOk 3
      ⟨141, 142, 32, 44, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_13 :
    m7ba_10abb_odBoxOk 3
      ⟨142, 143, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_14 :
    m7ba_10abb_odBoxOk 3
      ⟨143, 144, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_15 :
    m7ba_10abb_odBoxOk 3
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_16 :
    m7ba_10abb_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_17 :
    m7ba_10abb_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_18 :
    m7ba_10abb_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_19 :
    m7ba_10abb_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_20 :
    m7ba_10abb_odBoxOk 3
      ⟨293, 294, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_21 :
    m7ba_10abb_odBoxOk 3
      ⟨294, 295, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_22 :
    m7ba_10abb_odBoxOk 3
      ⟨295, 297, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_23 :
    m7ba_10abb_odBoxOk 3
      ⟨297, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_24 :
    m7ba_10abb_odBoxOk 3
      ⟨299, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_25 :
    m7ba_10abb_odBoxOk 3
      ⟨301, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_26 :
    m7ba_10abb_odBoxOk 3
      ⟨303, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_27 :
    m7ba_10abb_odBoxOk 3
      ⟨305, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_28 :
    m7ba_10abb_odBoxOk 3
      ⟨307, 309, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_29 :
    m7ba_10abb_odBoxOk 3
      ⟨309, 311, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_30 :
    m7ba_10abb_odBoxOk 3
      ⟨311, 313, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_31 :
    m7ba_10abb_odBoxOk 3
      ⟨313, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_32 :
    m7ba_10abb_odBoxOk 3
      ⟨315, 317, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_33 :
    m7ba_10abb_odBoxOk 3
      ⟨317, 319, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_34 :
    m7ba_10abb_odBoxOk 3
      ⟨319, 321, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_35 :
    m7ba_10abb_odBoxOk 3
      ⟨321, 323, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_36 :
    m7ba_10abb_odBoxOk 3
      ⟨323, 325, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_37 :
    m7ba_10abb_odBoxOk 3
      ⟨325, 327, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_38 :
    m7ba_10abb_odBoxOk 3
      ⟨327, 329, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_39 :
    m7ba_10abb_odBoxOk 3
      ⟨329, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_40 :
    m7ba_10abb_odBoxOk 3
      ⟨333, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_41 :
    m7ba_10abb_odBoxOk 3
      ⟨337, 341, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_42 :
    m7ba_10abb_odBoxOk 3
      ⟨341, 345, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_43 :
    m7ba_10abb_odBoxOk 3
      ⟨345, 349, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_44 :
    m7ba_10abb_odBoxOk 3
      ⟨349, 353, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_45 :
    m7ba_10abb_odBoxOk 3
      ⟨353, 357, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_46 :
    m7ba_10abb_odBoxOk 3
      ⟨357, 361, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_47 :
    m7ba_10abb_odBoxOk 3
      ⟨361, 365, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_48 :
    m7ba_10abb_odBoxOk 3
      ⟨365, 369, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_49 :
    m7ba_10abb_odBoxOk 3
      ⟨369, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_50 :
    m7ba_10abb_odBoxOk 3
      ⟨377, 385, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_51 :
    m7ba_10abb_odBoxOk 3
      ⟨385, 393, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_52 :
    m7ba_10abb_odBoxOk 3
      ⟨393, 401, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_53 :
    m7ba_10abb_odBoxOk 3
      ⟨401, 409, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_54 :
    m7ba_10abb_odBoxOk 3
      ⟨409, 417, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_55 :
    m7ba_10abb_odBoxOk 3
      ⟨417, 425, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_56 :
    m7ba_10abb_odBoxOk 3
      ⟨425, 433, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_57 :
    m7ba_10abb_odBoxOk 3
      ⟨433, 441, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_58 :
    m7ba_10abb_odBoxOk 3
      ⟨441, 449, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_59 :
    m7ba_10abb_odBoxOk 3
      ⟨449, 465, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_60 :
    m7ba_10abb_odBoxOk 3
      ⟨465, 481, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_61 :
    m7ba_10abb_odBoxOk 3
      ⟨481, 497, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_62 :
    m7ba_10abb_odBoxOk 3
      ⟨497, 513, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_63 :
    m7ba_10abb_odBoxOk 3
      ⟨513, 529, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_64 :
    m7ba_10abb_odBoxOk 3
      ⟨529, 545, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_65 :
    m7ba_10abb_odBoxOk 3
      ⟨545, 561, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_66 :
    m7ba_10abb_odBoxOk 3
      ⟨561, 577, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_67 :
    m7ba_10abb_odBoxOk 3
      ⟨577, 593, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_68 :
    m7ba_10abb_odBoxOk 3
      ⟨593, 609, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_69 :
    m7ba_10abb_odBoxOk 3
      ⟨609, 625, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_70 :
    m7ba_10abb_odBoxOk 3
      ⟨625, 641, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_71 :
    m7ba_10abb_odBoxOk 3
      ⟨641, 657, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_72 :
    m7ba_10abb_odBoxOk 3
      ⟨657, 673, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_73 :
    m7ba_10abb_odBoxOk 3
      ⟨673, 689, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_74 :
    m7ba_10abb_odBoxOk 3
      ⟨689, 705, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_75 :
    m7ba_10abb_odBoxOk 3
      ⟨705, 737, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_76 :
    m7ba_10abb_odBoxOk 3
      ⟨737, 769, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_77 :
    m7ba_10abb_odBoxOk 3
      ⟨769, 801, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_78 :
    m7ba_10abb_odBoxOk 3
      ⟨801, 833, 64, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_79 :
    m7ba_10abb_odBoxOk 3
      ⟨833, 865, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_80 :
    m7ba_10abb_odBoxOk 3
      ⟨865, 897, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_81 :
    m7ba_10abb_odBoxOk 3
      ⟨897, 929, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_82 :
    m7ba_10abb_odBoxOk 3
      ⟨929, 961, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_83 :
    m7ba_10abb_odBoxOk 3
      ⟨961, 993, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_84 :
    m7ba_10abb_odBoxOk 3
      ⟨993, 1025, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_85 :
    m7ba_10abb_odBoxOk 3
      ⟨1025, 1057, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_86 :
    m7ba_10abb_odBoxOk 3
      ⟨1057, 1089, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_87 :
    m7ba_10abb_odBoxOk 3
      ⟨1089, 1121, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_88 :
    m7ba_10abb_odBoxOk 3
      ⟨1121, 1153, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_89 :
    m7ba_10abb_odBoxOk 3
      ⟨1153, 1185, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_90 :
    m7ba_10abb_odBoxOk 3
      ⟨1185, 1217, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_91 :
    m7ba_10abb_odBoxOk 3
      ⟨1217, 1281, 64, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_92 :
    m7ba_10abb_odBoxOk 3
      ⟨1281, 1345, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_93 :
    m7ba_10abb_odBoxOk 3
      ⟨1345, 1409, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_94 :
    m7ba_10abb_odBoxOk 3
      ⟨1409, 1473, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_95 :
    m7ba_10abb_odBoxOk 3
      ⟨1473, 1537, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_96 :
    m7ba_10abb_odBoxOk 3
      ⟨1537, 1601, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_97 :
    m7ba_10abb_odBoxOk 3
      ⟨1601, 1665, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_98 :
    m7ba_10abb_odBoxOk 3
      ⟨1665, 1729, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_99 :
    m7ba_10abb_odBoxOk 3
      ⟨1729, 1793, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_100 :
    m7ba_10abb_odBoxOk 3
      ⟨1793, 1857, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_101 :
    m7ba_10abb_odBoxOk 3
      ⟨1857, 1921, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_102 :
    m7ba_10abb_odBoxOk 3
      ⟨1921, 1985, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_103 :
    m7ba_10abb_odBoxOk 3
      ⟨1985, 2049, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_104 :
    m7ba_10abb_odBoxOk 3
      ⟨2049, 2177, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_105 :
    m7ba_10abb_odBoxOk 3
      ⟨2177, 2305, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_106 :
    m7ba_10abb_odBoxOk 3
      ⟨2305, 2433, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_107 :
    m7ba_10abb_odBoxOk 3
      ⟨2433, 2561, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_108 :
    m7ba_10abb_odBoxOk 3
      ⟨2561, 2689, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_109 :
    m7ba_10abb_odBoxOk 3
      ⟨2689, 2817, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_110 :
    m7ba_10abb_odBoxOk 3
      ⟨5634, 5889, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_111 :
    m7ba_10abb_odBoxOk 3
      ⟨5889, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_10abb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_10abb_pPos m7ba_10abb_pNeg m7ba_10abb_pPosCol m7ba_10abb_pNegCol
      2057 2060 5185 5190 4000 3
      48 1
      465 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_10abb_pPos m7ba_10abb_pNeg m7ba_10abb_pPosCol m7ba_10abb_pNegCol
      2057 2060 5185 5190 4000 3
      48 1
      4 1 (m7ba_10abb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_59 <|
  hr
private theorem m7ba_10abb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_10abb_pPos m7ba_10abb_pNeg m7ba_10abb_pPosCol m7ba_10abb_pNegCol
      2057 2060 5185 5190 4000 3
      48 1
      465 64 m7ba_10abb_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_10abb_od3_111 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_10abb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_10abb_pPos m7ba_10abb_pNeg m7ba_10abb_pPosCol m7ba_10abb_pNegCol
      2057 2060 5185 5190 4000 3
      48 1
      4 1 m7ba_10abb_od3_boxes = true :=
  m7ba_10abb_od3_ok_s0 <|
  m7ba_10abb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
