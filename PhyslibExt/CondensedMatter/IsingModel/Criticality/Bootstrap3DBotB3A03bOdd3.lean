/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A03bCore

/-!
# Mixed Odd Chunk 3 for `[0.517,0.5184]x[1.221,1.224]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b3a_03b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_03b_od3_0 :
    b3a_03b_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_1 :
    b3a_03b_odBoxOk 3
      ⟨129, 131, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_2 :
    b3a_03b_odBoxOk 3
      ⟨131, 133, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_3 :
    b3a_03b_odBoxOk 3
      ⟨133, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_4 :
    b3a_03b_odBoxOk 3
      ⟨135, 137, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_5 :
    b3a_03b_odBoxOk 3
      ⟨137, 138, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_6 :
    b3a_03b_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_7 :
    b3a_03b_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_8 :
    b3a_03b_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_9 :
    b3a_03b_odBoxOk 3
      ⟨141, 142, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_10 :
    b3a_03b_odBoxOk 3
      ⟨142, 143, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_11 :
    b3a_03b_odBoxOk 3
      ⟨143, 144, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_12 :
    b3a_03b_odBoxOk 3
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_13 :
    b3a_03b_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_14 :
    b3a_03b_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_15 :
    b3a_03b_odBoxOk 3
      ⟨291, 293, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_16 :
    b3a_03b_odBoxOk 3
      ⟨293, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_17 :
    b3a_03b_odBoxOk 3
      ⟨295, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_18 :
    b3a_03b_odBoxOk 3
      ⟨297, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_19 :
    b3a_03b_odBoxOk 3
      ⟨299, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_20 :
    b3a_03b_odBoxOk 3
      ⟨301, 303, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_21 :
    b3a_03b_odBoxOk 3
      ⟨303, 305, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_22 :
    b3a_03b_odBoxOk 3
      ⟨305, 307, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_23 :
    b3a_03b_odBoxOk 3
      ⟨307, 309, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_24 :
    b3a_03b_odBoxOk 3
      ⟨309, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_25 :
    b3a_03b_odBoxOk 3
      ⟨313, 317, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_26 :
    b3a_03b_odBoxOk 3
      ⟨317, 321, 64, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_27 :
    b3a_03b_odBoxOk 3
      ⟨321, 325, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_28 :
    b3a_03b_odBoxOk 3
      ⟨325, 329, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_29 :
    b3a_03b_odBoxOk 3
      ⟨329, 333, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_30 :
    b3a_03b_odBoxOk 3
      ⟨333, 337, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_31 :
    b3a_03b_odBoxOk 3
      ⟨337, 341, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_32 :
    b3a_03b_odBoxOk 3
      ⟨341, 345, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_33 :
    b3a_03b_odBoxOk 3
      ⟨345, 353, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_34 :
    b3a_03b_odBoxOk 3
      ⟨353, 361, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_35 :
    b3a_03b_odBoxOk 3
      ⟨361, 369, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_36 :
    b3a_03b_odBoxOk 3
      ⟨369, 377, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_37 :
    b3a_03b_odBoxOk 3
      ⟨377, 385, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_38 :
    b3a_03b_odBoxOk 3
      ⟨385, 393, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_39 :
    b3a_03b_odBoxOk 3
      ⟨393, 401, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_40 :
    b3a_03b_odBoxOk 3
      ⟨401, 409, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_41 :
    b3a_03b_odBoxOk 3
      ⟨409, 417, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_42 :
    b3a_03b_odBoxOk 3
      ⟨417, 425, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_43 :
    b3a_03b_odBoxOk 3
      ⟨425, 433, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_44 :
    b3a_03b_odBoxOk 3
      ⟨433, 441, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_45 :
    b3a_03b_odBoxOk 3
      ⟨441, 449, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_46 :
    b3a_03b_odBoxOk 3
      ⟨449, 457, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_47 :
    b3a_03b_odBoxOk 3
      ⟨457, 465, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_48 :
    b3a_03b_odBoxOk 3
      ⟨465, 473, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_49 :
    b3a_03b_odBoxOk 3
      ⟨473, 481, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_50 :
    b3a_03b_odBoxOk 3
      ⟨481, 489, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_51 :
    b3a_03b_odBoxOk 3
      ⟨489, 497, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_52 :
    b3a_03b_odBoxOk 3
      ⟨497, 505, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_53 :
    b3a_03b_odBoxOk 3
      ⟨505, 513, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_54 :
    b3a_03b_odBoxOk 3
      ⟨513, 521, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_55 :
    b3a_03b_odBoxOk 3
      ⟨521, 529, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_56 :
    b3a_03b_odBoxOk 3
      ⟨529, 537, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_57 :
    b3a_03b_odBoxOk 3
      ⟨537, 545, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_58 :
    b3a_03b_odBoxOk 3
      ⟨545, 553, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_59 :
    b3a_03b_odBoxOk 3
      ⟨553, 561, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_60 :
    b3a_03b_odBoxOk 3
      ⟨561, 569, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_61 :
    b3a_03b_odBoxOk 3
      ⟨569, 577, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_62 :
    b3a_03b_odBoxOk 3
      ⟨577, 585, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_63 :
    b3a_03b_odBoxOk 3
      ⟨585, 593, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_64 :
    b3a_03b_odBoxOk 3
      ⟨593, 601, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_65 :
    b3a_03b_odBoxOk 3
      ⟨601, 609, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_66 :
    b3a_03b_odBoxOk 3
      ⟨609, 617, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_67 :
    b3a_03b_odBoxOk 3
      ⟨617, 625, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_68 :
    b3a_03b_odBoxOk 3
      ⟨625, 633, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_69 :
    b3a_03b_odBoxOk 3
      ⟨633, 641, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_70 :
    b3a_03b_odBoxOk 3
      ⟨641, 649, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_71 :
    b3a_03b_odBoxOk 3
      ⟨649, 665, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_72 :
    b3a_03b_odBoxOk 3
      ⟨665, 681, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_73 :
    b3a_03b_odBoxOk 3
      ⟨681, 697, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_74 :
    b3a_03b_odBoxOk 3
      ⟨697, 713, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_75 :
    b3a_03b_odBoxOk 3
      ⟨713, 729, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_76 :
    b3a_03b_odBoxOk 3
      ⟨729, 745, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_77 :
    b3a_03b_odBoxOk 3
      ⟨745, 761, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_78 :
    b3a_03b_odBoxOk 3
      ⟨761, 777, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_79 :
    b3a_03b_odBoxOk 3
      ⟨777, 793, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_80 :
    b3a_03b_odBoxOk 3
      ⟨793, 809, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_81 :
    b3a_03b_odBoxOk 3
      ⟨809, 825, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_82 :
    b3a_03b_odBoxOk 3
      ⟨825, 857, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_83 :
    b3a_03b_odBoxOk 3
      ⟨857, 889, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_84 :
    b3a_03b_odBoxOk 3
      ⟨889, 921, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_85 :
    b3a_03b_odBoxOk 3
      ⟨921, 953, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_86 :
    b3a_03b_odBoxOk 3
      ⟨953, 985, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_87 :
    b3a_03b_odBoxOk 3
      ⟨985, 1017, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_88 :
    b3a_03b_odBoxOk 3
      ⟨1017, 1049, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_89 :
    b3a_03b_odBoxOk 3
      ⟨1049, 1081, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_90 :
    b3a_03b_odBoxOk 3
      ⟨1081, 1113, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_91 :
    b3a_03b_odBoxOk 3
      ⟨1113, 1145, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_92 :
    b3a_03b_odBoxOk 3
      ⟨1145, 1209, 64, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_93 :
    b3a_03b_odBoxOk 3
      ⟨1209, 1273, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_94 :
    b3a_03b_odBoxOk 3
      ⟨1273, 1337, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_95 :
    b3a_03b_odBoxOk 3
      ⟨1337, 1401, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_96 :
    b3a_03b_odBoxOk 3
      ⟨1401, 1465, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_97 :
    b3a_03b_odBoxOk 3
      ⟨1465, 1529, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_98 :
    b3a_03b_odBoxOk 3
      ⟨1529, 1593, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_99 :
    b3a_03b_odBoxOk 3
      ⟨1593, 1657, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_100 :
    b3a_03b_odBoxOk 3
      ⟨1657, 1721, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_101 :
    b3a_03b_odBoxOk 3
      ⟨1721, 1785, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_102 :
    b3a_03b_odBoxOk 3
      ⟨1785, 1849, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_103 :
    b3a_03b_odBoxOk 3
      ⟨1849, 1977, 64, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_104 :
    b3a_03b_odBoxOk 3
      ⟨1977, 2105, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_105 :
    b3a_03b_odBoxOk 3
      ⟨2105, 2233, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_106 :
    b3a_03b_odBoxOk 3
      ⟨2233, 2361, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_107 :
    b3a_03b_odBoxOk 3
      ⟨2361, 2489, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_108 :
    b3a_03b_odBoxOk 3
      ⟨2489, 2617, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_109 :
    b3a_03b_odBoxOk 3
      ⟨2617, 2745, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_110 :
    b3a_03b_odBoxOk 3
      ⟨2745, 2873, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_111 :
    b3a_03b_odBoxOk 3
      ⟨2873, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_03b_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_03b_pPos b3a_03b_pNeg b3a_03b_pPosCol b3a_03b_pNegCol
      2585 2592 6105 6120 5000 3
      48 1
      561 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_03b_pPos b3a_03b_pNeg b3a_03b_pPosCol b3a_03b_pNegCol
      2585 2592 6105 6120 5000 3
      48 1
      4 1 (b3a_03b_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_59 <|
  hr
private theorem b3a_03b_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_03b_pPos b3a_03b_pNeg b3a_03b_pPosCol b3a_03b_pNegCol
      2585 2592 6105 6120 5000 3
      48 1
      561 64 b3a_03b_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_03b_od3_111 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3a_03b_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_03b_pPos b3a_03b_pNeg b3a_03b_pPosCol b3a_03b_pNegCol
      2585 2592 6105 6120 5000 3
      48 1
      4 1 b3a_03b_od3_boxes = true :=
  b3a_03b_od3_ok_s0 <|
  b3a_03b_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
