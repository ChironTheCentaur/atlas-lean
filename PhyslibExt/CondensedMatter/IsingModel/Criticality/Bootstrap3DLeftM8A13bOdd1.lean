/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A13bCore

/-!
# Mixed Odd Chunk 1 for `[0.515,0.516]x[1.2675,1.27]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m8a_13b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_13b_od1_0 :
    m8a_13b_odBoxOk 1
      ⟨128, 129, 64, 46, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_1 :
    m8a_13b_odBoxOk 1
      ⟨129, 131, 64, 46, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_2 :
    m8a_13b_odBoxOk 1
      ⟨131, 133, 64, 46, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_3 :
    m8a_13b_odBoxOk 1
      ⟨133, 135, 64, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_4 :
    m8a_13b_odBoxOk 1
      ⟨135, 137, 64, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_5 :
    m8a_13b_odBoxOk 1
      ⟨137, 139, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_6 :
    m8a_13b_odBoxOk 1
      ⟨139, 141, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_7 :
    m8a_13b_odBoxOk 1
      ⟨141, 145, 64, 46, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_8 :
    m8a_13b_odBoxOk 1
      ⟨145, 149, 64, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_9 :
    m8a_13b_odBoxOk 1
      ⟨149, 153, 64, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_10 :
    m8a_13b_odBoxOk 1
      ⟨153, 157, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_11 :
    m8a_13b_odBoxOk 1
      ⟨157, 161, 64, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_12 :
    m8a_13b_odBoxOk 1
      ⟨161, 163, 64, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_13 :
    m8a_13b_odBoxOk 1
      ⟨163, 165, 64, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_14 :
    m8a_13b_odBoxOk 1
      ⟨165, 167, 64, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_15 :
    m8a_13b_odBoxOk 1
      ⟨167, 171, 64, 46, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_16 :
    m8a_13b_odBoxOk 1
      ⟨171, 175, 64, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_17 :
    m8a_13b_odBoxOk 1
      ⟨175, 179, 64, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_18 :
    m8a_13b_odBoxOk 1
      ⟨179, 183, 64, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_19 :
    m8a_13b_odBoxOk 1
      ⟨183, 187, 64, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_20 :
    m8a_13b_odBoxOk 1
      ⟨187, 191, 64, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_21 :
    m8a_13b_odBoxOk 1
      ⟨191, 195, 64, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_22 :
    m8a_13b_odBoxOk 1
      ⟨195, 199, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_23 :
    m8a_13b_odBoxOk 1
      ⟨199, 203, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_24 :
    m8a_13b_odBoxOk 1
      ⟨203, 207, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_25 :
    m8a_13b_odBoxOk 1
      ⟨207, 211, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_26 :
    m8a_13b_odBoxOk 1
      ⟨211, 215, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_27 :
    m8a_13b_odBoxOk 1
      ⟨215, 219, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_28 :
    m8a_13b_odBoxOk 1
      ⟨219, 227, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_29 :
    m8a_13b_odBoxOk 1
      ⟨227, 235, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_30 :
    m8a_13b_odBoxOk 1
      ⟨235, 243, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_31 :
    m8a_13b_odBoxOk 1
      ⟨243, 251, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_32 :
    m8a_13b_odBoxOk 1
      ⟨251, 259, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_33 :
    m8a_13b_odBoxOk 1
      ⟨259, 267, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_34 :
    m8a_13b_odBoxOk 1
      ⟨267, 275, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_35 :
    m8a_13b_odBoxOk 1
      ⟨275, 283, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_36 :
    m8a_13b_odBoxOk 1
      ⟨283, 291, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_37 :
    m8a_13b_odBoxOk 1
      ⟨291, 299, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_38 :
    m8a_13b_odBoxOk 1
      ⟨299, 307, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_39 :
    m8a_13b_odBoxOk 1
      ⟨307, 315, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_40 :
    m8a_13b_odBoxOk 1
      ⟨315, 323, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_41 :
    m8a_13b_odBoxOk 1
      ⟨323, 331, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_42 :
    m8a_13b_odBoxOk 1
      ⟨331, 339, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_43 :
    m8a_13b_odBoxOk 1
      ⟨339, 347, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_44 :
    m8a_13b_odBoxOk 1
      ⟨347, 355, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_45 :
    m8a_13b_odBoxOk 1
      ⟨355, 363, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_46 :
    m8a_13b_odBoxOk 1
      ⟨363, 371, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_47 :
    m8a_13b_odBoxOk 1
      ⟨371, 379, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_48 :
    m8a_13b_odBoxOk 1
      ⟨379, 387, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_49 :
    m8a_13b_odBoxOk 1
      ⟨387, 395, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_50 :
    m8a_13b_odBoxOk 1
      ⟨395, 403, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_51 :
    m8a_13b_odBoxOk 1
      ⟨403, 411, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_52 :
    m8a_13b_odBoxOk 1
      ⟨411, 419, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_53 :
    m8a_13b_odBoxOk 1
      ⟨419, 427, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_54 :
    m8a_13b_odBoxOk 1
      ⟨427, 435, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_55 :
    m8a_13b_odBoxOk 1
      ⟨435, 443, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_56 :
    m8a_13b_odBoxOk 1
      ⟨443, 451, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_57 :
    m8a_13b_odBoxOk 1
      ⟨451, 459, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_58 :
    m8a_13b_odBoxOk 1
      ⟨459, 467, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_59 :
    m8a_13b_odBoxOk 1
      ⟨467, 475, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_60 :
    m8a_13b_odBoxOk 1
      ⟨475, 483, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_61 :
    m8a_13b_odBoxOk 1
      ⟨483, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_62 :
    m8a_13b_odBoxOk 1
      ⟨491, 495, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_63 :
    m8a_13b_odBoxOk 1
      ⟨495, 499, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_64 :
    m8a_13b_odBoxOk 1
      ⟨499, 503, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_65 :
    m8a_13b_odBoxOk 1
      ⟨503, 507, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_66 :
    m8a_13b_odBoxOk 1
      ⟨507, 511, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_67 :
    m8a_13b_odBoxOk 1
      ⟨511, 515, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_68 :
    m8a_13b_odBoxOk 1
      ⟨515, 519, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_69 :
    m8a_13b_odBoxOk 1
      ⟨519, 523, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_70 :
    m8a_13b_odBoxOk 1
      ⟨523, 531, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_71 :
    m8a_13b_odBoxOk 1
      ⟨531, 539, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_72 :
    m8a_13b_odBoxOk 1
      ⟨539, 547, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_73 :
    m8a_13b_odBoxOk 1
      ⟨547, 555, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_74 :
    m8a_13b_odBoxOk 1
      ⟨555, 563, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_75 :
    m8a_13b_odBoxOk 1
      ⟨563, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_76 :
    m8a_13b_odBoxOk 1
      ⟨571, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_77 :
    m8a_13b_odBoxOk 1
      ⟨579, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_78 :
    m8a_13b_odBoxOk 1
      ⟨587, 595, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_79 :
    m8a_13b_odBoxOk 1
      ⟨595, 603, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_80 :
    m8a_13b_odBoxOk 1
      ⟨603, 611, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_81 :
    m8a_13b_odBoxOk 1
      ⟨611, 619, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_82 :
    m8a_13b_odBoxOk 1
      ⟨619, 627, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_83 :
    m8a_13b_odBoxOk 1
      ⟨627, 635, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_84 :
    m8a_13b_odBoxOk 1
      ⟨635, 643, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_85 :
    m8a_13b_odBoxOk 1
      ⟨643, 659, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_86 :
    m8a_13b_odBoxOk 1
      ⟨659, 675, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_87 :
    m8a_13b_odBoxOk 1
      ⟨675, 691, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_88 :
    m8a_13b_odBoxOk 1
      ⟨691, 707, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_89 :
    m8a_13b_odBoxOk 1
      ⟨707, 723, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_90 :
    m8a_13b_odBoxOk 1
      ⟨723, 739, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_91 :
    m8a_13b_odBoxOk 1
      ⟨739, 755, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_92 :
    m8a_13b_odBoxOk 1
      ⟨755, 771, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_93 :
    m8a_13b_odBoxOk 1
      ⟨771, 787, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_94 :
    m8a_13b_odBoxOk 1
      ⟨787, 803, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_95 :
    m8a_13b_odBoxOk 1
      ⟨803, 819, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_96 :
    m8a_13b_odBoxOk 1
      ⟨819, 835, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_97 :
    m8a_13b_odBoxOk 1
      ⟨835, 851, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_98 :
    m8a_13b_odBoxOk 1
      ⟨851, 883, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_99 :
    m8a_13b_odBoxOk 1
      ⟨883, 915, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_100 :
    m8a_13b_odBoxOk 1
      ⟨915, 947, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_101 :
    m8a_13b_odBoxOk 1
      ⟨947, 979, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_102 :
    m8a_13b_odBoxOk 1
      ⟨979, 1011, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_103 :
    m8a_13b_odBoxOk 1
      ⟨1011, 1043, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_104 :
    m8a_13b_odBoxOk 1
      ⟨1043, 1075, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_105 :
    m8a_13b_odBoxOk 1
      ⟨1075, 1107, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_106 :
    m8a_13b_odBoxOk 1
      ⟨1107, 1139, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_107 :
    m8a_13b_odBoxOk 1
      ⟨1139, 1171, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_108 :
    m8a_13b_odBoxOk 1
      ⟨1171, 1203, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_109 :
    m8a_13b_odBoxOk 1
      ⟨1203, 1235, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_110 :
    m8a_13b_odBoxOk 1
      ⟨1235, 1267, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_111 :
    m8a_13b_odBoxOk 1
      ⟨1267, 1299, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_112 :
    m8a_13b_odBoxOk 1
      ⟨1299, 1363, 64, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_113 :
    m8a_13b_odBoxOk 1
      ⟨1363, 1427, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_114 :
    m8a_13b_odBoxOk 1
      ⟨1427, 1491, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_115 :
    m8a_13b_odBoxOk 1
      ⟨1491, 1555, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_116 :
    m8a_13b_odBoxOk 1
      ⟨1555, 1619, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_117 :
    m8a_13b_odBoxOk 1
      ⟨1619, 1683, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_118 :
    m8a_13b_odBoxOk 1
      ⟨1683, 1747, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_119 :
    m8a_13b_odBoxOk 1
      ⟨1747, 1811, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_120 :
    m8a_13b_odBoxOk 1
      ⟨1811, 1875, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_121 :
    m8a_13b_odBoxOk 1
      ⟨1875, 1939, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_122 :
    m8a_13b_odBoxOk 1
      ⟨1939, 2003, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_123 :
    m8a_13b_odBoxOk 1
      ⟨2003, 2067, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_124 :
    m8a_13b_odBoxOk 1
      ⟨2067, 2131, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_125 :
    m8a_13b_odBoxOk 1
      ⟨2131, 2195, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_126 :
    m8a_13b_odBoxOk 1
      ⟨2195, 2323, 64, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_127 :
    m8a_13b_odBoxOk 1
      ⟨2323, 2451, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_128 :
    m8a_13b_odBoxOk 1
      ⟨2451, 2579, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_129 :
    m8a_13b_odBoxOk 1
      ⟨2579, 2707, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_130 :
    m8a_13b_odBoxOk 1
      ⟨2707, 2835, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_131 :
    m8a_13b_odBoxOk 1
      ⟨5670, 5907, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_132 :
    m8a_13b_odBoxOk 1
      ⟨5907, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_13b_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_13b_pPos m8a_13b_pNeg m8a_13b_pPosCol m8a_13b_pNegCol
      1030 1032 2535 2540 2000 1
      48 1
      475 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_13b_pPos m8a_13b_pNeg m8a_13b_pPosCol m8a_13b_pNegCol
      1030 1032 2535 2540 2000 1
      48 1
      2 1 (m8a_13b_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_59 <|
  hr
private theorem m8a_13b_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_13b_pPos m8a_13b_pNeg m8a_13b_pPosCol m8a_13b_pNegCol
      1030 1032 2535 2540 2000 1
      48 1
      1811 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_13b_pPos m8a_13b_pNeg m8a_13b_pPosCol m8a_13b_pNegCol
      1030 1032 2535 2540 2000 1
      48 1
      475 64 (m8a_13b_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_119 <|
  hr
private theorem m8a_13b_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_13b_pPos m8a_13b_pNeg m8a_13b_pPosCol m8a_13b_pNegCol
      1030 1032 2535 2540 2000 1
      48 1
      1811 64 m8a_13b_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_13b_od1_132 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8a_13b_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_13b_pPos m8a_13b_pNeg m8a_13b_pPosCol m8a_13b_pNegCol
      1030 1032 2535 2540 2000 1
      48 1
      2 1 m8a_13b_od1_boxes = true :=
  m8a_13b_od1_ok_s0 <|
  m8a_13b_od1_ok_s1 <|
  m8a_13b_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
