/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbbCore

/-!
# Mixed Odd Chunk 1 for `[0.5177,0.5184]x[1.2585,1.26]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b3a_09bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_09bbb_od1_0 :
    b3a_09bbb_odBoxOk 1
      ⟨128, 129, 64, 46, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_1 :
    b3a_09bbb_odBoxOk 1
      ⟨129, 130, 64, 46, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_2 :
    b3a_09bbb_odBoxOk 1
      ⟨130, 131, 64, 46, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_3 :
    b3a_09bbb_odBoxOk 1
      ⟨131, 133, 64, 46, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_4 :
    b3a_09bbb_odBoxOk 1
      ⟨133, 135, 64, 46, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_5 :
    b3a_09bbb_odBoxOk 1
      ⟨135, 137, 64, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_6 :
    b3a_09bbb_odBoxOk 1
      ⟨137, 139, 64, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_7 :
    b3a_09bbb_odBoxOk 1
      ⟨139, 141, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_8 :
    b3a_09bbb_odBoxOk 1
      ⟨141, 143, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_9 :
    b3a_09bbb_odBoxOk 1
      ⟨143, 147, 64, 46, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_10 :
    b3a_09bbb_odBoxOk 1
      ⟨147, 151, 64, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_11 :
    b3a_09bbb_odBoxOk 1
      ⟨151, 155, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_12 :
    b3a_09bbb_odBoxOk 1
      ⟨155, 159, 64, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_13 :
    b3a_09bbb_odBoxOk 1
      ⟨159, 163, 64, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_14 :
    b3a_09bbb_odBoxOk 1
      ⟨163, 165, 64, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_15 :
    b3a_09bbb_odBoxOk 1
      ⟨165, 167, 64, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_16 :
    b3a_09bbb_odBoxOk 1
      ⟨167, 171, 64, 46, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_17 :
    b3a_09bbb_odBoxOk 1
      ⟨171, 175, 64, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_18 :
    b3a_09bbb_odBoxOk 1
      ⟨175, 179, 64, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_19 :
    b3a_09bbb_odBoxOk 1
      ⟨179, 183, 64, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_20 :
    b3a_09bbb_odBoxOk 1
      ⟨183, 187, 64, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_21 :
    b3a_09bbb_odBoxOk 1
      ⟨187, 191, 64, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_22 :
    b3a_09bbb_odBoxOk 1
      ⟨191, 195, 64, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_23 :
    b3a_09bbb_odBoxOk 1
      ⟨195, 199, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_24 :
    b3a_09bbb_odBoxOk 1
      ⟨199, 203, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_25 :
    b3a_09bbb_odBoxOk 1
      ⟨203, 207, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_26 :
    b3a_09bbb_odBoxOk 1
      ⟨207, 211, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_27 :
    b3a_09bbb_odBoxOk 1
      ⟨211, 215, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_28 :
    b3a_09bbb_odBoxOk 1
      ⟨215, 219, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_29 :
    b3a_09bbb_odBoxOk 1
      ⟨219, 227, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_30 :
    b3a_09bbb_odBoxOk 1
      ⟨227, 235, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_31 :
    b3a_09bbb_odBoxOk 1
      ⟨235, 243, 64, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_32 :
    b3a_09bbb_odBoxOk 1
      ⟨243, 251, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_33 :
    b3a_09bbb_odBoxOk 1
      ⟨251, 259, 64, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_34 :
    b3a_09bbb_odBoxOk 1
      ⟨259, 267, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_35 :
    b3a_09bbb_odBoxOk 1
      ⟨267, 275, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_36 :
    b3a_09bbb_odBoxOk 1
      ⟨275, 283, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_37 :
    b3a_09bbb_odBoxOk 1
      ⟨283, 291, 64, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_38 :
    b3a_09bbb_odBoxOk 1
      ⟨291, 299, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_39 :
    b3a_09bbb_odBoxOk 1
      ⟨299, 307, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_40 :
    b3a_09bbb_odBoxOk 1
      ⟨307, 315, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_41 :
    b3a_09bbb_odBoxOk 1
      ⟨315, 323, 64, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_42 :
    b3a_09bbb_odBoxOk 1
      ⟨323, 331, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_43 :
    b3a_09bbb_odBoxOk 1
      ⟨331, 339, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_44 :
    b3a_09bbb_odBoxOk 1
      ⟨339, 347, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_45 :
    b3a_09bbb_odBoxOk 1
      ⟨347, 355, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_46 :
    b3a_09bbb_odBoxOk 1
      ⟨355, 363, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_47 :
    b3a_09bbb_odBoxOk 1
      ⟨363, 371, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_48 :
    b3a_09bbb_odBoxOk 1
      ⟨371, 379, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_49 :
    b3a_09bbb_odBoxOk 1
      ⟨379, 387, 64, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_50 :
    b3a_09bbb_odBoxOk 1
      ⟨387, 395, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_51 :
    b3a_09bbb_odBoxOk 1
      ⟨395, 403, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_52 :
    b3a_09bbb_odBoxOk 1
      ⟨403, 411, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_53 :
    b3a_09bbb_odBoxOk 1
      ⟨411, 419, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_54 :
    b3a_09bbb_odBoxOk 1
      ⟨419, 427, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_55 :
    b3a_09bbb_odBoxOk 1
      ⟨427, 435, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_56 :
    b3a_09bbb_odBoxOk 1
      ⟨435, 443, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_57 :
    b3a_09bbb_odBoxOk 1
      ⟨443, 451, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_58 :
    b3a_09bbb_odBoxOk 1
      ⟨451, 459, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_59 :
    b3a_09bbb_odBoxOk 1
      ⟨459, 467, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_60 :
    b3a_09bbb_odBoxOk 1
      ⟨467, 475, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_61 :
    b3a_09bbb_odBoxOk 1
      ⟨475, 483, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_62 :
    b3a_09bbb_odBoxOk 1
      ⟨483, 491, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_63 :
    b3a_09bbb_odBoxOk 1
      ⟨491, 499, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_64 :
    b3a_09bbb_odBoxOk 1
      ⟨499, 507, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_65 :
    b3a_09bbb_odBoxOk 1
      ⟨507, 515, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_66 :
    b3a_09bbb_odBoxOk 1
      ⟨515, 523, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_67 :
    b3a_09bbb_odBoxOk 1
      ⟨523, 531, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_68 :
    b3a_09bbb_odBoxOk 1
      ⟨531, 539, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_69 :
    b3a_09bbb_odBoxOk 1
      ⟨539, 547, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_70 :
    b3a_09bbb_odBoxOk 1
      ⟨547, 555, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_71 :
    b3a_09bbb_odBoxOk 1
      ⟨555, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_72 :
    b3a_09bbb_odBoxOk 1
      ⟨563, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_73 :
    b3a_09bbb_odBoxOk 1
      ⟨571, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_74 :
    b3a_09bbb_odBoxOk 1
      ⟨579, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_75 :
    b3a_09bbb_odBoxOk 1
      ⟨587, 595, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_76 :
    b3a_09bbb_odBoxOk 1
      ⟨595, 603, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_77 :
    b3a_09bbb_odBoxOk 1
      ⟨603, 611, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_78 :
    b3a_09bbb_odBoxOk 1
      ⟨611, 619, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_79 :
    b3a_09bbb_odBoxOk 1
      ⟨619, 635, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_80 :
    b3a_09bbb_odBoxOk 1
      ⟨635, 651, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_81 :
    b3a_09bbb_odBoxOk 1
      ⟨651, 667, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_82 :
    b3a_09bbb_odBoxOk 1
      ⟨667, 683, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_83 :
    b3a_09bbb_odBoxOk 1
      ⟨683, 699, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_84 :
    b3a_09bbb_odBoxOk 1
      ⟨699, 715, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_85 :
    b3a_09bbb_odBoxOk 1
      ⟨715, 731, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_86 :
    b3a_09bbb_odBoxOk 1
      ⟨731, 747, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_87 :
    b3a_09bbb_odBoxOk 1
      ⟨747, 763, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_88 :
    b3a_09bbb_odBoxOk 1
      ⟨763, 779, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_89 :
    b3a_09bbb_odBoxOk 1
      ⟨779, 795, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_90 :
    b3a_09bbb_odBoxOk 1
      ⟨795, 811, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_91 :
    b3a_09bbb_odBoxOk 1
      ⟨811, 843, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_92 :
    b3a_09bbb_odBoxOk 1
      ⟨843, 875, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_93 :
    b3a_09bbb_odBoxOk 1
      ⟨875, 907, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_94 :
    b3a_09bbb_odBoxOk 1
      ⟨907, 939, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_95 :
    b3a_09bbb_odBoxOk 1
      ⟨939, 971, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_96 :
    b3a_09bbb_odBoxOk 1
      ⟨971, 1003, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_97 :
    b3a_09bbb_odBoxOk 1
      ⟨1003, 1035, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_98 :
    b3a_09bbb_odBoxOk 1
      ⟨1035, 1067, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_99 :
    b3a_09bbb_odBoxOk 1
      ⟨1067, 1099, 64, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_100 :
    b3a_09bbb_odBoxOk 1
      ⟨1099, 1131, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_101 :
    b3a_09bbb_odBoxOk 1
      ⟨1131, 1163, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_102 :
    b3a_09bbb_odBoxOk 1
      ⟨1163, 1227, 64, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_103 :
    b3a_09bbb_odBoxOk 1
      ⟨1227, 1291, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_104 :
    b3a_09bbb_odBoxOk 1
      ⟨1291, 1355, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_105 :
    b3a_09bbb_odBoxOk 1
      ⟨1355, 1419, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_106 :
    b3a_09bbb_odBoxOk 1
      ⟨1419, 1483, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_107 :
    b3a_09bbb_odBoxOk 1
      ⟨1483, 1547, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_108 :
    b3a_09bbb_odBoxOk 1
      ⟨1547, 1611, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_109 :
    b3a_09bbb_odBoxOk 1
      ⟨1611, 1675, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_110 :
    b3a_09bbb_odBoxOk 1
      ⟨1675, 1739, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_111 :
    b3a_09bbb_odBoxOk 1
      ⟨1739, 1803, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_112 :
    b3a_09bbb_odBoxOk 1
      ⟨1803, 1867, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_113 :
    b3a_09bbb_odBoxOk 1
      ⟨1867, 1995, 64, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_114 :
    b3a_09bbb_odBoxOk 1
      ⟨1995, 2123, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_115 :
    b3a_09bbb_odBoxOk 1
      ⟨2123, 2251, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_116 :
    b3a_09bbb_odBoxOk 1
      ⟨2251, 2379, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_117 :
    b3a_09bbb_odBoxOk 1
      ⟨2379, 2507, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_118 :
    b3a_09bbb_odBoxOk 1
      ⟨2507, 2635, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_119 :
    b3a_09bbb_odBoxOk 1
      ⟨2635, 2763, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_120 :
    b3a_09bbb_odBoxOk 1
      ⟨2763, 2891, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_121 :
    b3a_09bbb_odBoxOk 1
      ⟨2891, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 1
      48 1
      467 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 1
      48 1
      2 1 (b3a_09bbb_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_59 <|
  hr
private theorem b3a_09bbb_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 1
      48 1
      2763 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 1
      48 1
      467 64 (b3a_09bbb_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_119 <|
  hr
private theorem b3a_09bbb_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 1
      48 1
      2763 64 b3a_09bbb_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od1_121 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3a_09bbb_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 1
      48 1
      2 1 b3a_09bbb_od1_boxes = true :=
  b3a_09bbb_od1_ok_s0 <|
  b3a_09bbb_od1_ok_s1 <|
  b3a_09bbb_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
