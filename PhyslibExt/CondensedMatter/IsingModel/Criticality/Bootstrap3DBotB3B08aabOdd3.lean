/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B08aabCore

/-!
# Mixed Odd Chunk 3 for `[0.5177,0.5184]x[1.308,1.3095]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b3b_08aab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_08aab_od3_0 :
    b3b_08aab_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_1 :
    b3b_08aab_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_2 :
    b3b_08aab_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_3 :
    b3b_08aab_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_4 :
    b3b_08aab_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_5 :
    b3b_08aab_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_6 :
    b3b_08aab_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_7 :
    b3b_08aab_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_8 :
    b3b_08aab_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_9 :
    b3b_08aab_odBoxOk 3
      ⟨137, 138, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_10 :
    b3b_08aab_odBoxOk 3
      ⟨138, 139, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_11 :
    b3b_08aab_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_12 :
    b3b_08aab_odBoxOk 3
      ⟨140, 141, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_13 :
    b3b_08aab_odBoxOk 3
      ⟨282, 283, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_14 :
    b3b_08aab_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_15 :
    b3b_08aab_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_16 :
    b3b_08aab_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_17 :
    b3b_08aab_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_18 :
    b3b_08aab_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_19 :
    b3b_08aab_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_20 :
    b3b_08aab_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_21 :
    b3b_08aab_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_22 :
    b3b_08aab_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_23 :
    b3b_08aab_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_24 :
    b3b_08aab_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_25 :
    b3b_08aab_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_26 :
    b3b_08aab_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_27 :
    b3b_08aab_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_28 :
    b3b_08aab_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_29 :
    b3b_08aab_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_30 :
    b3b_08aab_odBoxOk 3
      ⟨587, 588, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_31 :
    b3b_08aab_odBoxOk 3
      ⟨588, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_32 :
    b3b_08aab_odBoxOk 3
      ⟨589, 590, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_33 :
    b3b_08aab_odBoxOk 3
      ⟨590, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_34 :
    b3b_08aab_odBoxOk 3
      ⟨591, 593, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_35 :
    b3b_08aab_odBoxOk 3
      ⟨593, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_36 :
    b3b_08aab_odBoxOk 3
      ⟨595, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_37 :
    b3b_08aab_odBoxOk 3
      ⟨597, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_38 :
    b3b_08aab_odBoxOk 3
      ⟨599, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_39 :
    b3b_08aab_odBoxOk 3
      ⟨601, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_40 :
    b3b_08aab_odBoxOk 3
      ⟨603, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_41 :
    b3b_08aab_odBoxOk 3
      ⟨605, 607, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_42 :
    b3b_08aab_odBoxOk 3
      ⟨607, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_43 :
    b3b_08aab_odBoxOk 3
      ⟨609, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_44 :
    b3b_08aab_odBoxOk 3
      ⟨611, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_45 :
    b3b_08aab_odBoxOk 3
      ⟨613, 615, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_46 :
    b3b_08aab_odBoxOk 3
      ⟨615, 619, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_47 :
    b3b_08aab_odBoxOk 3
      ⟨619, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_48 :
    b3b_08aab_odBoxOk 3
      ⟨623, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_49 :
    b3b_08aab_odBoxOk 3
      ⟨627, 631, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_50 :
    b3b_08aab_odBoxOk 3
      ⟨631, 635, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_51 :
    b3b_08aab_odBoxOk 3
      ⟨635, 639, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_52 :
    b3b_08aab_odBoxOk 3
      ⟨639, 643, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_53 :
    b3b_08aab_odBoxOk 3
      ⟨643, 647, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_54 :
    b3b_08aab_odBoxOk 3
      ⟨647, 651, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_55 :
    b3b_08aab_odBoxOk 3
      ⟨651, 655, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_56 :
    b3b_08aab_odBoxOk 3
      ⟨655, 659, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_57 :
    b3b_08aab_odBoxOk 3
      ⟨659, 663, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_58 :
    b3b_08aab_odBoxOk 3
      ⟨663, 667, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_59 :
    b3b_08aab_odBoxOk 3
      ⟨667, 671, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_60 :
    b3b_08aab_odBoxOk 3
      ⟨671, 675, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_61 :
    b3b_08aab_odBoxOk 3
      ⟨675, 679, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_62 :
    b3b_08aab_odBoxOk 3
      ⟨679, 683, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_63 :
    b3b_08aab_odBoxOk 3
      ⟨683, 691, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_64 :
    b3b_08aab_odBoxOk 3
      ⟨691, 699, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_65 :
    b3b_08aab_odBoxOk 3
      ⟨699, 707, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_66 :
    b3b_08aab_odBoxOk 3
      ⟨707, 715, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_67 :
    b3b_08aab_odBoxOk 3
      ⟨715, 723, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_68 :
    b3b_08aab_odBoxOk 3
      ⟨723, 731, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_69 :
    b3b_08aab_odBoxOk 3
      ⟨731, 739, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_70 :
    b3b_08aab_odBoxOk 3
      ⟨739, 747, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_71 :
    b3b_08aab_odBoxOk 3
      ⟨747, 755, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_72 :
    b3b_08aab_odBoxOk 3
      ⟨755, 763, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_73 :
    b3b_08aab_odBoxOk 3
      ⟨763, 771, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_74 :
    b3b_08aab_odBoxOk 3
      ⟨771, 779, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_75 :
    b3b_08aab_odBoxOk 3
      ⟨779, 787, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_76 :
    b3b_08aab_odBoxOk 3
      ⟨787, 795, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_77 :
    b3b_08aab_odBoxOk 3
      ⟨795, 803, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_78 :
    b3b_08aab_odBoxOk 3
      ⟨803, 811, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_79 :
    b3b_08aab_odBoxOk 3
      ⟨811, 819, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_80 :
    b3b_08aab_odBoxOk 3
      ⟨819, 827, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_81 :
    b3b_08aab_odBoxOk 3
      ⟨827, 835, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_82 :
    b3b_08aab_odBoxOk 3
      ⟨835, 843, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_83 :
    b3b_08aab_odBoxOk 3
      ⟨843, 851, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_84 :
    b3b_08aab_odBoxOk 3
      ⟨851, 859, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_85 :
    b3b_08aab_odBoxOk 3
      ⟨859, 867, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_86 :
    b3b_08aab_odBoxOk 3
      ⟨867, 875, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_87 :
    b3b_08aab_odBoxOk 3
      ⟨875, 883, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_88 :
    b3b_08aab_odBoxOk 3
      ⟨883, 891, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_89 :
    b3b_08aab_odBoxOk 3
      ⟨891, 899, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_90 :
    b3b_08aab_odBoxOk 3
      ⟨899, 907, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_91 :
    b3b_08aab_odBoxOk 3
      ⟨907, 915, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_92 :
    b3b_08aab_odBoxOk 3
      ⟨915, 923, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_93 :
    b3b_08aab_odBoxOk 3
      ⟨923, 931, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_94 :
    b3b_08aab_odBoxOk 3
      ⟨931, 939, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_95 :
    b3b_08aab_odBoxOk 3
      ⟨939, 947, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_96 :
    b3b_08aab_odBoxOk 3
      ⟨947, 955, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_97 :
    b3b_08aab_odBoxOk 3
      ⟨955, 963, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_98 :
    b3b_08aab_odBoxOk 3
      ⟨963, 971, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_99 :
    b3b_08aab_odBoxOk 3
      ⟨971, 979, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_100 :
    b3b_08aab_odBoxOk 3
      ⟨979, 987, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_101 :
    b3b_08aab_odBoxOk 3
      ⟨987, 995, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_102 :
    b3b_08aab_odBoxOk 3
      ⟨995, 1003, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_103 :
    b3b_08aab_odBoxOk 3
      ⟨1003, 1011, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_104 :
    b3b_08aab_odBoxOk 3
      ⟨1011, 1019, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_105 :
    b3b_08aab_odBoxOk 3
      ⟨1019, 1027, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_106 :
    b3b_08aab_odBoxOk 3
      ⟨1027, 1035, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_107 :
    b3b_08aab_odBoxOk 3
      ⟨1035, 1043, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_108 :
    b3b_08aab_odBoxOk 3
      ⟨1043, 1059, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_109 :
    b3b_08aab_odBoxOk 3
      ⟨1059, 1075, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_110 :
    b3b_08aab_odBoxOk 3
      ⟨1075, 1091, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_111 :
    b3b_08aab_odBoxOk 3
      ⟨1091, 1107, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_112 :
    b3b_08aab_odBoxOk 3
      ⟨1107, 1123, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_113 :
    b3b_08aab_odBoxOk 3
      ⟨1123, 1139, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_114 :
    b3b_08aab_odBoxOk 3
      ⟨1139, 1155, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_115 :
    b3b_08aab_odBoxOk 3
      ⟨1155, 1171, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_116 :
    b3b_08aab_odBoxOk 3
      ⟨1171, 1187, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_117 :
    b3b_08aab_odBoxOk 3
      ⟨1187, 1203, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_118 :
    b3b_08aab_odBoxOk 3
      ⟨1203, 1219, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_119 :
    b3b_08aab_odBoxOk 3
      ⟨1219, 1235, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_120 :
    b3b_08aab_odBoxOk 3
      ⟨1235, 1251, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_121 :
    b3b_08aab_odBoxOk 3
      ⟨1251, 1267, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_122 :
    b3b_08aab_odBoxOk 3
      ⟨1267, 1283, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_123 :
    b3b_08aab_odBoxOk 3
      ⟨1283, 1299, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_124 :
    b3b_08aab_odBoxOk 3
      ⟨1299, 1315, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_125 :
    b3b_08aab_odBoxOk 3
      ⟨1315, 1331, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_126 :
    b3b_08aab_odBoxOk 3
      ⟨1331, 1363, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_127 :
    b3b_08aab_odBoxOk 3
      ⟨1363, 1395, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_128 :
    b3b_08aab_odBoxOk 3
      ⟨1395, 1427, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_129 :
    b3b_08aab_odBoxOk 3
      ⟨1427, 1459, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_130 :
    b3b_08aab_odBoxOk 3
      ⟨1459, 1491, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_131 :
    b3b_08aab_odBoxOk 3
      ⟨1491, 1523, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_132 :
    b3b_08aab_odBoxOk 3
      ⟨1523, 1555, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_133 :
    b3b_08aab_odBoxOk 3
      ⟨1555, 1587, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_134 :
    b3b_08aab_odBoxOk 3
      ⟨1587, 1619, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_135 :
    b3b_08aab_odBoxOk 3
      ⟨1619, 1651, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_136 :
    b3b_08aab_odBoxOk 3
      ⟨1651, 1683, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_137 :
    b3b_08aab_odBoxOk 3
      ⟨1683, 1715, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_138 :
    b3b_08aab_odBoxOk 3
      ⟨1715, 1747, 128, 35, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_139 :
    b3b_08aab_odBoxOk 3
      ⟨1747, 1779, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_140 :
    b3b_08aab_odBoxOk 3
      ⟨1779, 1843, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_141 :
    b3b_08aab_odBoxOk 3
      ⟨1843, 1907, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_142 :
    b3b_08aab_odBoxOk 3
      ⟨1907, 1971, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_143 :
    b3b_08aab_odBoxOk 3
      ⟨1971, 2035, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_144 :
    b3b_08aab_odBoxOk 3
      ⟨2035, 2099, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_145 :
    b3b_08aab_odBoxOk 3
      ⟨2099, 2163, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_146 :
    b3b_08aab_odBoxOk 3
      ⟨2163, 2227, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_147 :
    b3b_08aab_odBoxOk 3
      ⟨2227, 2291, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_148 :
    b3b_08aab_odBoxOk 3
      ⟨2291, 2355, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_149 :
    b3b_08aab_odBoxOk 3
      ⟨2355, 2419, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_150 :
    b3b_08aab_odBoxOk 3
      ⟨2419, 2483, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_151 :
    b3b_08aab_odBoxOk 3
      ⟨2483, 2547, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_152 :
    b3b_08aab_odBoxOk 3
      ⟨2547, 2611, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_153 :
    b3b_08aab_odBoxOk 3
      ⟨2611, 2675, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_154 :
    b3b_08aab_odBoxOk 3
      ⟨2675, 2803, 128, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_155 :
    b3b_08aab_odBoxOk 3
      ⟨2803, 2931, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_156 :
    b3b_08aab_odBoxOk 3
      ⟨2931, 3059, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_157 :
    b3b_08aab_odBoxOk 3
      ⟨3059, 3187, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_158 :
    b3b_08aab_odBoxOk 3
      ⟨3187, 3315, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_159 :
    b3b_08aab_odBoxOk 3
      ⟨3315, 3443, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_160 :
    b3b_08aab_odBoxOk 3
      ⟨3443, 3571, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_161 :
    b3b_08aab_odBoxOk 3
      ⟨3571, 3699, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_162 :
    b3b_08aab_odBoxOk 3
      ⟨3699, 3827, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_163 :
    b3b_08aab_odBoxOk 3
      ⟨3827, 3955, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_164 :
    b3b_08aab_odBoxOk 3
      ⟨3955, 4083, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_165 :
    b3b_08aab_odBoxOk 3
      ⟨4083, 4211, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_166 :
    b3b_08aab_odBoxOk 3
      ⟨4211, 4339, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_167 :
    b3b_08aab_odBoxOk 3
      ⟨4339, 4595, 128, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_168 :
    b3b_08aab_odBoxOk 3
      ⟨4595, 4851, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_169 :
    b3b_08aab_odBoxOk 3
      ⟨4851, 5107, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_170 :
    b3b_08aab_odBoxOk 3
      ⟨5107, 5363, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_171 :
    b3b_08aab_odBoxOk 3
      ⟨5363, 5619, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_172 :
    b3b_08aab_odBoxOk 3
      ⟨5619, 5875, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_173 :
    b3b_08aab_odBoxOk 3
      ⟨5875, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_08aab_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_08aab_pPos b3b_08aab_pNeg b3b_08aab_pPosCol b3b_08aab_pNegCol
      5177 5184 13080 13095 10000 3
      48 1
      671 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_08aab_pPos b3b_08aab_pNeg b3b_08aab_pPosCol b3b_08aab_pNegCol
      5177 5184 13080 13095 10000 3
      48 1
      4 1 (b3b_08aab_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_59 <|
  hr
private theorem b3b_08aab_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_08aab_pPos b3b_08aab_pNeg b3b_08aab_pPosCol b3b_08aab_pNegCol
      5177 5184 13080 13095 10000 3
      48 1
      1235 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_08aab_pPos b3b_08aab_pNeg b3b_08aab_pPosCol b3b_08aab_pNegCol
      5177 5184 13080 13095 10000 3
      48 1
      671 128 (b3b_08aab_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_119 <|
  hr
private theorem b3b_08aab_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_08aab_pPos b3b_08aab_pNeg b3b_08aab_pPosCol b3b_08aab_pNegCol
      5177 5184 13080 13095 10000 3
      48 1
      1235 128 b3b_08aab_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_08aab_od3_173 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_08aab_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_08aab_pPos b3b_08aab_pNeg b3b_08aab_pPosCol b3b_08aab_pNegCol
      5177 5184 13080 13095 10000 3
      48 1
      4 1 b3b_08aab_od3_boxes = true :=
  b3b_08aab_od3_ok_s0 <|
  b3b_08aab_od3_ok_s1 <|
  b3b_08aab_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
