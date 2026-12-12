/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB404aCore

/-!
# Mixed Odd Chunk 3 for `[0.517,0.5184]x[1.34,1.3425]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b4_04a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_04a_od3_0 :
    b4_04a_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_1 :
    b4_04a_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_2 :
    b4_04a_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_3 :
    b4_04a_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_4 :
    b4_04a_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_5 :
    b4_04a_odBoxOk 3
      ⟨133, 134, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_6 :
    b4_04a_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_7 :
    b4_04a_odBoxOk 3
      ⟨135, 136, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_8 :
    b4_04a_odBoxOk 3
      ⟨272, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_9 :
    b4_04a_odBoxOk 3
      ⟨273, 274, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_10 :
    b4_04a_odBoxOk 3
      ⟨274, 275, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_11 :
    b4_04a_odBoxOk 3
      ⟨275, 276, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_12 :
    b4_04a_odBoxOk 3
      ⟨276, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_13 :
    b4_04a_odBoxOk 3
      ⟨277, 278, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_14 :
    b4_04a_odBoxOk 3
      ⟨278, 279, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_15 :
    b4_04a_odBoxOk 3
      ⟨279, 280, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_16 :
    b4_04a_odBoxOk 3
      ⟨280, 281, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_17 :
    b4_04a_odBoxOk 3
      ⟨281, 282, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_18 :
    b4_04a_odBoxOk 3
      ⟨282, 283, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_19 :
    b4_04a_odBoxOk 3
      ⟨283, 284, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_20 :
    b4_04a_odBoxOk 3
      ⟨284, 285, 64, 44, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_21 :
    b4_04a_odBoxOk 3
      ⟨285, 286, 64, 44, 17, 4, true⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_22 :
    b4_04a_odBoxOk 3
      ⟨286, 287, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_23 :
    b4_04a_odBoxOk 3
      ⟨287, 288, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_24 :
    b4_04a_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_25 :
    b4_04a_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_26 :
    b4_04a_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_27 :
    b4_04a_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_28 :
    b4_04a_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_29 :
    b4_04a_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_30 :
    b4_04a_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_31 :
    b4_04a_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_32 :
    b4_04a_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_33 :
    b4_04a_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_34 :
    b4_04a_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_35 :
    b4_04a_odBoxOk 3
      ⟨587, 589, 128, 44, 16, 2, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_36 :
    b4_04a_odBoxOk 3
      ⟨589, 591, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_37 :
    b4_04a_odBoxOk 3
      ⟨591, 593, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_38 :
    b4_04a_odBoxOk 3
      ⟨593, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_39 :
    b4_04a_odBoxOk 3
      ⟨595, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_40 :
    b4_04a_odBoxOk 3
      ⟨597, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_41 :
    b4_04a_odBoxOk 3
      ⟨599, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_42 :
    b4_04a_odBoxOk 3
      ⟨601, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_43 :
    b4_04a_odBoxOk 3
      ⟨603, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_44 :
    b4_04a_odBoxOk 3
      ⟨605, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_45 :
    b4_04a_odBoxOk 3
      ⟨607, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_46 :
    b4_04a_odBoxOk 3
      ⟨609, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_47 :
    b4_04a_odBoxOk 3
      ⟨611, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_48 :
    b4_04a_odBoxOk 3
      ⟨613, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_49 :
    b4_04a_odBoxOk 3
      ⟨615, 617, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_50 :
    b4_04a_odBoxOk 3
      ⟨617, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_51 :
    b4_04a_odBoxOk 3
      ⟨619, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_52 :
    b4_04a_odBoxOk 3
      ⟨621, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_53 :
    b4_04a_odBoxOk 3
      ⟨623, 625, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_54 :
    b4_04a_odBoxOk 3
      ⟨625, 627, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_55 :
    b4_04a_odBoxOk 3
      ⟨627, 629, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_56 :
    b4_04a_odBoxOk 3
      ⟨629, 631, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_57 :
    b4_04a_odBoxOk 3
      ⟨631, 633, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_58 :
    b4_04a_odBoxOk 3
      ⟨633, 635, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_59 :
    b4_04a_odBoxOk 3
      ⟨635, 637, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_60 :
    b4_04a_odBoxOk 3
      ⟨637, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_61 :
    b4_04a_odBoxOk 3
      ⟨639, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_62 :
    b4_04a_odBoxOk 3
      ⟨641, 643, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_63 :
    b4_04a_odBoxOk 3
      ⟨643, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_64 :
    b4_04a_odBoxOk 3
      ⟨645, 647, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_65 :
    b4_04a_odBoxOk 3
      ⟨647, 649, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_66 :
    b4_04a_odBoxOk 3
      ⟨649, 651, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_67 :
    b4_04a_odBoxOk 3
      ⟨651, 653, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_68 :
    b4_04a_odBoxOk 3
      ⟨653, 655, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_69 :
    b4_04a_odBoxOk 3
      ⟨655, 659, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_70 :
    b4_04a_odBoxOk 3
      ⟨659, 663, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_71 :
    b4_04a_odBoxOk 3
      ⟨663, 667, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_72 :
    b4_04a_odBoxOk 3
      ⟨667, 671, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_73 :
    b4_04a_odBoxOk 3
      ⟨671, 675, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_74 :
    b4_04a_odBoxOk 3
      ⟨675, 679, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_75 :
    b4_04a_odBoxOk 3
      ⟨679, 683, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_76 :
    b4_04a_odBoxOk 3
      ⟨683, 687, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_77 :
    b4_04a_odBoxOk 3
      ⟨687, 691, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_78 :
    b4_04a_odBoxOk 3
      ⟨691, 695, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_79 :
    b4_04a_odBoxOk 3
      ⟨695, 699, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_80 :
    b4_04a_odBoxOk 3
      ⟨699, 703, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_81 :
    b4_04a_odBoxOk 3
      ⟨703, 707, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_82 :
    b4_04a_odBoxOk 3
      ⟨707, 715, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_83 :
    b4_04a_odBoxOk 3
      ⟨715, 723, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_84 :
    b4_04a_odBoxOk 3
      ⟨723, 731, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_85 :
    b4_04a_odBoxOk 3
      ⟨731, 739, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_86 :
    b4_04a_odBoxOk 3
      ⟨739, 747, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_87 :
    b4_04a_odBoxOk 3
      ⟨747, 755, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_88 :
    b4_04a_odBoxOk 3
      ⟨755, 763, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_89 :
    b4_04a_odBoxOk 3
      ⟨763, 771, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_90 :
    b4_04a_odBoxOk 3
      ⟨771, 779, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_91 :
    b4_04a_odBoxOk 3
      ⟨779, 787, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_92 :
    b4_04a_odBoxOk 3
      ⟨787, 795, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_93 :
    b4_04a_odBoxOk 3
      ⟨795, 811, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_94 :
    b4_04a_odBoxOk 3
      ⟨811, 827, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_95 :
    b4_04a_odBoxOk 3
      ⟨827, 843, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_96 :
    b4_04a_odBoxOk 3
      ⟨843, 859, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_97 :
    b4_04a_odBoxOk 3
      ⟨859, 875, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_98 :
    b4_04a_odBoxOk 3
      ⟨875, 891, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_99 :
    b4_04a_odBoxOk 3
      ⟨891, 907, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_100 :
    b4_04a_odBoxOk 3
      ⟨907, 923, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_101 :
    b4_04a_odBoxOk 3
      ⟨923, 939, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_102 :
    b4_04a_odBoxOk 3
      ⟨939, 955, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_103 :
    b4_04a_odBoxOk 3
      ⟨955, 971, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_104 :
    b4_04a_odBoxOk 3
      ⟨971, 987, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_105 :
    b4_04a_odBoxOk 3
      ⟨987, 1003, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_106 :
    b4_04a_odBoxOk 3
      ⟨1003, 1019, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_107 :
    b4_04a_odBoxOk 3
      ⟨1019, 1035, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_108 :
    b4_04a_odBoxOk 3
      ⟨1035, 1051, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_109 :
    b4_04a_odBoxOk 3
      ⟨1051, 1083, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_110 :
    b4_04a_odBoxOk 3
      ⟨1083, 1115, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_111 :
    b4_04a_odBoxOk 3
      ⟨1115, 1147, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_112 :
    b4_04a_odBoxOk 3
      ⟨1147, 1179, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_113 :
    b4_04a_odBoxOk 3
      ⟨1179, 1211, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_114 :
    b4_04a_odBoxOk 3
      ⟨1211, 1243, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_115 :
    b4_04a_odBoxOk 3
      ⟨1243, 1275, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_116 :
    b4_04a_odBoxOk 3
      ⟨1275, 1307, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_117 :
    b4_04a_odBoxOk 3
      ⟨1307, 1339, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_118 :
    b4_04a_odBoxOk 3
      ⟨1339, 1371, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_119 :
    b4_04a_odBoxOk 3
      ⟨1371, 1403, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_120 :
    b4_04a_odBoxOk 3
      ⟨1403, 1435, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_121 :
    b4_04a_odBoxOk 3
      ⟨1435, 1467, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_122 :
    b4_04a_odBoxOk 3
      ⟨1467, 1499, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_123 :
    b4_04a_odBoxOk 3
      ⟨1499, 1531, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_124 :
    b4_04a_odBoxOk 3
      ⟨1531, 1563, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_125 :
    b4_04a_odBoxOk 3
      ⟨1563, 1595, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_126 :
    b4_04a_odBoxOk 3
      ⟨1595, 1627, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_127 :
    b4_04a_odBoxOk 3
      ⟨1627, 1659, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_128 :
    b4_04a_odBoxOk 3
      ⟨1659, 1723, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_129 :
    b4_04a_odBoxOk 3
      ⟨1723, 1787, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_130 :
    b4_04a_odBoxOk 3
      ⟨1787, 1851, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_131 :
    b4_04a_odBoxOk 3
      ⟨1851, 1915, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_132 :
    b4_04a_odBoxOk 3
      ⟨1915, 1979, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_133 :
    b4_04a_odBoxOk 3
      ⟨1979, 2043, 128, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_134 :
    b4_04a_odBoxOk 3
      ⟨2043, 2107, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_135 :
    b4_04a_odBoxOk 3
      ⟨2107, 2171, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_136 :
    b4_04a_odBoxOk 3
      ⟨2171, 2235, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_137 :
    b4_04a_odBoxOk 3
      ⟨2235, 2299, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_138 :
    b4_04a_odBoxOk 3
      ⟨2299, 2363, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_139 :
    b4_04a_odBoxOk 3
      ⟨2363, 2491, 128, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_140 :
    b4_04a_odBoxOk 3
      ⟨2491, 2619, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_141 :
    b4_04a_odBoxOk 3
      ⟨2619, 2747, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_142 :
    b4_04a_odBoxOk 3
      ⟨2747, 2875, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_143 :
    b4_04a_odBoxOk 3
      ⟨2875, 3003, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_144 :
    b4_04a_odBoxOk 3
      ⟨3003, 3131, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_145 :
    b4_04a_odBoxOk 3
      ⟨3131, 3259, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_146 :
    b4_04a_odBoxOk 3
      ⟨3259, 3387, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_147 :
    b4_04a_odBoxOk 3
      ⟨3387, 3515, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_148 :
    b4_04a_odBoxOk 3
      ⟨3515, 3771, 128, 21, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_149 :
    b4_04a_odBoxOk 3
      ⟨3771, 4027, 128, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_150 :
    b4_04a_odBoxOk 3
      ⟨4027, 4283, 128, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_151 :
    b4_04a_odBoxOk 3
      ⟨4283, 4539, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_152 :
    b4_04a_odBoxOk 3
      ⟨4539, 4795, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_153 :
    b4_04a_odBoxOk 3
      ⟨4795, 5051, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_154 :
    b4_04a_odBoxOk 3
      ⟨5051, 5307, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_155 :
    b4_04a_odBoxOk 3
      ⟨5307, 5563, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_156 :
    b4_04a_odBoxOk 3
      ⟨5563, 5819, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_157 :
    b4_04a_odBoxOk 3
      ⟨5819, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_04a_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_04a_pPos b4_04a_pNeg b4_04a_pPosCol b4_04a_pNegCol
      5170 5184 13400 13425 10000 3
      48 1
      637 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_04a_pPos b4_04a_pNeg b4_04a_pPosCol b4_04a_pNegCol
      5170 5184 13400 13425 10000 3
      48 1
      4 1 (b4_04a_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_59 <|
  hr
private theorem b4_04a_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_04a_pPos b4_04a_pNeg b4_04a_pPosCol b4_04a_pNegCol
      5170 5184 13400 13425 10000 3
      48 1
      1403 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_04a_pPos b4_04a_pNeg b4_04a_pPosCol b4_04a_pNegCol
      5170 5184 13400 13425 10000 3
      48 1
      637 128 (b4_04a_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_119 <|
  hr
private theorem b4_04a_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_04a_pPos b4_04a_pNeg b4_04a_pPosCol b4_04a_pNegCol
      5170 5184 13400 13425 10000 3
      48 1
      1403 128 b4_04a_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_04a_od3_157 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_04a_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_04a_pPos b4_04a_pNeg b4_04a_pPosCol b4_04a_pNegCol
      5170 5184 13400 13425 10000 3
      48 1
      4 1 b4_04a_od3_boxes = true :=
  b4_04a_od3_ok_s0 <|
  b4_04a_od3_ok_s1 <|
  b4_04a_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
