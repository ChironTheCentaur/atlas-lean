/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Core

/-!
# Mixed Odd Chunk 3 for `[0.515,0.5155]x[1.364688,1.36625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `sms3_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms3_00_od3_0 :
    sms3_00_odBoxOk 3
      ⟨128, 129, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_1 :
    sms3_00_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_2 :
    sms3_00_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_3 :
    sms3_00_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_4 :
    sms3_00_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_5 :
    sms3_00_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_6 :
    sms3_00_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_7 :
    sms3_00_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_8 :
    sms3_00_odBoxOk 3
      ⟨136, 137, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_9 :
    sms3_00_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_10 :
    sms3_00_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_11 :
    sms3_00_odBoxOk 3
      ⟨276, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_12 :
    sms3_00_odBoxOk 3
      ⟨277, 278, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_13 :
    sms3_00_odBoxOk 3
      ⟨278, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_14 :
    sms3_00_odBoxOk 3
      ⟨279, 280, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_15 :
    sms3_00_odBoxOk 3
      ⟨280, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_16 :
    sms3_00_odBoxOk 3
      ⟨281, 282, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_17 :
    sms3_00_odBoxOk 3
      ⟨282, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_18 :
    sms3_00_odBoxOk 3
      ⟨283, 284, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_19 :
    sms3_00_odBoxOk 3
      ⟨284, 285, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_20 :
    sms3_00_odBoxOk 3
      ⟨285, 286, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_21 :
    sms3_00_odBoxOk 3
      ⟨286, 287, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_22 :
    sms3_00_odBoxOk 3
      ⟨287, 288, 64, 44, 17, 4, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_23 :
    sms3_00_odBoxOk 3
      ⟨576, 577, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_24 :
    sms3_00_odBoxOk 3
      ⟨577, 578, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_25 :
    sms3_00_odBoxOk 3
      ⟨578, 579, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_26 :
    sms3_00_odBoxOk 3
      ⟨579, 580, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_27 :
    sms3_00_odBoxOk 3
      ⟨580, 581, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_28 :
    sms3_00_odBoxOk 3
      ⟨581, 582, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_29 :
    sms3_00_odBoxOk 3
      ⟨582, 583, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_30 :
    sms3_00_odBoxOk 3
      ⟨583, 584, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_31 :
    sms3_00_odBoxOk 3
      ⟨584, 585, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_32 :
    sms3_00_odBoxOk 3
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_33 :
    sms3_00_odBoxOk 3
      ⟨586, 587, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_34 :
    sms3_00_odBoxOk 3
      ⟨587, 588, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_35 :
    sms3_00_odBoxOk 3
      ⟨588, 589, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_36 :
    sms3_00_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_37 :
    sms3_00_odBoxOk 3
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_38 :
    sms3_00_odBoxOk 3
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_39 :
    sms3_00_odBoxOk 3
      ⟨592, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_40 :
    sms3_00_odBoxOk 3
      ⟨593, 594, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_41 :
    sms3_00_odBoxOk 3
      ⟨594, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_42 :
    sms3_00_odBoxOk 3
      ⟨595, 596, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_43 :
    sms3_00_odBoxOk 3
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_44 :
    sms3_00_odBoxOk 3
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_45 :
    sms3_00_odBoxOk 3
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_46 :
    sms3_00_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_47 :
    sms3_00_odBoxOk 3
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_48 :
    sms3_00_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_49 :
    sms3_00_odBoxOk 3
      ⟨602, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_50 :
    sms3_00_odBoxOk 3
      ⟨603, 604, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_51 :
    sms3_00_odBoxOk 3
      ⟨604, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_52 :
    sms3_00_odBoxOk 3
      ⟨605, 607, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_53 :
    sms3_00_odBoxOk 3
      ⟨607, 609, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_54 :
    sms3_00_odBoxOk 3
      ⟨609, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_55 :
    sms3_00_odBoxOk 3
      ⟨611, 613, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_56 :
    sms3_00_odBoxOk 3
      ⟨613, 615, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_57 :
    sms3_00_odBoxOk 3
      ⟨615, 617, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_58 :
    sms3_00_odBoxOk 3
      ⟨617, 619, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_59 :
    sms3_00_odBoxOk 3
      ⟨619, 621, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_60 :
    sms3_00_odBoxOk 3
      ⟨621, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_61 :
    sms3_00_odBoxOk 3
      ⟨623, 625, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_62 :
    sms3_00_odBoxOk 3
      ⟨625, 627, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_63 :
    sms3_00_odBoxOk 3
      ⟨627, 629, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_64 :
    sms3_00_odBoxOk 3
      ⟨629, 631, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_65 :
    sms3_00_odBoxOk 3
      ⟨631, 633, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_66 :
    sms3_00_odBoxOk 3
      ⟨633, 635, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_67 :
    sms3_00_odBoxOk 3
      ⟨635, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_68 :
    sms3_00_odBoxOk 3
      ⟨637, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_69 :
    sms3_00_odBoxOk 3
      ⟨639, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_70 :
    sms3_00_odBoxOk 3
      ⟨641, 643, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_71 :
    sms3_00_odBoxOk 3
      ⟨643, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_72 :
    sms3_00_odBoxOk 3
      ⟨645, 647, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_73 :
    sms3_00_odBoxOk 3
      ⟨647, 651, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_74 :
    sms3_00_odBoxOk 3
      ⟨651, 655, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_75 :
    sms3_00_odBoxOk 3
      ⟨655, 659, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_76 :
    sms3_00_odBoxOk 3
      ⟨659, 663, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_77 :
    sms3_00_odBoxOk 3
      ⟨663, 667, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_78 :
    sms3_00_odBoxOk 3
      ⟨667, 671, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_79 :
    sms3_00_odBoxOk 3
      ⟨671, 675, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_80 :
    sms3_00_odBoxOk 3
      ⟨675, 679, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_81 :
    sms3_00_odBoxOk 3
      ⟨679, 683, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_82 :
    sms3_00_odBoxOk 3
      ⟨683, 687, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_83 :
    sms3_00_odBoxOk 3
      ⟨687, 691, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_84 :
    sms3_00_odBoxOk 3
      ⟨691, 699, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_85 :
    sms3_00_odBoxOk 3
      ⟨699, 707, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_86 :
    sms3_00_odBoxOk 3
      ⟨707, 715, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_87 :
    sms3_00_odBoxOk 3
      ⟨715, 723, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_88 :
    sms3_00_odBoxOk 3
      ⟨723, 731, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_89 :
    sms3_00_odBoxOk 3
      ⟨731, 739, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_90 :
    sms3_00_odBoxOk 3
      ⟨739, 747, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_91 :
    sms3_00_odBoxOk 3
      ⟨747, 755, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_92 :
    sms3_00_odBoxOk 3
      ⟨755, 763, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_93 :
    sms3_00_odBoxOk 3
      ⟨763, 779, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_94 :
    sms3_00_odBoxOk 3
      ⟨779, 795, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_95 :
    sms3_00_odBoxOk 3
      ⟨795, 811, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_96 :
    sms3_00_odBoxOk 3
      ⟨811, 827, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_97 :
    sms3_00_odBoxOk 3
      ⟨827, 843, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_98 :
    sms3_00_odBoxOk 3
      ⟨843, 859, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_99 :
    sms3_00_odBoxOk 3
      ⟨859, 875, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_100 :
    sms3_00_odBoxOk 3
      ⟨875, 891, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_101 :
    sms3_00_odBoxOk 3
      ⟨891, 907, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_102 :
    sms3_00_odBoxOk 3
      ⟨907, 923, 128, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_103 :
    sms3_00_odBoxOk 3
      ⟨923, 955, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_104 :
    sms3_00_odBoxOk 3
      ⟨955, 987, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_105 :
    sms3_00_odBoxOk 3
      ⟨987, 1019, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_106 :
    sms3_00_odBoxOk 3
      ⟨1019, 1051, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_107 :
    sms3_00_odBoxOk 3
      ⟨1051, 1083, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_108 :
    sms3_00_odBoxOk 3
      ⟨1083, 1115, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_109 :
    sms3_00_odBoxOk 3
      ⟨1115, 1147, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_110 :
    sms3_00_odBoxOk 3
      ⟨1147, 1179, 128, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_111 :
    sms3_00_odBoxOk 3
      ⟨1179, 1211, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_112 :
    sms3_00_odBoxOk 3
      ⟨1211, 1243, 128, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_113 :
    sms3_00_odBoxOk 3
      ⟨1243, 1275, 128, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_114 :
    sms3_00_odBoxOk 3
      ⟨1275, 1307, 128, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_115 :
    sms3_00_odBoxOk 3
      ⟨1307, 1339, 128, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_116 :
    sms3_00_odBoxOk 3
      ⟨1339, 1403, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_117 :
    sms3_00_odBoxOk 3
      ⟨1403, 1467, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_118 :
    sms3_00_odBoxOk 3
      ⟨1467, 1531, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_119 :
    sms3_00_odBoxOk 3
      ⟨1531, 1595, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_120 :
    sms3_00_odBoxOk 3
      ⟨1595, 1659, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_121 :
    sms3_00_odBoxOk 3
      ⟨1659, 1723, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_122 :
    sms3_00_odBoxOk 3
      ⟨1723, 1787, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_123 :
    sms3_00_odBoxOk 3
      ⟨1787, 1851, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_124 :
    sms3_00_odBoxOk 3
      ⟨1851, 1915, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_125 :
    sms3_00_odBoxOk 3
      ⟨1915, 1979, 128, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_126 :
    sms3_00_odBoxOk 3
      ⟨1979, 2043, 128, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_127 :
    sms3_00_odBoxOk 3
      ⟨2043, 2107, 128, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_128 :
    sms3_00_odBoxOk 3
      ⟨2107, 2171, 128, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_129 :
    sms3_00_odBoxOk 3
      ⟨2171, 2235, 128, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_130 :
    sms3_00_odBoxOk 3
      ⟨2235, 2299, 128, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_131 :
    sms3_00_odBoxOk 3
      ⟨2299, 2427, 128, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_132 :
    sms3_00_odBoxOk 3
      ⟨2427, 2555, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_133 :
    sms3_00_odBoxOk 3
      ⟨2555, 2683, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_134 :
    sms3_00_odBoxOk 3
      ⟨2683, 2811, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_135 :
    sms3_00_odBoxOk 3
      ⟨2811, 2939, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_136 :
    sms3_00_odBoxOk 3
      ⟨2939, 3067, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_137 :
    sms3_00_odBoxOk 3
      ⟨3067, 3195, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_138 :
    sms3_00_odBoxOk 3
      ⟨3195, 3323, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_139 :
    sms3_00_odBoxOk 3
      ⟨3323, 3451, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_140 :
    sms3_00_odBoxOk 3
      ⟨3451, 3579, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_141 :
    sms3_00_odBoxOk 3
      ⟨3579, 3707, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_142 :
    sms3_00_odBoxOk 3
      ⟨3707, 3835, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_143 :
    sms3_00_odBoxOk 3
      ⟨3835, 3963, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_144 :
    sms3_00_odBoxOk 3
      ⟨3963, 4219, 128, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_145 :
    sms3_00_odBoxOk 3
      ⟨4219, 4475, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_146 :
    sms3_00_odBoxOk 3
      ⟨4475, 4731, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_147 :
    sms3_00_odBoxOk 3
      ⟨4731, 4987, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_148 :
    sms3_00_odBoxOk 3
      ⟨4987, 5243, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_149 :
    sms3_00_odBoxOk 3
      ⟨5243, 5499, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_150 :
    sms3_00_odBoxOk 3
      ⟨5499, 5755, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_151 :
    sms3_00_odBoxOk 3
      ⟨5755, 6144, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 3
      48 1
      621 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 3
      48 1
      4 1 (sms3_00_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_59 <|
  hr
private theorem sms3_00_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 3
      48 1
      1595 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 3
      48 1
      621 128 (sms3_00_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_119 <|
  hr
private theorem sms3_00_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 3
      48 1
      1595 128 sms3_00_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od3_151 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem sms3_00_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 3
      48 1
      4 1 sms3_00_od3_boxes = true :=
  sms3_00_od3_ok_s0 <|
  sms3_00_od3_ok_s1 <|
  sms3_00_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
