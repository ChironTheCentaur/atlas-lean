/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04aCore

/-!
# Mixed Odd Chunk 3 for `[0.5177,0.51805]x[1.3835,1.384437]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b5bl_04a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_04a_od3_0 :
    b5bl_04a_odBoxOk 3
      ⟨256, 257, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_1 :
    b5bl_04a_odBoxOk 3
      ⟨257, 259, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_2 :
    b5bl_04a_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_3 :
    b5bl_04a_odBoxOk 3
      ⟨261, 263, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_4 :
    b5bl_04a_odBoxOk 3
      ⟨263, 265, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_5 :
    b5bl_04a_odBoxOk 3
      ⟨265, 267, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_6 :
    b5bl_04a_odBoxOk 3
      ⟨267, 269, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_7 :
    b5bl_04a_odBoxOk 3
      ⟨269, 271, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_8 :
    b5bl_04a_odBoxOk 3
      ⟨271, 273, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_9 :
    b5bl_04a_odBoxOk 3
      ⟨273, 275, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_10 :
    b5bl_04a_odBoxOk 3
      ⟨275, 276, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_11 :
    b5bl_04a_odBoxOk 3
      ⟨276, 277, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_12 :
    b5bl_04a_odBoxOk 3
      ⟨277, 278, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_13 :
    b5bl_04a_odBoxOk 3
      ⟨278, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_14 :
    b5bl_04a_odBoxOk 3
      ⟨279, 280, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_15 :
    b5bl_04a_odBoxOk 3
      ⟨280, 281, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_16 :
    b5bl_04a_odBoxOk 3
      ⟨281, 282, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_17 :
    b5bl_04a_odBoxOk 3
      ⟨282, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_18 :
    b5bl_04a_odBoxOk 3
      ⟨283, 284, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_19 :
    b5bl_04a_odBoxOk 3
      ⟨284, 285, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_20 :
    b5bl_04a_odBoxOk 3
      ⟨285, 286, 64, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_21 :
    b5bl_04a_odBoxOk 3
      ⟨572, 573, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_22 :
    b5bl_04a_odBoxOk 3
      ⟨573, 574, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_23 :
    b5bl_04a_odBoxOk 3
      ⟨574, 575, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_24 :
    b5bl_04a_odBoxOk 3
      ⟨575, 576, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_25 :
    b5bl_04a_odBoxOk 3
      ⟨576, 577, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_26 :
    b5bl_04a_odBoxOk 3
      ⟨577, 578, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_27 :
    b5bl_04a_odBoxOk 3
      ⟨578, 579, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_28 :
    b5bl_04a_odBoxOk 3
      ⟨1158, 1159, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_29 :
    b5bl_04a_odBoxOk 3
      ⟨1159, 1160, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_30 :
    b5bl_04a_odBoxOk 3
      ⟨1160, 1161, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_31 :
    b5bl_04a_odBoxOk 3
      ⟨1161, 1162, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_32 :
    b5bl_04a_odBoxOk 3
      ⟨1162, 1163, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_33 :
    b5bl_04a_odBoxOk 3
      ⟨1163, 1164, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_34 :
    b5bl_04a_odBoxOk 3
      ⟨1164, 1165, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_35 :
    b5bl_04a_odBoxOk 3
      ⟨1165, 1166, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_36 :
    b5bl_04a_odBoxOk 3
      ⟨1166, 1167, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_37 :
    b5bl_04a_odBoxOk 3
      ⟨1167, 1168, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_38 :
    b5bl_04a_odBoxOk 3
      ⟨1168, 1169, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_39 :
    b5bl_04a_odBoxOk 3
      ⟨1169, 1170, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_40 :
    b5bl_04a_odBoxOk 3
      ⟨1170, 1171, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_41 :
    b5bl_04a_odBoxOk 3
      ⟨1171, 1172, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_42 :
    b5bl_04a_odBoxOk 3
      ⟨586, 587, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_43 :
    b5bl_04a_odBoxOk 3
      ⟨587, 588, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_44 :
    b5bl_04a_odBoxOk 3
      ⟨588, 589, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_45 :
    b5bl_04a_odBoxOk 3
      ⟨589, 590, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_46 :
    b5bl_04a_odBoxOk 3
      ⟨590, 591, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_47 :
    b5bl_04a_odBoxOk 3
      ⟨591, 592, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_48 :
    b5bl_04a_odBoxOk 3
      ⟨592, 593, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_49 :
    b5bl_04a_odBoxOk 3
      ⟨593, 594, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_50 :
    b5bl_04a_odBoxOk 3
      ⟨594, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_51 :
    b5bl_04a_odBoxOk 3
      ⟨595, 596, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_52 :
    b5bl_04a_odBoxOk 3
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_53 :
    b5bl_04a_odBoxOk 3
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_54 :
    b5bl_04a_odBoxOk 3
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_55 :
    b5bl_04a_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_56 :
    b5bl_04a_odBoxOk 3
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_57 :
    b5bl_04a_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_58 :
    b5bl_04a_odBoxOk 3
      ⟨602, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_59 :
    b5bl_04a_odBoxOk 3
      ⟨603, 604, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_60 :
    b5bl_04a_odBoxOk 3
      ⟨604, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_61 :
    b5bl_04a_odBoxOk 3
      ⟨605, 606, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_62 :
    b5bl_04a_odBoxOk 3
      ⟨606, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_63 :
    b5bl_04a_odBoxOk 3
      ⟨607, 609, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_64 :
    b5bl_04a_odBoxOk 3
      ⟨609, 611, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_65 :
    b5bl_04a_odBoxOk 3
      ⟨611, 613, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_66 :
    b5bl_04a_odBoxOk 3
      ⟨613, 615, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_67 :
    b5bl_04a_odBoxOk 3
      ⟨615, 617, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_68 :
    b5bl_04a_odBoxOk 3
      ⟨617, 619, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_69 :
    b5bl_04a_odBoxOk 3
      ⟨619, 621, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_70 :
    b5bl_04a_odBoxOk 3
      ⟨621, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_71 :
    b5bl_04a_odBoxOk 3
      ⟨623, 625, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_72 :
    b5bl_04a_odBoxOk 3
      ⟨625, 627, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_73 :
    b5bl_04a_odBoxOk 3
      ⟨627, 629, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_74 :
    b5bl_04a_odBoxOk 3
      ⟨629, 631, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_75 :
    b5bl_04a_odBoxOk 3
      ⟨631, 633, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_76 :
    b5bl_04a_odBoxOk 3
      ⟨633, 635, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_77 :
    b5bl_04a_odBoxOk 3
      ⟨635, 637, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_78 :
    b5bl_04a_odBoxOk 3
      ⟨637, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_79 :
    b5bl_04a_odBoxOk 3
      ⟨639, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_80 :
    b5bl_04a_odBoxOk 3
      ⟨641, 643, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_81 :
    b5bl_04a_odBoxOk 3
      ⟨643, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_82 :
    b5bl_04a_odBoxOk 3
      ⟨645, 647, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_83 :
    b5bl_04a_odBoxOk 3
      ⟨647, 649, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_84 :
    b5bl_04a_odBoxOk 3
      ⟨649, 651, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_85 :
    b5bl_04a_odBoxOk 3
      ⟨651, 653, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_86 :
    b5bl_04a_odBoxOk 3
      ⟨653, 655, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_87 :
    b5bl_04a_odBoxOk 3
      ⟨655, 657, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_88 :
    b5bl_04a_odBoxOk 3
      ⟨657, 659, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_89 :
    b5bl_04a_odBoxOk 3
      ⟨659, 663, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_90 :
    b5bl_04a_odBoxOk 3
      ⟨663, 667, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_91 :
    b5bl_04a_odBoxOk 3
      ⟨667, 671, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_92 :
    b5bl_04a_odBoxOk 3
      ⟨671, 675, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_93 :
    b5bl_04a_odBoxOk 3
      ⟨675, 679, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_94 :
    b5bl_04a_odBoxOk 3
      ⟨679, 683, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_95 :
    b5bl_04a_odBoxOk 3
      ⟨683, 687, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_96 :
    b5bl_04a_odBoxOk 3
      ⟨687, 691, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_97 :
    b5bl_04a_odBoxOk 3
      ⟨691, 695, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_98 :
    b5bl_04a_odBoxOk 3
      ⟨695, 699, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_99 :
    b5bl_04a_odBoxOk 3
      ⟨699, 703, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_100 :
    b5bl_04a_odBoxOk 3
      ⟨703, 707, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_101 :
    b5bl_04a_odBoxOk 3
      ⟨707, 711, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_102 :
    b5bl_04a_odBoxOk 3
      ⟨711, 719, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_103 :
    b5bl_04a_odBoxOk 3
      ⟨719, 727, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_104 :
    b5bl_04a_odBoxOk 3
      ⟨727, 735, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_105 :
    b5bl_04a_odBoxOk 3
      ⟨735, 743, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_106 :
    b5bl_04a_odBoxOk 3
      ⟨743, 751, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_107 :
    b5bl_04a_odBoxOk 3
      ⟨751, 759, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_108 :
    b5bl_04a_odBoxOk 3
      ⟨759, 767, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_109 :
    b5bl_04a_odBoxOk 3
      ⟨767, 775, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_110 :
    b5bl_04a_odBoxOk 3
      ⟨775, 783, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_111 :
    b5bl_04a_odBoxOk 3
      ⟨783, 791, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_112 :
    b5bl_04a_odBoxOk 3
      ⟨791, 799, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_113 :
    b5bl_04a_odBoxOk 3
      ⟨799, 815, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_114 :
    b5bl_04a_odBoxOk 3
      ⟨815, 831, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_115 :
    b5bl_04a_odBoxOk 3
      ⟨831, 847, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_116 :
    b5bl_04a_odBoxOk 3
      ⟨847, 863, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_117 :
    b5bl_04a_odBoxOk 3
      ⟨863, 879, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_118 :
    b5bl_04a_odBoxOk 3
      ⟨879, 895, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_119 :
    b5bl_04a_odBoxOk 3
      ⟨895, 911, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_120 :
    b5bl_04a_odBoxOk 3
      ⟨911, 927, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_121 :
    b5bl_04a_odBoxOk 3
      ⟨927, 943, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_122 :
    b5bl_04a_odBoxOk 3
      ⟨943, 959, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_123 :
    b5bl_04a_odBoxOk 3
      ⟨959, 975, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_124 :
    b5bl_04a_odBoxOk 3
      ⟨975, 991, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_125 :
    b5bl_04a_odBoxOk 3
      ⟨991, 1007, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_126 :
    b5bl_04a_odBoxOk 3
      ⟨1007, 1023, 128, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_127 :
    b5bl_04a_odBoxOk 3
      ⟨1023, 1055, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_128 :
    b5bl_04a_odBoxOk 3
      ⟨1055, 1087, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_129 :
    b5bl_04a_odBoxOk 3
      ⟨1087, 1119, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_130 :
    b5bl_04a_odBoxOk 3
      ⟨1119, 1151, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_131 :
    b5bl_04a_odBoxOk 3
      ⟨1151, 1183, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_132 :
    b5bl_04a_odBoxOk 3
      ⟨1183, 1215, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_133 :
    b5bl_04a_odBoxOk 3
      ⟨1215, 1247, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_134 :
    b5bl_04a_odBoxOk 3
      ⟨1247, 1279, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_135 :
    b5bl_04a_odBoxOk 3
      ⟨1279, 1311, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_136 :
    b5bl_04a_odBoxOk 3
      ⟨1311, 1343, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_137 :
    b5bl_04a_odBoxOk 3
      ⟨1343, 1375, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_138 :
    b5bl_04a_odBoxOk 3
      ⟨1375, 1407, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_139 :
    b5bl_04a_odBoxOk 3
      ⟨1407, 1439, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_140 :
    b5bl_04a_odBoxOk 3
      ⟨1439, 1471, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_141 :
    b5bl_04a_odBoxOk 3
      ⟨1471, 1503, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_142 :
    b5bl_04a_odBoxOk 3
      ⟨1503, 1535, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_143 :
    b5bl_04a_odBoxOk 3
      ⟨1535, 1567, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_144 :
    b5bl_04a_odBoxOk 3
      ⟨1567, 1599, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_145 :
    b5bl_04a_odBoxOk 3
      ⟨1599, 1631, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_146 :
    b5bl_04a_odBoxOk 3
      ⟨1631, 1663, 128, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_147 :
    b5bl_04a_odBoxOk 3
      ⟨1663, 1695, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_148 :
    b5bl_04a_odBoxOk 3
      ⟨1695, 1727, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_149 :
    b5bl_04a_odBoxOk 3
      ⟨1727, 1759, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_150 :
    b5bl_04a_odBoxOk 3
      ⟨1759, 1791, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_151 :
    b5bl_04a_odBoxOk 3
      ⟨1791, 1823, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_152 :
    b5bl_04a_odBoxOk 3
      ⟨1823, 1855, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_153 :
    b5bl_04a_odBoxOk 3
      ⟨1855, 1919, 128, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_154 :
    b5bl_04a_odBoxOk 3
      ⟨1919, 1983, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_155 :
    b5bl_04a_odBoxOk 3
      ⟨1983, 2047, 128, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_156 :
    b5bl_04a_odBoxOk 3
      ⟨2047, 2111, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_157 :
    b5bl_04a_odBoxOk 3
      ⟨2111, 2175, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_158 :
    b5bl_04a_odBoxOk 3
      ⟨2175, 2239, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_159 :
    b5bl_04a_odBoxOk 3
      ⟨2239, 2303, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_160 :
    b5bl_04a_odBoxOk 3
      ⟨2303, 2367, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_161 :
    b5bl_04a_odBoxOk 3
      ⟨2367, 2431, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_162 :
    b5bl_04a_odBoxOk 3
      ⟨2431, 2495, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_163 :
    b5bl_04a_odBoxOk 3
      ⟨2495, 2559, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_164 :
    b5bl_04a_odBoxOk 3
      ⟨2559, 2623, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_165 :
    b5bl_04a_odBoxOk 3
      ⟨2623, 2751, 128, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_166 :
    b5bl_04a_odBoxOk 3
      ⟨2751, 2879, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_167 :
    b5bl_04a_odBoxOk 3
      ⟨2879, 3007, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_168 :
    b5bl_04a_odBoxOk 3
      ⟨3007, 3135, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_169 :
    b5bl_04a_odBoxOk 3
      ⟨3135, 3263, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_170 :
    b5bl_04a_odBoxOk 3
      ⟨3263, 3391, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_171 :
    b5bl_04a_odBoxOk 3
      ⟨3391, 3519, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_172 :
    b5bl_04a_odBoxOk 3
      ⟨3519, 3647, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_173 :
    b5bl_04a_odBoxOk 3
      ⟨3647, 3775, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_174 :
    b5bl_04a_odBoxOk 3
      ⟨3775, 3903, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_175 :
    b5bl_04a_odBoxOk 3
      ⟨3903, 4159, 128, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_176 :
    b5bl_04a_odBoxOk 3
      ⟨4159, 4415, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_177 :
    b5bl_04a_odBoxOk 3
      ⟨4415, 4671, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_178 :
    b5bl_04a_odBoxOk 3
      ⟨4671, 4927, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_179 :
    b5bl_04a_odBoxOk 3
      ⟨4927, 5183, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_180 :
    b5bl_04a_odBoxOk 3
      ⟨5183, 5439, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_181 :
    b5bl_04a_odBoxOk 3
      ⟨5439, 5695, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_182 :
    b5bl_04a_odBoxOk 3
      ⟨5695, 6144, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04a_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04a_pPos b5bl_04a_pNeg b5bl_04a_pPosCol b5bl_04a_pNegCol
      41416 41444 110680 110755 80000 3
      48 1
      604 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04a_pPos b5bl_04a_pNeg b5bl_04a_pPosCol b5bl_04a_pNegCol
      41416 41444 110680 110755 80000 3
      48 1
      4 1 (b5bl_04a_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_59 <|
  hr
private theorem b5bl_04a_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04a_pPos b5bl_04a_pNeg b5bl_04a_pPosCol b5bl_04a_pNegCol
      41416 41444 110680 110755 80000 3
      48 1
      911 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04a_pPos b5bl_04a_pNeg b5bl_04a_pPosCol b5bl_04a_pNegCol
      41416 41444 110680 110755 80000 3
      48 1
      604 128 (b5bl_04a_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_119 <|
  hr
private theorem b5bl_04a_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04a_pPos b5bl_04a_pNeg b5bl_04a_pPosCol b5bl_04a_pNegCol
      41416 41444 110680 110755 80000 3
      48 1
      5183 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04a_pPos b5bl_04a_pNeg b5bl_04a_pPosCol b5bl_04a_pNegCol
      41416 41444 110680 110755 80000 3
      48 1
      911 128 (b5bl_04a_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_179 <|
  hr
private theorem b5bl_04a_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04a_pPos b5bl_04a_pNeg b5bl_04a_pPosCol b5bl_04a_pNegCol
      41416 41444 110680 110755 80000 3
      48 1
      5183 128 b5bl_04a_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04a_od3_182 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bl_04a_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04a_pPos b5bl_04a_pNeg b5bl_04a_pPosCol b5bl_04a_pNegCol
      41416 41444 110680 110755 80000 3
      48 1
      4 1 b5bl_04a_od3_boxes = true :=
  b5bl_04a_od3_ok_s0 <|
  b5bl_04a_od3_ok_s1 <|
  b5bl_04a_od3_ok_s2 <|
  b5bl_04a_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
