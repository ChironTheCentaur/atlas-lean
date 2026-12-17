/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0506baCore

/-!
# Mixed Odd Chunk 3 for `[0.5165,0.51675]x[1.393,1.3935]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t05_06ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05_06ba_od3_0 :
    m9t05_06ba_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_1 :
    m9t05_06ba_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_2 :
    m9t05_06ba_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_3 :
    m9t05_06ba_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_4 :
    m9t05_06ba_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_5 :
    m9t05_06ba_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_6 :
    m9t05_06ba_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_7 :
    m9t05_06ba_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_8 :
    m9t05_06ba_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_9 :
    m9t05_06ba_odBoxOk 3
      ⟨273, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_10 :
    m9t05_06ba_odBoxOk 3
      ⟨275, 277, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_11 :
    m9t05_06ba_odBoxOk 3
      ⟨277, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_12 :
    m9t05_06ba_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_13 :
    m9t05_06ba_odBoxOk 3
      ⟨281, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_14 :
    m9t05_06ba_odBoxOk 3
      ⟨283, 285, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_15 :
    m9t05_06ba_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_16 :
    m9t05_06ba_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_17 :
    m9t05_06ba_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_18 :
    m9t05_06ba_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_19 :
    m9t05_06ba_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_20 :
    m9t05_06ba_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_21 :
    m9t05_06ba_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_22 :
    m9t05_06ba_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_23 :
    m9t05_06ba_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_24 :
    m9t05_06ba_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_25 :
    m9t05_06ba_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_26 :
    m9t05_06ba_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_27 :
    m9t05_06ba_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_28 :
    m9t05_06ba_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_29 :
    m9t05_06ba_odBoxOk 3
      ⟨587, 588, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_30 :
    m9t05_06ba_odBoxOk 3
      ⟨588, 589, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_31 :
    m9t05_06ba_odBoxOk 3
      ⟨589, 590, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_32 :
    m9t05_06ba_odBoxOk 3
      ⟨590, 591, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_33 :
    m9t05_06ba_odBoxOk 3
      ⟨591, 592, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_34 :
    m9t05_06ba_odBoxOk 3
      ⟨592, 593, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_35 :
    m9t05_06ba_odBoxOk 3
      ⟨593, 594, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_36 :
    m9t05_06ba_odBoxOk 3
      ⟨594, 595, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_37 :
    m9t05_06ba_odBoxOk 3
      ⟨595, 596, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_38 :
    m9t05_06ba_odBoxOk 3
      ⟨596, 597, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_39 :
    m9t05_06ba_odBoxOk 3
      ⟨597, 598, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_40 :
    m9t05_06ba_odBoxOk 3
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_41 :
    m9t05_06ba_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_42 :
    m9t05_06ba_odBoxOk 3
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_43 :
    m9t05_06ba_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_44 :
    m9t05_06ba_odBoxOk 3
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_45 :
    m9t05_06ba_odBoxOk 3
      ⟨603, 604, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_46 :
    m9t05_06ba_odBoxOk 3
      ⟨604, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_47 :
    m9t05_06ba_odBoxOk 3
      ⟨605, 606, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_48 :
    m9t05_06ba_odBoxOk 3
      ⟨606, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_49 :
    m9t05_06ba_odBoxOk 3
      ⟨607, 609, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_50 :
    m9t05_06ba_odBoxOk 3
      ⟨609, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_51 :
    m9t05_06ba_odBoxOk 3
      ⟨611, 613, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_52 :
    m9t05_06ba_odBoxOk 3
      ⟨613, 615, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_53 :
    m9t05_06ba_odBoxOk 3
      ⟨615, 617, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_54 :
    m9t05_06ba_odBoxOk 3
      ⟨617, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_55 :
    m9t05_06ba_odBoxOk 3
      ⟨619, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_56 :
    m9t05_06ba_odBoxOk 3
      ⟨621, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_57 :
    m9t05_06ba_odBoxOk 3
      ⟨623, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_58 :
    m9t05_06ba_odBoxOk 3
      ⟨625, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_59 :
    m9t05_06ba_odBoxOk 3
      ⟨627, 629, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_60 :
    m9t05_06ba_odBoxOk 3
      ⟨629, 631, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_61 :
    m9t05_06ba_odBoxOk 3
      ⟨631, 633, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_62 :
    m9t05_06ba_odBoxOk 3
      ⟨633, 635, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_63 :
    m9t05_06ba_odBoxOk 3
      ⟨635, 639, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_64 :
    m9t05_06ba_odBoxOk 3
      ⟨639, 643, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_65 :
    m9t05_06ba_odBoxOk 3
      ⟨643, 647, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_66 :
    m9t05_06ba_odBoxOk 3
      ⟨647, 651, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_67 :
    m9t05_06ba_odBoxOk 3
      ⟨651, 655, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_68 :
    m9t05_06ba_odBoxOk 3
      ⟨655, 659, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_69 :
    m9t05_06ba_odBoxOk 3
      ⟨659, 663, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_70 :
    m9t05_06ba_odBoxOk 3
      ⟨663, 667, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_71 :
    m9t05_06ba_odBoxOk 3
      ⟨667, 671, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_72 :
    m9t05_06ba_odBoxOk 3
      ⟨671, 675, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_73 :
    m9t05_06ba_odBoxOk 3
      ⟨675, 679, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_74 :
    m9t05_06ba_odBoxOk 3
      ⟨679, 683, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_75 :
    m9t05_06ba_odBoxOk 3
      ⟨683, 687, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_76 :
    m9t05_06ba_odBoxOk 3
      ⟨687, 691, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_77 :
    m9t05_06ba_odBoxOk 3
      ⟨691, 695, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_78 :
    m9t05_06ba_odBoxOk 3
      ⟨695, 699, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_79 :
    m9t05_06ba_odBoxOk 3
      ⟨699, 703, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_80 :
    m9t05_06ba_odBoxOk 3
      ⟨703, 707, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_81 :
    m9t05_06ba_odBoxOk 3
      ⟨707, 711, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_82 :
    m9t05_06ba_odBoxOk 3
      ⟨711, 715, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_83 :
    m9t05_06ba_odBoxOk 3
      ⟨715, 719, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_84 :
    m9t05_06ba_odBoxOk 3
      ⟨719, 723, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_85 :
    m9t05_06ba_odBoxOk 3
      ⟨723, 727, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_86 :
    m9t05_06ba_odBoxOk 3
      ⟨727, 731, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_87 :
    m9t05_06ba_odBoxOk 3
      ⟨731, 735, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_88 :
    m9t05_06ba_odBoxOk 3
      ⟨735, 739, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_89 :
    m9t05_06ba_odBoxOk 3
      ⟨739, 743, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_90 :
    m9t05_06ba_odBoxOk 3
      ⟨743, 747, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_91 :
    m9t05_06ba_odBoxOk 3
      ⟨747, 751, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_92 :
    m9t05_06ba_odBoxOk 3
      ⟨751, 753, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_93 :
    m9t05_06ba_odBoxOk 3
      ⟨753, 755, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_94 :
    m9t05_06ba_odBoxOk 3
      ⟨755, 757, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_95 :
    m9t05_06ba_odBoxOk 3
      ⟨757, 759, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_96 :
    m9t05_06ba_odBoxOk 3
      ⟨759, 761, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_97 :
    m9t05_06ba_odBoxOk 3
      ⟨761, 763, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_98 :
    m9t05_06ba_odBoxOk 3
      ⟨763, 765, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_99 :
    m9t05_06ba_odBoxOk 3
      ⟨765, 767, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_100 :
    m9t05_06ba_odBoxOk 3
      ⟨767, 769, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_101 :
    m9t05_06ba_odBoxOk 3
      ⟨769, 771, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_102 :
    m9t05_06ba_odBoxOk 3
      ⟨771, 773, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_103 :
    m9t05_06ba_odBoxOk 3
      ⟨773, 775, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_104 :
    m9t05_06ba_odBoxOk 3
      ⟨775, 777, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_105 :
    m9t05_06ba_odBoxOk 3
      ⟨777, 779, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_106 :
    m9t05_06ba_odBoxOk 3
      ⟨779, 781, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_107 :
    m9t05_06ba_odBoxOk 3
      ⟨781, 783, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_108 :
    m9t05_06ba_odBoxOk 3
      ⟨783, 785, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_109 :
    m9t05_06ba_odBoxOk 3
      ⟨785, 787, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_110 :
    m9t05_06ba_odBoxOk 3
      ⟨787, 789, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_111 :
    m9t05_06ba_odBoxOk 3
      ⟨789, 791, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_112 :
    m9t05_06ba_odBoxOk 3
      ⟨791, 793, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_113 :
    m9t05_06ba_odBoxOk 3
      ⟨793, 795, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_114 :
    m9t05_06ba_odBoxOk 3
      ⟨795, 797, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_115 :
    m9t05_06ba_odBoxOk 3
      ⟨797, 799, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_116 :
    m9t05_06ba_odBoxOk 3
      ⟨799, 801, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_117 :
    m9t05_06ba_odBoxOk 3
      ⟨801, 803, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_118 :
    m9t05_06ba_odBoxOk 3
      ⟨803, 805, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_119 :
    m9t05_06ba_odBoxOk 3
      ⟨805, 809, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_120 :
    m9t05_06ba_odBoxOk 3
      ⟨809, 813, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_121 :
    m9t05_06ba_odBoxOk 3
      ⟨813, 817, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_122 :
    m9t05_06ba_odBoxOk 3
      ⟨817, 821, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_123 :
    m9t05_06ba_odBoxOk 3
      ⟨821, 825, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_124 :
    m9t05_06ba_odBoxOk 3
      ⟨825, 829, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_125 :
    m9t05_06ba_odBoxOk 3
      ⟨829, 833, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_126 :
    m9t05_06ba_odBoxOk 3
      ⟨833, 837, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_127 :
    m9t05_06ba_odBoxOk 3
      ⟨837, 841, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_128 :
    m9t05_06ba_odBoxOk 3
      ⟨841, 845, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_129 :
    m9t05_06ba_odBoxOk 3
      ⟨845, 849, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_130 :
    m9t05_06ba_odBoxOk 3
      ⟨849, 853, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_131 :
    m9t05_06ba_odBoxOk 3
      ⟨853, 857, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_132 :
    m9t05_06ba_odBoxOk 3
      ⟨857, 865, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_133 :
    m9t05_06ba_odBoxOk 3
      ⟨865, 873, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_134 :
    m9t05_06ba_odBoxOk 3
      ⟨873, 881, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_135 :
    m9t05_06ba_odBoxOk 3
      ⟨881, 889, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_136 :
    m9t05_06ba_odBoxOk 3
      ⟨889, 897, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_137 :
    m9t05_06ba_odBoxOk 3
      ⟨897, 905, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_138 :
    m9t05_06ba_odBoxOk 3
      ⟨905, 913, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_139 :
    m9t05_06ba_odBoxOk 3
      ⟨913, 921, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_140 :
    m9t05_06ba_odBoxOk 3
      ⟨921, 929, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_141 :
    m9t05_06ba_odBoxOk 3
      ⟨929, 937, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_142 :
    m9t05_06ba_odBoxOk 3
      ⟨937, 945, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_143 :
    m9t05_06ba_odBoxOk 3
      ⟨945, 953, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_144 :
    m9t05_06ba_odBoxOk 3
      ⟨953, 961, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_145 :
    m9t05_06ba_odBoxOk 3
      ⟨961, 969, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_146 :
    m9t05_06ba_odBoxOk 3
      ⟨969, 985, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_147 :
    m9t05_06ba_odBoxOk 3
      ⟨985, 1001, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_148 :
    m9t05_06ba_odBoxOk 3
      ⟨1001, 1017, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_149 :
    m9t05_06ba_odBoxOk 3
      ⟨1017, 1033, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_150 :
    m9t05_06ba_odBoxOk 3
      ⟨1033, 1049, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_151 :
    m9t05_06ba_odBoxOk 3
      ⟨1049, 1065, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_152 :
    m9t05_06ba_odBoxOk 3
      ⟨1065, 1081, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_153 :
    m9t05_06ba_odBoxOk 3
      ⟨1081, 1097, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_154 :
    m9t05_06ba_odBoxOk 3
      ⟨1097, 1113, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_155 :
    m9t05_06ba_odBoxOk 3
      ⟨1113, 1129, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_156 :
    m9t05_06ba_odBoxOk 3
      ⟨1129, 1145, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_157 :
    m9t05_06ba_odBoxOk 3
      ⟨1145, 1161, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_158 :
    m9t05_06ba_odBoxOk 3
      ⟨1161, 1177, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_159 :
    m9t05_06ba_odBoxOk 3
      ⟨1177, 1193, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_160 :
    m9t05_06ba_odBoxOk 3
      ⟨1193, 1209, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_161 :
    m9t05_06ba_odBoxOk 3
      ⟨1209, 1241, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_162 :
    m9t05_06ba_odBoxOk 3
      ⟨1241, 1273, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_163 :
    m9t05_06ba_odBoxOk 3
      ⟨1273, 1305, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_164 :
    m9t05_06ba_odBoxOk 3
      ⟨1305, 1337, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_165 :
    m9t05_06ba_odBoxOk 3
      ⟨1337, 1369, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_166 :
    m9t05_06ba_odBoxOk 3
      ⟨1369, 1401, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_167 :
    m9t05_06ba_odBoxOk 3
      ⟨1401, 1433, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_168 :
    m9t05_06ba_odBoxOk 3
      ⟨1433, 1465, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_169 :
    m9t05_06ba_odBoxOk 3
      ⟨1465, 1497, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_170 :
    m9t05_06ba_odBoxOk 3
      ⟨1497, 1529, 128, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_171 :
    m9t05_06ba_odBoxOk 3
      ⟨1529, 1561, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_172 :
    m9t05_06ba_odBoxOk 3
      ⟨1561, 1593, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_173 :
    m9t05_06ba_odBoxOk 3
      ⟨1593, 1625, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_174 :
    m9t05_06ba_odBoxOk 3
      ⟨1625, 1689, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_175 :
    m9t05_06ba_odBoxOk 3
      ⟨1689, 1753, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_176 :
    m9t05_06ba_odBoxOk 3
      ⟨1753, 1817, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_177 :
    m9t05_06ba_odBoxOk 3
      ⟨1817, 1881, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_178 :
    m9t05_06ba_odBoxOk 3
      ⟨1881, 1945, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_179 :
    m9t05_06ba_odBoxOk 3
      ⟨1945, 2009, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_180 :
    m9t05_06ba_odBoxOk 3
      ⟨2009, 2073, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_181 :
    m9t05_06ba_odBoxOk 3
      ⟨2073, 2137, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_182 :
    m9t05_06ba_odBoxOk 3
      ⟨2137, 2201, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_183 :
    m9t05_06ba_odBoxOk 3
      ⟨2201, 2265, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_184 :
    m9t05_06ba_odBoxOk 3
      ⟨2265, 2329, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_185 :
    m9t05_06ba_odBoxOk 3
      ⟨2329, 2457, 128, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_186 :
    m9t05_06ba_odBoxOk 3
      ⟨2457, 2585, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_187 :
    m9t05_06ba_odBoxOk 3
      ⟨2585, 2713, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_188 :
    m9t05_06ba_odBoxOk 3
      ⟨2713, 2841, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_189 :
    m9t05_06ba_odBoxOk 3
      ⟨2841, 2969, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_190 :
    m9t05_06ba_odBoxOk 3
      ⟨2969, 3097, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_191 :
    m9t05_06ba_odBoxOk 3
      ⟨3097, 3225, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_192 :
    m9t05_06ba_odBoxOk 3
      ⟨3225, 3353, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_193 :
    m9t05_06ba_odBoxOk 3
      ⟨3353, 3481, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_194 :
    m9t05_06ba_odBoxOk 3
      ⟨3481, 3609, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_195 :
    m9t05_06ba_odBoxOk 3
      ⟨3609, 3865, 128, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_196 :
    m9t05_06ba_odBoxOk 3
      ⟨3865, 4121, 128, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_197 :
    m9t05_06ba_odBoxOk 3
      ⟨4121, 4377, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_198 :
    m9t05_06ba_odBoxOk 3
      ⟨4377, 4633, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_199 :
    m9t05_06ba_odBoxOk 3
      ⟨4633, 4889, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_200 :
    m9t05_06ba_odBoxOk 3
      ⟨4889, 5145, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_201 :
    m9t05_06ba_odBoxOk 3
      ⟨5145, 5401, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_202 :
    m9t05_06ba_odBoxOk 3
      ⟨5401, 5657, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_203 :
    m9t05_06ba_odBoxOk 3
      ⟨11314, 11801, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_204 :
    m9t05_06ba_odBoxOk 3
      ⟨11801, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 3
      48 1
      629 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 3
      48 1
      4 1 (m9t05_06ba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_59 <|
  hr
private theorem m9t05_06ba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 3
      48 1
      809 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 3
      48 1
      629 128 (m9t05_06ba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_119 <|
  hr
private theorem m9t05_06ba_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 3
      48 1
      2009 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 3
      48 1
      809 128 (m9t05_06ba_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_179 <|
  hr
private theorem m9t05_06ba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 3
      48 1
      2009 128 m9t05_06ba_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od3_204 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t05_06ba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 3
      48 1
      4 1 m9t05_06ba_od3_boxes = true :=
  m9t05_06ba_od3_ok_s0 <|
  m9t05_06ba_od3_ok_s1 <|
  m9t05_06ba_od3_ok_s2 <|
  m9t05_06ba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
