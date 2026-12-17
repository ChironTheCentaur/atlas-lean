/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM02abbCore

/-!
# Mixed Odd Chunk 3 for `[0.517531,0.517563]x[1.3998,1.3999]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6rsm_02abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rsm_02abb_od3_0 :
    b6rsm_02abb_odBoxOk 3
      ⟨256, 257, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_1 :
    b6rsm_02abb_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_2 :
    b6rsm_02abb_odBoxOk 3
      ⟨259, 261, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_3 :
    b6rsm_02abb_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_4 :
    b6rsm_02abb_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_5 :
    b6rsm_02abb_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_6 :
    b6rsm_02abb_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_7 :
    b6rsm_02abb_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_8 :
    b6rsm_02abb_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_9 :
    b6rsm_02abb_odBoxOk 3
      ⟨273, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_10 :
    b6rsm_02abb_odBoxOk 3
      ⟨275, 277, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_11 :
    b6rsm_02abb_odBoxOk 3
      ⟨277, 279, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_12 :
    b6rsm_02abb_odBoxOk 3
      ⟨279, 281, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_13 :
    b6rsm_02abb_odBoxOk 3
      ⟨281, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_14 :
    b6rsm_02abb_odBoxOk 3
      ⟨283, 285, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_15 :
    b6rsm_02abb_odBoxOk 3
      ⟨285, 287, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_16 :
    b6rsm_02abb_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_17 :
    b6rsm_02abb_odBoxOk 3
      ⟨576, 577, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_18 :
    b6rsm_02abb_odBoxOk 3
      ⟨577, 578, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_19 :
    b6rsm_02abb_odBoxOk 3
      ⟨578, 579, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_20 :
    b6rsm_02abb_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_21 :
    b6rsm_02abb_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_22 :
    b6rsm_02abb_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_23 :
    b6rsm_02abb_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_24 :
    b6rsm_02abb_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_25 :
    b6rsm_02abb_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_26 :
    b6rsm_02abb_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_27 :
    b6rsm_02abb_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_28 :
    b6rsm_02abb_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_29 :
    b6rsm_02abb_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_30 :
    b6rsm_02abb_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_31 :
    b6rsm_02abb_odBoxOk 3
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_32 :
    b6rsm_02abb_odBoxOk 3
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_33 :
    b6rsm_02abb_odBoxOk 3
      ⟨592, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_34 :
    b6rsm_02abb_odBoxOk 3
      ⟨593, 594, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_35 :
    b6rsm_02abb_odBoxOk 3
      ⟨594, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_36 :
    b6rsm_02abb_odBoxOk 3
      ⟨595, 596, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_37 :
    b6rsm_02abb_odBoxOk 3
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_38 :
    b6rsm_02abb_odBoxOk 3
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_39 :
    b6rsm_02abb_odBoxOk 3
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_40 :
    b6rsm_02abb_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_41 :
    b6rsm_02abb_odBoxOk 3
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_42 :
    b6rsm_02abb_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_43 :
    b6rsm_02abb_odBoxOk 3
      ⟨602, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_44 :
    b6rsm_02abb_odBoxOk 3
      ⟨603, 604, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_45 :
    b6rsm_02abb_odBoxOk 3
      ⟨604, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_46 :
    b6rsm_02abb_odBoxOk 3
      ⟨605, 607, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_47 :
    b6rsm_02abb_odBoxOk 3
      ⟨607, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_48 :
    b6rsm_02abb_odBoxOk 3
      ⟨609, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_49 :
    b6rsm_02abb_odBoxOk 3
      ⟨611, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_50 :
    b6rsm_02abb_odBoxOk 3
      ⟨613, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_51 :
    b6rsm_02abb_odBoxOk 3
      ⟨615, 617, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_52 :
    b6rsm_02abb_odBoxOk 3
      ⟨617, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_53 :
    b6rsm_02abb_odBoxOk 3
      ⟨619, 621, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_54 :
    b6rsm_02abb_odBoxOk 3
      ⟨621, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_55 :
    b6rsm_02abb_odBoxOk 3
      ⟨623, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_56 :
    b6rsm_02abb_odBoxOk 3
      ⟨625, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_57 :
    b6rsm_02abb_odBoxOk 3
      ⟨627, 631, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_58 :
    b6rsm_02abb_odBoxOk 3
      ⟨631, 635, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_59 :
    b6rsm_02abb_odBoxOk 3
      ⟨635, 639, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_60 :
    b6rsm_02abb_odBoxOk 3
      ⟨639, 643, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_61 :
    b6rsm_02abb_odBoxOk 3
      ⟨643, 647, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_62 :
    b6rsm_02abb_odBoxOk 3
      ⟨647, 651, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_63 :
    b6rsm_02abb_odBoxOk 3
      ⟨651, 655, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_64 :
    b6rsm_02abb_odBoxOk 3
      ⟨655, 659, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_65 :
    b6rsm_02abb_odBoxOk 3
      ⟨659, 663, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_66 :
    b6rsm_02abb_odBoxOk 3
      ⟨663, 667, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_67 :
    b6rsm_02abb_odBoxOk 3
      ⟨667, 671, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_68 :
    b6rsm_02abb_odBoxOk 3
      ⟨671, 675, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_69 :
    b6rsm_02abb_odBoxOk 3
      ⟨675, 679, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_70 :
    b6rsm_02abb_odBoxOk 3
      ⟨679, 683, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_71 :
    b6rsm_02abb_odBoxOk 3
      ⟨683, 687, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_72 :
    b6rsm_02abb_odBoxOk 3
      ⟨687, 691, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_73 :
    b6rsm_02abb_odBoxOk 3
      ⟨691, 695, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_74 :
    b6rsm_02abb_odBoxOk 3
      ⟨695, 699, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_75 :
    b6rsm_02abb_odBoxOk 3
      ⟨699, 703, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_76 :
    b6rsm_02abb_odBoxOk 3
      ⟨703, 707, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_77 :
    b6rsm_02abb_odBoxOk 3
      ⟨707, 711, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_78 :
    b6rsm_02abb_odBoxOk 3
      ⟨711, 715, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_79 :
    b6rsm_02abb_odBoxOk 3
      ⟨715, 719, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_80 :
    b6rsm_02abb_odBoxOk 3
      ⟨719, 723, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_81 :
    b6rsm_02abb_odBoxOk 3
      ⟨723, 727, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_82 :
    b6rsm_02abb_odBoxOk 3
      ⟨727, 731, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_83 :
    b6rsm_02abb_odBoxOk 3
      ⟨731, 735, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_84 :
    b6rsm_02abb_odBoxOk 3
      ⟨735, 739, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_85 :
    b6rsm_02abb_odBoxOk 3
      ⟨739, 743, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_86 :
    b6rsm_02abb_odBoxOk 3
      ⟨743, 747, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_87 :
    b6rsm_02abb_odBoxOk 3
      ⟨747, 751, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_88 :
    b6rsm_02abb_odBoxOk 3
      ⟨751, 755, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_89 :
    b6rsm_02abb_odBoxOk 3
      ⟨755, 759, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_90 :
    b6rsm_02abb_odBoxOk 3
      ⟨759, 763, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_91 :
    b6rsm_02abb_odBoxOk 3
      ⟨763, 767, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_92 :
    b6rsm_02abb_odBoxOk 3
      ⟨767, 771, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_93 :
    b6rsm_02abb_odBoxOk 3
      ⟨771, 775, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_94 :
    b6rsm_02abb_odBoxOk 3
      ⟨775, 779, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_95 :
    b6rsm_02abb_odBoxOk 3
      ⟨779, 783, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_96 :
    b6rsm_02abb_odBoxOk 3
      ⟨783, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_97 :
    b6rsm_02abb_odBoxOk 3
      ⟨787, 791, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_98 :
    b6rsm_02abb_odBoxOk 3
      ⟨791, 795, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_99 :
    b6rsm_02abb_odBoxOk 3
      ⟨795, 799, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_100 :
    b6rsm_02abb_odBoxOk 3
      ⟨799, 803, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_101 :
    b6rsm_02abb_odBoxOk 3
      ⟨803, 807, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_102 :
    b6rsm_02abb_odBoxOk 3
      ⟨807, 811, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_103 :
    b6rsm_02abb_odBoxOk 3
      ⟨811, 815, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_104 :
    b6rsm_02abb_odBoxOk 3
      ⟨815, 819, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_105 :
    b6rsm_02abb_odBoxOk 3
      ⟨819, 823, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_106 :
    b6rsm_02abb_odBoxOk 3
      ⟨823, 827, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_107 :
    b6rsm_02abb_odBoxOk 3
      ⟨827, 831, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_108 :
    b6rsm_02abb_odBoxOk 3
      ⟨831, 835, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_109 :
    b6rsm_02abb_odBoxOk 3
      ⟨835, 839, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_110 :
    b6rsm_02abb_odBoxOk 3
      ⟨839, 843, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_111 :
    b6rsm_02abb_odBoxOk 3
      ⟨843, 847, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_112 :
    b6rsm_02abb_odBoxOk 3
      ⟨847, 851, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_113 :
    b6rsm_02abb_odBoxOk 3
      ⟨851, 855, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_114 :
    b6rsm_02abb_odBoxOk 3
      ⟨855, 859, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_115 :
    b6rsm_02abb_odBoxOk 3
      ⟨859, 867, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_116 :
    b6rsm_02abb_odBoxOk 3
      ⟨867, 875, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_117 :
    b6rsm_02abb_odBoxOk 3
      ⟨875, 883, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_118 :
    b6rsm_02abb_odBoxOk 3
      ⟨883, 891, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_119 :
    b6rsm_02abb_odBoxOk 3
      ⟨891, 899, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_120 :
    b6rsm_02abb_odBoxOk 3
      ⟨899, 907, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_121 :
    b6rsm_02abb_odBoxOk 3
      ⟨907, 915, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_122 :
    b6rsm_02abb_odBoxOk 3
      ⟨915, 923, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_123 :
    b6rsm_02abb_odBoxOk 3
      ⟨923, 931, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_124 :
    b6rsm_02abb_odBoxOk 3
      ⟨931, 939, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_125 :
    b6rsm_02abb_odBoxOk 3
      ⟨939, 947, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_126 :
    b6rsm_02abb_odBoxOk 3
      ⟨947, 955, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_127 :
    b6rsm_02abb_odBoxOk 3
      ⟨955, 963, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_128 :
    b6rsm_02abb_odBoxOk 3
      ⟨963, 979, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_129 :
    b6rsm_02abb_odBoxOk 3
      ⟨979, 995, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_130 :
    b6rsm_02abb_odBoxOk 3
      ⟨995, 1011, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_131 :
    b6rsm_02abb_odBoxOk 3
      ⟨1011, 1027, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_132 :
    b6rsm_02abb_odBoxOk 3
      ⟨1027, 1043, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_133 :
    b6rsm_02abb_odBoxOk 3
      ⟨1043, 1059, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_134 :
    b6rsm_02abb_odBoxOk 3
      ⟨1059, 1075, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_135 :
    b6rsm_02abb_odBoxOk 3
      ⟨1075, 1091, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_136 :
    b6rsm_02abb_odBoxOk 3
      ⟨1091, 1107, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_137 :
    b6rsm_02abb_odBoxOk 3
      ⟨1107, 1123, 128, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_138 :
    b6rsm_02abb_odBoxOk 3
      ⟨1123, 1139, 128, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_139 :
    b6rsm_02abb_odBoxOk 3
      ⟨1139, 1155, 128, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_140 :
    b6rsm_02abb_odBoxOk 3
      ⟨1155, 1171, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_141 :
    b6rsm_02abb_odBoxOk 3
      ⟨1171, 1187, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_142 :
    b6rsm_02abb_odBoxOk 3
      ⟨1187, 1203, 128, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_143 :
    b6rsm_02abb_odBoxOk 3
      ⟨1203, 1235, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_144 :
    b6rsm_02abb_odBoxOk 3
      ⟨1235, 1267, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_145 :
    b6rsm_02abb_odBoxOk 3
      ⟨1267, 1299, 128, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_146 :
    b6rsm_02abb_odBoxOk 3
      ⟨1299, 1331, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_147 :
    b6rsm_02abb_odBoxOk 3
      ⟨1331, 1363, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_148 :
    b6rsm_02abb_odBoxOk 3
      ⟨1363, 1395, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_149 :
    b6rsm_02abb_odBoxOk 3
      ⟨1395, 1427, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_150 :
    b6rsm_02abb_odBoxOk 3
      ⟨1427, 1459, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_151 :
    b6rsm_02abb_odBoxOk 3
      ⟨1459, 1491, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_152 :
    b6rsm_02abb_odBoxOk 3
      ⟨1491, 1523, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_153 :
    b6rsm_02abb_odBoxOk 3
      ⟨1523, 1555, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_154 :
    b6rsm_02abb_odBoxOk 3
      ⟨1555, 1587, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_155 :
    b6rsm_02abb_odBoxOk 3
      ⟨1587, 1619, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_156 :
    b6rsm_02abb_odBoxOk 3
      ⟨1619, 1651, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_157 :
    b6rsm_02abb_odBoxOk 3
      ⟨1651, 1683, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_158 :
    b6rsm_02abb_odBoxOk 3
      ⟨1683, 1747, 128, 35, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_159 :
    b6rsm_02abb_odBoxOk 3
      ⟨1747, 1811, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_160 :
    b6rsm_02abb_odBoxOk 3
      ⟨1811, 1875, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_161 :
    b6rsm_02abb_odBoxOk 3
      ⟨1875, 1939, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_162 :
    b6rsm_02abb_odBoxOk 3
      ⟨1939, 2003, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_163 :
    b6rsm_02abb_odBoxOk 3
      ⟨2003, 2067, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_164 :
    b6rsm_02abb_odBoxOk 3
      ⟨2067, 2131, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_165 :
    b6rsm_02abb_odBoxOk 3
      ⟨2131, 2195, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_166 :
    b6rsm_02abb_odBoxOk 3
      ⟨2195, 2259, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_167 :
    b6rsm_02abb_odBoxOk 3
      ⟨2259, 2323, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_168 :
    b6rsm_02abb_odBoxOk 3
      ⟨2323, 2387, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_169 :
    b6rsm_02abb_odBoxOk 3
      ⟨2387, 2451, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_170 :
    b6rsm_02abb_odBoxOk 3
      ⟨2451, 2579, 128, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_171 :
    b6rsm_02abb_odBoxOk 3
      ⟨2579, 2707, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_172 :
    b6rsm_02abb_odBoxOk 3
      ⟨2707, 2835, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_173 :
    b6rsm_02abb_odBoxOk 3
      ⟨2835, 2963, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_174 :
    b6rsm_02abb_odBoxOk 3
      ⟨2963, 3091, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_175 :
    b6rsm_02abb_odBoxOk 3
      ⟨3091, 3219, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_176 :
    b6rsm_02abb_odBoxOk 3
      ⟨3219, 3347, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_177 :
    b6rsm_02abb_odBoxOk 3
      ⟨3347, 3475, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_178 :
    b6rsm_02abb_odBoxOk 3
      ⟨3475, 3603, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_179 :
    b6rsm_02abb_odBoxOk 3
      ⟨3603, 3731, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_180 :
    b6rsm_02abb_odBoxOk 3
      ⟨3731, 3987, 128, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_181 :
    b6rsm_02abb_odBoxOk 3
      ⟨3987, 4243, 128, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_182 :
    b6rsm_02abb_odBoxOk 3
      ⟨4243, 4499, 128, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_183 :
    b6rsm_02abb_odBoxOk 3
      ⟨4499, 4755, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_184 :
    b6rsm_02abb_odBoxOk 3
      ⟨4755, 5011, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_185 :
    b6rsm_02abb_odBoxOk 3
      ⟨5011, 5267, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_186 :
    b6rsm_02abb_odBoxOk 3
      ⟨5267, 5523, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_187 :
    b6rsm_02abb_odBoxOk 3
      ⟨5523, 5779, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_188 :
    b6rsm_02abb_odBoxOk 3
      ⟨5779, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 3
      48 1
      639 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 3
      48 1
      4 1 (b6rsm_02abb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_59 <|
  hr
private theorem b6rsm_02abb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 3
      48 1
      899 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 3
      48 1
      639 128 (b6rsm_02abb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_119 <|
  hr
private theorem b6rsm_02abb_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 3
      48 1
      3731 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 3
      48 1
      899 128 (b6rsm_02abb_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_179 <|
  hr
private theorem b6rsm_02abb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 3
      48 1
      3731 128 b6rsm_02abb_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od3_188 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6rsm_02abb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 3
      48 1
      4 1 b6rsm_02abb_od3_boxes = true :=
  b6rsm_02abb_od3_ok_s0 <|
  b6rsm_02abb_od3_ok_s1 <|
  b6rsm_02abb_od3_ok_s2 <|
  b6rsm_02abb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
