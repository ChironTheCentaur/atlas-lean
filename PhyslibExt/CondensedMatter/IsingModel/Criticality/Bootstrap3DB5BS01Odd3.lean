/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BS01Core

/-!
# Mixed Odd Chunk 3 for `[0.5177,0.5184]x[1.3915,1.392]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b5bs_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bs_01_od3_0 :
    b5bs_01_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_1 :
    b5bs_01_odBoxOk 3
      ⟨257, 259, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_2 :
    b5bs_01_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_3 :
    b5bs_01_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_4 :
    b5bs_01_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_5 :
    b5bs_01_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_6 :
    b5bs_01_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_7 :
    b5bs_01_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_8 :
    b5bs_01_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_9 :
    b5bs_01_odBoxOk 3
      ⟨273, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_10 :
    b5bs_01_odBoxOk 3
      ⟨275, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_11 :
    b5bs_01_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_12 :
    b5bs_01_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_13 :
    b5bs_01_odBoxOk 3
      ⟨281, 282, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_14 :
    b5bs_01_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_15 :
    b5bs_01_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_16 :
    b5bs_01_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_17 :
    b5bs_01_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_18 :
    b5bs_01_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_19 :
    b5bs_01_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_20 :
    b5bs_01_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_21 :
    b5bs_01_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_22 :
    b5bs_01_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_23 :
    b5bs_01_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_24 :
    b5bs_01_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_25 :
    b5bs_01_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_26 :
    b5bs_01_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_27 :
    b5bs_01_odBoxOk 3
      ⟨583, 584, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_28 :
    b5bs_01_odBoxOk 3
      ⟨584, 585, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_29 :
    b5bs_01_odBoxOk 3
      ⟨585, 586, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_30 :
    b5bs_01_odBoxOk 3
      ⟨586, 587, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_31 :
    b5bs_01_odBoxOk 3
      ⟨587, 588, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_32 :
    b5bs_01_odBoxOk 3
      ⟨588, 589, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_33 :
    b5bs_01_odBoxOk 3
      ⟨589, 590, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_34 :
    b5bs_01_odBoxOk 3
      ⟨590, 591, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_35 :
    b5bs_01_odBoxOk 3
      ⟨591, 592, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_36 :
    b5bs_01_odBoxOk 3
      ⟨592, 593, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_37 :
    b5bs_01_odBoxOk 3
      ⟨593, 594, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_38 :
    b5bs_01_odBoxOk 3
      ⟨594, 595, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_39 :
    b5bs_01_odBoxOk 3
      ⟨595, 596, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_40 :
    b5bs_01_odBoxOk 3
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_41 :
    b5bs_01_odBoxOk 3
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_42 :
    b5bs_01_odBoxOk 3
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_43 :
    b5bs_01_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_44 :
    b5bs_01_odBoxOk 3
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_45 :
    b5bs_01_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_46 :
    b5bs_01_odBoxOk 3
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_47 :
    b5bs_01_odBoxOk 3
      ⟨603, 604, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_48 :
    b5bs_01_odBoxOk 3
      ⟨604, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_49 :
    b5bs_01_odBoxOk 3
      ⟨605, 607, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_50 :
    b5bs_01_odBoxOk 3
      ⟨607, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_51 :
    b5bs_01_odBoxOk 3
      ⟨609, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_52 :
    b5bs_01_odBoxOk 3
      ⟨611, 613, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_53 :
    b5bs_01_odBoxOk 3
      ⟨613, 615, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_54 :
    b5bs_01_odBoxOk 3
      ⟨615, 617, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_55 :
    b5bs_01_odBoxOk 3
      ⟨617, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_56 :
    b5bs_01_odBoxOk 3
      ⟨619, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_57 :
    b5bs_01_odBoxOk 3
      ⟨621, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_58 :
    b5bs_01_odBoxOk 3
      ⟨623, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_59 :
    b5bs_01_odBoxOk 3
      ⟨625, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_60 :
    b5bs_01_odBoxOk 3
      ⟨627, 629, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_61 :
    b5bs_01_odBoxOk 3
      ⟨629, 631, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_62 :
    b5bs_01_odBoxOk 3
      ⟨631, 633, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_63 :
    b5bs_01_odBoxOk 3
      ⟨633, 635, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_64 :
    b5bs_01_odBoxOk 3
      ⟨635, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_65 :
    b5bs_01_odBoxOk 3
      ⟨637, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_66 :
    b5bs_01_odBoxOk 3
      ⟨639, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_67 :
    b5bs_01_odBoxOk 3
      ⟨641, 643, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_68 :
    b5bs_01_odBoxOk 3
      ⟨643, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_69 :
    b5bs_01_odBoxOk 3
      ⟨645, 647, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_70 :
    b5bs_01_odBoxOk 3
      ⟨647, 649, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_71 :
    b5bs_01_odBoxOk 3
      ⟨649, 651, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_72 :
    b5bs_01_odBoxOk 3
      ⟨651, 653, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_73 :
    b5bs_01_odBoxOk 3
      ⟨653, 655, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_74 :
    b5bs_01_odBoxOk 3
      ⟨655, 657, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_75 :
    b5bs_01_odBoxOk 3
      ⟨657, 659, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_76 :
    b5bs_01_odBoxOk 3
      ⟨659, 661, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_77 :
    b5bs_01_odBoxOk 3
      ⟨661, 663, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_78 :
    b5bs_01_odBoxOk 3
      ⟨663, 665, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_79 :
    b5bs_01_odBoxOk 3
      ⟨665, 667, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_80 :
    b5bs_01_odBoxOk 3
      ⟨667, 669, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_81 :
    b5bs_01_odBoxOk 3
      ⟨669, 671, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_82 :
    b5bs_01_odBoxOk 3
      ⟨671, 673, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_83 :
    b5bs_01_odBoxOk 3
      ⟨673, 675, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_84 :
    b5bs_01_odBoxOk 3
      ⟨675, 677, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_85 :
    b5bs_01_odBoxOk 3
      ⟨677, 679, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_86 :
    b5bs_01_odBoxOk 3
      ⟨679, 681, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_87 :
    b5bs_01_odBoxOk 3
      ⟨681, 683, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_88 :
    b5bs_01_odBoxOk 3
      ⟨683, 685, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_89 :
    b5bs_01_odBoxOk 3
      ⟨685, 687, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_90 :
    b5bs_01_odBoxOk 3
      ⟨687, 689, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_91 :
    b5bs_01_odBoxOk 3
      ⟨689, 691, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_92 :
    b5bs_01_odBoxOk 3
      ⟨691, 693, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_93 :
    b5bs_01_odBoxOk 3
      ⟨693, 695, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_94 :
    b5bs_01_odBoxOk 3
      ⟨695, 697, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_95 :
    b5bs_01_odBoxOk 3
      ⟨697, 699, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_96 :
    b5bs_01_odBoxOk 3
      ⟨699, 701, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_97 :
    b5bs_01_odBoxOk 3
      ⟨701, 703, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_98 :
    b5bs_01_odBoxOk 3
      ⟨703, 705, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_99 :
    b5bs_01_odBoxOk 3
      ⟨705, 707, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_100 :
    b5bs_01_odBoxOk 3
      ⟨707, 709, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_101 :
    b5bs_01_odBoxOk 3
      ⟨709, 711, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_102 :
    b5bs_01_odBoxOk 3
      ⟨711, 713, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_103 :
    b5bs_01_odBoxOk 3
      ⟨713, 715, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_104 :
    b5bs_01_odBoxOk 3
      ⟨715, 717, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_105 :
    b5bs_01_odBoxOk 3
      ⟨717, 719, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_106 :
    b5bs_01_odBoxOk 3
      ⟨719, 721, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_107 :
    b5bs_01_odBoxOk 3
      ⟨721, 723, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_108 :
    b5bs_01_odBoxOk 3
      ⟨723, 725, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_109 :
    b5bs_01_odBoxOk 3
      ⟨725, 727, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_110 :
    b5bs_01_odBoxOk 3
      ⟨727, 729, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_111 :
    b5bs_01_odBoxOk 3
      ⟨729, 731, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_112 :
    b5bs_01_odBoxOk 3
      ⟨731, 733, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_113 :
    b5bs_01_odBoxOk 3
      ⟨733, 735, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_114 :
    b5bs_01_odBoxOk 3
      ⟨735, 737, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_115 :
    b5bs_01_odBoxOk 3
      ⟨737, 739, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_116 :
    b5bs_01_odBoxOk 3
      ⟨739, 741, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_117 :
    b5bs_01_odBoxOk 3
      ⟨741, 745, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_118 :
    b5bs_01_odBoxOk 3
      ⟨745, 749, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_119 :
    b5bs_01_odBoxOk 3
      ⟨749, 753, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_120 :
    b5bs_01_odBoxOk 3
      ⟨753, 757, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_121 :
    b5bs_01_odBoxOk 3
      ⟨757, 761, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_122 :
    b5bs_01_odBoxOk 3
      ⟨761, 765, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_123 :
    b5bs_01_odBoxOk 3
      ⟨765, 769, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_124 :
    b5bs_01_odBoxOk 3
      ⟨769, 773, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_125 :
    b5bs_01_odBoxOk 3
      ⟨773, 777, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_126 :
    b5bs_01_odBoxOk 3
      ⟨777, 781, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_127 :
    b5bs_01_odBoxOk 3
      ⟨781, 785, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_128 :
    b5bs_01_odBoxOk 3
      ⟨785, 789, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_129 :
    b5bs_01_odBoxOk 3
      ⟨789, 797, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_130 :
    b5bs_01_odBoxOk 3
      ⟨797, 805, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_131 :
    b5bs_01_odBoxOk 3
      ⟨805, 813, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_132 :
    b5bs_01_odBoxOk 3
      ⟨813, 821, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_133 :
    b5bs_01_odBoxOk 3
      ⟨821, 829, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_134 :
    b5bs_01_odBoxOk 3
      ⟨829, 837, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_135 :
    b5bs_01_odBoxOk 3
      ⟨837, 845, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_136 :
    b5bs_01_odBoxOk 3
      ⟨845, 853, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_137 :
    b5bs_01_odBoxOk 3
      ⟨853, 861, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_138 :
    b5bs_01_odBoxOk 3
      ⟨861, 869, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_139 :
    b5bs_01_odBoxOk 3
      ⟨869, 877, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_140 :
    b5bs_01_odBoxOk 3
      ⟨877, 885, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_141 :
    b5bs_01_odBoxOk 3
      ⟨885, 893, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_142 :
    b5bs_01_odBoxOk 3
      ⟨893, 909, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_143 :
    b5bs_01_odBoxOk 3
      ⟨909, 925, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_144 :
    b5bs_01_odBoxOk 3
      ⟨925, 941, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_145 :
    b5bs_01_odBoxOk 3
      ⟨941, 957, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_146 :
    b5bs_01_odBoxOk 3
      ⟨957, 973, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_147 :
    b5bs_01_odBoxOk 3
      ⟨973, 989, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_148 :
    b5bs_01_odBoxOk 3
      ⟨989, 1005, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_149 :
    b5bs_01_odBoxOk 3
      ⟨1005, 1021, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_150 :
    b5bs_01_odBoxOk 3
      ⟨1021, 1037, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_151 :
    b5bs_01_odBoxOk 3
      ⟨1037, 1053, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_152 :
    b5bs_01_odBoxOk 3
      ⟨1053, 1069, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_153 :
    b5bs_01_odBoxOk 3
      ⟨1069, 1085, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_154 :
    b5bs_01_odBoxOk 3
      ⟨1085, 1101, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_155 :
    b5bs_01_odBoxOk 3
      ⟨1101, 1117, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_156 :
    b5bs_01_odBoxOk 3
      ⟨1117, 1133, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_157 :
    b5bs_01_odBoxOk 3
      ⟨1133, 1149, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_158 :
    b5bs_01_odBoxOk 3
      ⟨1149, 1165, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_159 :
    b5bs_01_odBoxOk 3
      ⟨1165, 1181, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_160 :
    b5bs_01_odBoxOk 3
      ⟨1181, 1213, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_161 :
    b5bs_01_odBoxOk 3
      ⟨1213, 1245, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_162 :
    b5bs_01_odBoxOk 3
      ⟨1245, 1277, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_163 :
    b5bs_01_odBoxOk 3
      ⟨1277, 1309, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_164 :
    b5bs_01_odBoxOk 3
      ⟨1309, 1341, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_165 :
    b5bs_01_odBoxOk 3
      ⟨1341, 1373, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_166 :
    b5bs_01_odBoxOk 3
      ⟨1373, 1405, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_167 :
    b5bs_01_odBoxOk 3
      ⟨1405, 1437, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_168 :
    b5bs_01_odBoxOk 3
      ⟨1437, 1469, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_169 :
    b5bs_01_odBoxOk 3
      ⟨1469, 1501, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_170 :
    b5bs_01_odBoxOk 3
      ⟨1501, 1533, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_171 :
    b5bs_01_odBoxOk 3
      ⟨1533, 1565, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_172 :
    b5bs_01_odBoxOk 3
      ⟨1565, 1597, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_173 :
    b5bs_01_odBoxOk 3
      ⟨1597, 1629, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_174 :
    b5bs_01_odBoxOk 3
      ⟨1629, 1661, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_175 :
    b5bs_01_odBoxOk 3
      ⟨1661, 1693, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_176 :
    b5bs_01_odBoxOk 3
      ⟨1693, 1725, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_177 :
    b5bs_01_odBoxOk 3
      ⟨1725, 1757, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_178 :
    b5bs_01_odBoxOk 3
      ⟨1757, 1789, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_179 :
    b5bs_01_odBoxOk 3
      ⟨1789, 1853, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_180 :
    b5bs_01_odBoxOk 3
      ⟨1853, 1917, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_181 :
    b5bs_01_odBoxOk 3
      ⟨1917, 1981, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_182 :
    b5bs_01_odBoxOk 3
      ⟨1981, 2045, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_183 :
    b5bs_01_odBoxOk 3
      ⟨2045, 2109, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_184 :
    b5bs_01_odBoxOk 3
      ⟨2109, 2173, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_185 :
    b5bs_01_odBoxOk 3
      ⟨2173, 2237, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_186 :
    b5bs_01_odBoxOk 3
      ⟨2237, 2301, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_187 :
    b5bs_01_odBoxOk 3
      ⟨2301, 2365, 128, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_188 :
    b5bs_01_odBoxOk 3
      ⟨2365, 2429, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_189 :
    b5bs_01_odBoxOk 3
      ⟨2429, 2493, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_190 :
    b5bs_01_odBoxOk 3
      ⟨2493, 2557, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_191 :
    b5bs_01_odBoxOk 3
      ⟨2557, 2685, 128, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_192 :
    b5bs_01_odBoxOk 3
      ⟨2685, 2813, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_193 :
    b5bs_01_odBoxOk 3
      ⟨2813, 2941, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_194 :
    b5bs_01_odBoxOk 3
      ⟨2941, 3069, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_195 :
    b5bs_01_odBoxOk 3
      ⟨3069, 3197, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_196 :
    b5bs_01_odBoxOk 3
      ⟨3197, 3325, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_197 :
    b5bs_01_odBoxOk 3
      ⟨3325, 3453, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_198 :
    b5bs_01_odBoxOk 3
      ⟨3453, 3581, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_199 :
    b5bs_01_odBoxOk 3
      ⟨3581, 3709, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_200 :
    b5bs_01_odBoxOk 3
      ⟨3709, 3837, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_201 :
    b5bs_01_odBoxOk 3
      ⟨3837, 3965, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_202 :
    b5bs_01_odBoxOk 3
      ⟨3965, 4221, 128, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_203 :
    b5bs_01_odBoxOk 3
      ⟨4221, 4477, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_204 :
    b5bs_01_odBoxOk 3
      ⟨4477, 4733, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_205 :
    b5bs_01_odBoxOk 3
      ⟨4733, 4989, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_206 :
    b5bs_01_odBoxOk 3
      ⟨4989, 5245, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_207 :
    b5bs_01_odBoxOk 3
      ⟨5245, 5501, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_208 :
    b5bs_01_odBoxOk 3
      ⟨5501, 5757, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_209 :
    b5bs_01_odBoxOk 3
      ⟨5757, 6144, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_pPos b5bs_01_pNeg b5bs_01_pPosCol b5bs_01_pNegCol
      5177 5184 13915 13920 10000 3
      48 1
      627 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_pPos b5bs_01_pNeg b5bs_01_pPosCol b5bs_01_pNegCol
      5177 5184 13915 13920 10000 3
      48 1
      4 1 (b5bs_01_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_59 <|
  hr
private theorem b5bs_01_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_pPos b5bs_01_pNeg b5bs_01_pPosCol b5bs_01_pNegCol
      5177 5184 13915 13920 10000 3
      48 1
      753 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_pPos b5bs_01_pNeg b5bs_01_pPosCol b5bs_01_pNegCol
      5177 5184 13915 13920 10000 3
      48 1
      627 128 (b5bs_01_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_119 <|
  hr
private theorem b5bs_01_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_pPos b5bs_01_pNeg b5bs_01_pPosCol b5bs_01_pNegCol
      5177 5184 13915 13920 10000 3
      48 1
      1853 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_pPos b5bs_01_pNeg b5bs_01_pPosCol b5bs_01_pNegCol
      5177 5184 13915 13920 10000 3
      48 1
      753 128 (b5bs_01_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_179 <|
  hr
private theorem b5bs_01_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_pPos b5bs_01_pNeg b5bs_01_pPosCol b5bs_01_pNegCol
      5177 5184 13915 13920 10000 3
      48 1
      1853 128 b5bs_01_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od3_209 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bs_01_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_pPos b5bs_01_pNeg b5bs_01_pPosCol b5bs_01_pNegCol
      5177 5184 13915 13920 10000 3
      48 1
      4 1 b5bs_01_od3_boxes = true :=
  b5bs_01_od3_ok_s0 <|
  b5bs_01_od3_ok_s1 <|
  b5bs_01_od3_ok_s2 <|
  b5bs_01_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
