/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0301Core

/-!
# Mixed Odd Chunk 3 for `[0.515,0.516]x[1.3885,1.389]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t03_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t03_01_od3_0 :
    m9t03_01_odBoxOk 3
      ⟨256, 257, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_1 :
    m9t03_01_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_2 :
    m9t03_01_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_3 :
    m9t03_01_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_4 :
    m9t03_01_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_5 :
    m9t03_01_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_6 :
    m9t03_01_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_7 :
    m9t03_01_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_8 :
    m9t03_01_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_9 :
    m9t03_01_odBoxOk 3
      ⟨273, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_10 :
    m9t03_01_odBoxOk 3
      ⟨275, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_11 :
    m9t03_01_odBoxOk 3
      ⟨277, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_12 :
    m9t03_01_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_13 :
    m9t03_01_odBoxOk 3
      ⟨281, 283, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_14 :
    m9t03_01_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_15 :
    m9t03_01_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_16 :
    m9t03_01_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_17 :
    m9t03_01_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_18 :
    m9t03_01_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_19 :
    m9t03_01_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_20 :
    m9t03_01_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_21 :
    m9t03_01_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_22 :
    m9t03_01_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_23 :
    m9t03_01_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_24 :
    m9t03_01_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_25 :
    m9t03_01_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_26 :
    m9t03_01_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_27 :
    m9t03_01_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_28 :
    m9t03_01_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_29 :
    m9t03_01_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_30 :
    m9t03_01_odBoxOk 3
      ⟨587, 588, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_31 :
    m9t03_01_odBoxOk 3
      ⟨588, 589, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_32 :
    m9t03_01_odBoxOk 3
      ⟨589, 590, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_33 :
    m9t03_01_odBoxOk 3
      ⟨590, 591, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_34 :
    m9t03_01_odBoxOk 3
      ⟨591, 592, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_35 :
    m9t03_01_odBoxOk 3
      ⟨592, 593, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_36 :
    m9t03_01_odBoxOk 3
      ⟨593, 594, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_37 :
    m9t03_01_odBoxOk 3
      ⟨594, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_38 :
    m9t03_01_odBoxOk 3
      ⟨595, 596, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_39 :
    m9t03_01_odBoxOk 3
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_40 :
    m9t03_01_odBoxOk 3
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_41 :
    m9t03_01_odBoxOk 3
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_42 :
    m9t03_01_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_43 :
    m9t03_01_odBoxOk 3
      ⟨600, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_44 :
    m9t03_01_odBoxOk 3
      ⟨601, 602, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_45 :
    m9t03_01_odBoxOk 3
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_46 :
    m9t03_01_odBoxOk 3
      ⟨603, 604, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_47 :
    m9t03_01_odBoxOk 3
      ⟨604, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_48 :
    m9t03_01_odBoxOk 3
      ⟨605, 607, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_49 :
    m9t03_01_odBoxOk 3
      ⟨607, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_50 :
    m9t03_01_odBoxOk 3
      ⟨609, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_51 :
    m9t03_01_odBoxOk 3
      ⟨611, 613, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_52 :
    m9t03_01_odBoxOk 3
      ⟨613, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_53 :
    m9t03_01_odBoxOk 3
      ⟨615, 617, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_54 :
    m9t03_01_odBoxOk 3
      ⟨617, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_55 :
    m9t03_01_odBoxOk 3
      ⟨619, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_56 :
    m9t03_01_odBoxOk 3
      ⟨621, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_57 :
    m9t03_01_odBoxOk 3
      ⟨623, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_58 :
    m9t03_01_odBoxOk 3
      ⟨625, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_59 :
    m9t03_01_odBoxOk 3
      ⟨627, 629, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_60 :
    m9t03_01_odBoxOk 3
      ⟨629, 631, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_61 :
    m9t03_01_odBoxOk 3
      ⟨631, 633, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_62 :
    m9t03_01_odBoxOk 3
      ⟨633, 635, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_63 :
    m9t03_01_odBoxOk 3
      ⟨635, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_64 :
    m9t03_01_odBoxOk 3
      ⟨637, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_65 :
    m9t03_01_odBoxOk 3
      ⟨639, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_66 :
    m9t03_01_odBoxOk 3
      ⟨641, 645, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_67 :
    m9t03_01_odBoxOk 3
      ⟨645, 649, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_68 :
    m9t03_01_odBoxOk 3
      ⟨649, 653, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_69 :
    m9t03_01_odBoxOk 3
      ⟨653, 657, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_70 :
    m9t03_01_odBoxOk 3
      ⟨657, 661, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_71 :
    m9t03_01_odBoxOk 3
      ⟨661, 665, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_72 :
    m9t03_01_odBoxOk 3
      ⟨665, 669, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_73 :
    m9t03_01_odBoxOk 3
      ⟨669, 673, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_74 :
    m9t03_01_odBoxOk 3
      ⟨673, 677, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_75 :
    m9t03_01_odBoxOk 3
      ⟨677, 681, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_76 :
    m9t03_01_odBoxOk 3
      ⟨681, 685, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_77 :
    m9t03_01_odBoxOk 3
      ⟨685, 689, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_78 :
    m9t03_01_odBoxOk 3
      ⟨689, 693, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_79 :
    m9t03_01_odBoxOk 3
      ⟨693, 697, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_80 :
    m9t03_01_odBoxOk 3
      ⟨697, 699, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_81 :
    m9t03_01_odBoxOk 3
      ⟨699, 701, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_82 :
    m9t03_01_odBoxOk 3
      ⟨701, 703, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_83 :
    m9t03_01_odBoxOk 3
      ⟨703, 705, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_84 :
    m9t03_01_odBoxOk 3
      ⟨705, 707, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_85 :
    m9t03_01_odBoxOk 3
      ⟨707, 709, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_86 :
    m9t03_01_odBoxOk 3
      ⟨709, 711, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_87 :
    m9t03_01_odBoxOk 3
      ⟨711, 713, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_88 :
    m9t03_01_odBoxOk 3
      ⟨713, 715, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_89 :
    m9t03_01_odBoxOk 3
      ⟨715, 717, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_90 :
    m9t03_01_odBoxOk 3
      ⟨717, 719, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_91 :
    m9t03_01_odBoxOk 3
      ⟨719, 721, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_92 :
    m9t03_01_odBoxOk 3
      ⟨721, 723, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_93 :
    m9t03_01_odBoxOk 3
      ⟨723, 725, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_94 :
    m9t03_01_odBoxOk 3
      ⟨725, 727, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_95 :
    m9t03_01_odBoxOk 3
      ⟨727, 729, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_96 :
    m9t03_01_odBoxOk 3
      ⟨729, 731, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_97 :
    m9t03_01_odBoxOk 3
      ⟨731, 733, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_98 :
    m9t03_01_odBoxOk 3
      ⟨733, 735, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_99 :
    m9t03_01_odBoxOk 3
      ⟨735, 737, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_100 :
    m9t03_01_odBoxOk 3
      ⟨737, 739, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_101 :
    m9t03_01_odBoxOk 3
      ⟨739, 741, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_102 :
    m9t03_01_odBoxOk 3
      ⟨741, 743, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_103 :
    m9t03_01_odBoxOk 3
      ⟨743, 745, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_104 :
    m9t03_01_odBoxOk 3
      ⟨745, 747, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_105 :
    m9t03_01_odBoxOk 3
      ⟨747, 749, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_106 :
    m9t03_01_odBoxOk 3
      ⟨749, 751, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_107 :
    m9t03_01_odBoxOk 3
      ⟨751, 753, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_108 :
    m9t03_01_odBoxOk 3
      ⟨753, 755, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_109 :
    m9t03_01_odBoxOk 3
      ⟨755, 757, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_110 :
    m9t03_01_odBoxOk 3
      ⟨757, 761, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_111 :
    m9t03_01_odBoxOk 3
      ⟨761, 765, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_112 :
    m9t03_01_odBoxOk 3
      ⟨765, 769, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_113 :
    m9t03_01_odBoxOk 3
      ⟨769, 773, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_114 :
    m9t03_01_odBoxOk 3
      ⟨773, 777, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_115 :
    m9t03_01_odBoxOk 3
      ⟨777, 781, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_116 :
    m9t03_01_odBoxOk 3
      ⟨781, 785, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_117 :
    m9t03_01_odBoxOk 3
      ⟨785, 789, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_118 :
    m9t03_01_odBoxOk 3
      ⟨789, 793, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_119 :
    m9t03_01_odBoxOk 3
      ⟨793, 797, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_120 :
    m9t03_01_odBoxOk 3
      ⟨797, 801, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_121 :
    m9t03_01_odBoxOk 3
      ⟨801, 805, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_122 :
    m9t03_01_odBoxOk 3
      ⟨805, 813, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_123 :
    m9t03_01_odBoxOk 3
      ⟨813, 821, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_124 :
    m9t03_01_odBoxOk 3
      ⟨821, 829, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_125 :
    m9t03_01_odBoxOk 3
      ⟨829, 837, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_126 :
    m9t03_01_odBoxOk 3
      ⟨837, 845, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_127 :
    m9t03_01_odBoxOk 3
      ⟨845, 853, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_128 :
    m9t03_01_odBoxOk 3
      ⟨853, 861, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_129 :
    m9t03_01_odBoxOk 3
      ⟨861, 869, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_130 :
    m9t03_01_odBoxOk 3
      ⟨869, 877, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_131 :
    m9t03_01_odBoxOk 3
      ⟨877, 885, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_132 :
    m9t03_01_odBoxOk 3
      ⟨885, 893, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_133 :
    m9t03_01_odBoxOk 3
      ⟨893, 901, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_134 :
    m9t03_01_odBoxOk 3
      ⟨901, 917, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_135 :
    m9t03_01_odBoxOk 3
      ⟨917, 933, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_136 :
    m9t03_01_odBoxOk 3
      ⟨933, 949, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_137 :
    m9t03_01_odBoxOk 3
      ⟨949, 965, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_138 :
    m9t03_01_odBoxOk 3
      ⟨965, 981, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_139 :
    m9t03_01_odBoxOk 3
      ⟨981, 997, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_140 :
    m9t03_01_odBoxOk 3
      ⟨997, 1013, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_141 :
    m9t03_01_odBoxOk 3
      ⟨1013, 1029, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_142 :
    m9t03_01_odBoxOk 3
      ⟨1029, 1045, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_143 :
    m9t03_01_odBoxOk 3
      ⟨1045, 1061, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_144 :
    m9t03_01_odBoxOk 3
      ⟨1061, 1077, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_145 :
    m9t03_01_odBoxOk 3
      ⟨1077, 1093, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_146 :
    m9t03_01_odBoxOk 3
      ⟨1093, 1109, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_147 :
    m9t03_01_odBoxOk 3
      ⟨1109, 1125, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_148 :
    m9t03_01_odBoxOk 3
      ⟨1125, 1141, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_149 :
    m9t03_01_odBoxOk 3
      ⟨1141, 1157, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_150 :
    m9t03_01_odBoxOk 3
      ⟨1157, 1189, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_151 :
    m9t03_01_odBoxOk 3
      ⟨1189, 1221, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_152 :
    m9t03_01_odBoxOk 3
      ⟨1221, 1253, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_153 :
    m9t03_01_odBoxOk 3
      ⟨1253, 1285, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_154 :
    m9t03_01_odBoxOk 3
      ⟨1285, 1317, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_155 :
    m9t03_01_odBoxOk 3
      ⟨1317, 1349, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_156 :
    m9t03_01_odBoxOk 3
      ⟨1349, 1381, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_157 :
    m9t03_01_odBoxOk 3
      ⟨1381, 1413, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_158 :
    m9t03_01_odBoxOk 3
      ⟨1413, 1445, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_159 :
    m9t03_01_odBoxOk 3
      ⟨1445, 1477, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_160 :
    m9t03_01_odBoxOk 3
      ⟨1477, 1509, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_161 :
    m9t03_01_odBoxOk 3
      ⟨1509, 1541, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_162 :
    m9t03_01_odBoxOk 3
      ⟨1541, 1573, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_163 :
    m9t03_01_odBoxOk 3
      ⟨1573, 1605, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_164 :
    m9t03_01_odBoxOk 3
      ⟨1605, 1637, 128, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_165 :
    m9t03_01_odBoxOk 3
      ⟨1637, 1669, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_166 :
    m9t03_01_odBoxOk 3
      ⟨1669, 1701, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_167 :
    m9t03_01_odBoxOk 3
      ⟨1701, 1733, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_168 :
    m9t03_01_odBoxOk 3
      ⟨1733, 1765, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_169 :
    m9t03_01_odBoxOk 3
      ⟨1765, 1829, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_170 :
    m9t03_01_odBoxOk 3
      ⟨1829, 1893, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_171 :
    m9t03_01_odBoxOk 3
      ⟨1893, 1957, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_172 :
    m9t03_01_odBoxOk 3
      ⟨1957, 2021, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_173 :
    m9t03_01_odBoxOk 3
      ⟨2021, 2085, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_174 :
    m9t03_01_odBoxOk 3
      ⟨2085, 2149, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_175 :
    m9t03_01_odBoxOk 3
      ⟨2149, 2213, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_176 :
    m9t03_01_odBoxOk 3
      ⟨2213, 2277, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_177 :
    m9t03_01_odBoxOk 3
      ⟨2277, 2341, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_178 :
    m9t03_01_odBoxOk 3
      ⟨2341, 2405, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_179 :
    m9t03_01_odBoxOk 3
      ⟨2405, 2469, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_180 :
    m9t03_01_odBoxOk 3
      ⟨2469, 2533, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_181 :
    m9t03_01_odBoxOk 3
      ⟨2533, 2597, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_182 :
    m9t03_01_odBoxOk 3
      ⟨2597, 2661, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_183 :
    m9t03_01_odBoxOk 3
      ⟨2661, 2789, 128, 28, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_184 :
    m9t03_01_odBoxOk 3
      ⟨2789, 2917, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_185 :
    m9t03_01_odBoxOk 3
      ⟨2917, 3045, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_186 :
    m9t03_01_odBoxOk 3
      ⟨3045, 3173, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_187 :
    m9t03_01_odBoxOk 3
      ⟨3173, 3301, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_188 :
    m9t03_01_odBoxOk 3
      ⟨3301, 3429, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_189 :
    m9t03_01_odBoxOk 3
      ⟨3429, 3557, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_190 :
    m9t03_01_odBoxOk 3
      ⟨3557, 3685, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_191 :
    m9t03_01_odBoxOk 3
      ⟨3685, 3813, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_192 :
    m9t03_01_odBoxOk 3
      ⟨3813, 3941, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_193 :
    m9t03_01_odBoxOk 3
      ⟨3941, 4069, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_194 :
    m9t03_01_odBoxOk 3
      ⟨4069, 4197, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_195 :
    m9t03_01_odBoxOk 3
      ⟨4197, 4453, 128, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_196 :
    m9t03_01_odBoxOk 3
      ⟨4453, 4709, 128, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_197 :
    m9t03_01_odBoxOk 3
      ⟨4709, 4965, 128, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_198 :
    m9t03_01_odBoxOk 3
      ⟨4965, 5221, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_199 :
    m9t03_01_odBoxOk 3
      ⟨5221, 5477, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_200 :
    m9t03_01_odBoxOk 3
      ⟨5477, 5733, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_201 :
    m9t03_01_odBoxOk 3
      ⟨11466, 11877, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_202 :
    m9t03_01_odBoxOk 3
      ⟨11877, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_01_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_01_pPos m9t03_01_pNeg m9t03_01_pPosCol m9t03_01_pNegCol
      1030 1032 2777 2778 2000 3
      48 1
      629 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_01_pPos m9t03_01_pNeg m9t03_01_pPosCol m9t03_01_pNegCol
      1030 1032 2777 2778 2000 3
      48 1
      4 1 (m9t03_01_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_59 <|
  hr
private theorem m9t03_01_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_01_pPos m9t03_01_pNeg m9t03_01_pPosCol m9t03_01_pNegCol
      1030 1032 2777 2778 2000 3
      48 1
      797 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_01_pPos m9t03_01_pNeg m9t03_01_pPosCol m9t03_01_pNegCol
      1030 1032 2777 2778 2000 3
      48 1
      629 128 (m9t03_01_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_119 <|
  hr
private theorem m9t03_01_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_01_pPos m9t03_01_pNeg m9t03_01_pPosCol m9t03_01_pNegCol
      1030 1032 2777 2778 2000 3
      48 1
      2469 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_01_pPos m9t03_01_pNeg m9t03_01_pPosCol m9t03_01_pNegCol
      1030 1032 2777 2778 2000 3
      48 1
      797 128 (m9t03_01_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_179 <|
  hr
private theorem m9t03_01_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_01_pPos m9t03_01_pNeg m9t03_01_pPosCol m9t03_01_pNegCol
      1030 1032 2777 2778 2000 3
      48 1
      2469 128 m9t03_01_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_01_od3_202 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t03_01_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_01_pPos m9t03_01_pNeg m9t03_01_pPosCol m9t03_01_pNegCol
      1030 1032 2777 2778 2000 3
      48 1
      4 1 m9t03_01_od3_boxes = true :=
  m9t03_01_od3_ok_s0 <|
  m9t03_01_od3_ok_s1 <|
  m9t03_01_od3_ok_s2 <|
  m9t03_01_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
