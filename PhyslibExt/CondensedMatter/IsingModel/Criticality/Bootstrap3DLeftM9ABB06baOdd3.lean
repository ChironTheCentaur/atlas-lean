/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB06baCore

/-!
# Mixed Odd Chunk 3 for `[0.5165,0.517]x[1.381875,1.382656]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9abb_06ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9abb_06ba_od3_0 :
    m9abb_06ba_odBoxOk 3
      ⟨256, 257, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_1 :
    m9abb_06ba_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_2 :
    m9abb_06ba_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_3 :
    m9abb_06ba_odBoxOk 3
      ⟨261, 263, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_4 :
    m9abb_06ba_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_5 :
    m9abb_06ba_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_6 :
    m9abb_06ba_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_7 :
    m9abb_06ba_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_8 :
    m9abb_06ba_odBoxOk 3
      ⟨271, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_9 :
    m9abb_06ba_odBoxOk 3
      ⟨273, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_10 :
    m9abb_06ba_odBoxOk 3
      ⟨275, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_11 :
    m9abb_06ba_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_12 :
    m9abb_06ba_odBoxOk 3
      ⟨279, 281, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_13 :
    m9abb_06ba_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_14 :
    m9abb_06ba_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_15 :
    m9abb_06ba_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_16 :
    m9abb_06ba_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_17 :
    m9abb_06ba_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_18 :
    m9abb_06ba_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_19 :
    m9abb_06ba_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_20 :
    m9abb_06ba_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_21 :
    m9abb_06ba_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_22 :
    m9abb_06ba_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_23 :
    m9abb_06ba_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_24 :
    m9abb_06ba_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_25 :
    m9abb_06ba_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_26 :
    m9abb_06ba_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_27 :
    m9abb_06ba_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_28 :
    m9abb_06ba_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_29 :
    m9abb_06ba_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_30 :
    m9abb_06ba_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_31 :
    m9abb_06ba_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_32 :
    m9abb_06ba_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_33 :
    m9abb_06ba_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_34 :
    m9abb_06ba_odBoxOk 3
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_35 :
    m9abb_06ba_odBoxOk 3
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_36 :
    m9abb_06ba_odBoxOk 3
      ⟨592, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_37 :
    m9abb_06ba_odBoxOk 3
      ⟨593, 594, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_38 :
    m9abb_06ba_odBoxOk 3
      ⟨594, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_39 :
    m9abb_06ba_odBoxOk 3
      ⟨595, 596, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_40 :
    m9abb_06ba_odBoxOk 3
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_41 :
    m9abb_06ba_odBoxOk 3
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_42 :
    m9abb_06ba_odBoxOk 3
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_43 :
    m9abb_06ba_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_44 :
    m9abb_06ba_odBoxOk 3
      ⟨600, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_45 :
    m9abb_06ba_odBoxOk 3
      ⟨601, 602, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_46 :
    m9abb_06ba_odBoxOk 3
      ⟨602, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_47 :
    m9abb_06ba_odBoxOk 3
      ⟨603, 604, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_48 :
    m9abb_06ba_odBoxOk 3
      ⟨604, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_49 :
    m9abb_06ba_odBoxOk 3
      ⟨605, 607, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_50 :
    m9abb_06ba_odBoxOk 3
      ⟨607, 609, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_51 :
    m9abb_06ba_odBoxOk 3
      ⟨609, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_52 :
    m9abb_06ba_odBoxOk 3
      ⟨611, 613, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_53 :
    m9abb_06ba_odBoxOk 3
      ⟨613, 615, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_54 :
    m9abb_06ba_odBoxOk 3
      ⟨615, 617, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_55 :
    m9abb_06ba_odBoxOk 3
      ⟨617, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_56 :
    m9abb_06ba_odBoxOk 3
      ⟨619, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_57 :
    m9abb_06ba_odBoxOk 3
      ⟨621, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_58 :
    m9abb_06ba_odBoxOk 3
      ⟨623, 625, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_59 :
    m9abb_06ba_odBoxOk 3
      ⟨625, 627, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_60 :
    m9abb_06ba_odBoxOk 3
      ⟨627, 629, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_61 :
    m9abb_06ba_odBoxOk 3
      ⟨629, 631, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_62 :
    m9abb_06ba_odBoxOk 3
      ⟨631, 633, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_63 :
    m9abb_06ba_odBoxOk 3
      ⟨633, 635, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_64 :
    m9abb_06ba_odBoxOk 3
      ⟨635, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_65 :
    m9abb_06ba_odBoxOk 3
      ⟨637, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_66 :
    m9abb_06ba_odBoxOk 3
      ⟨639, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_67 :
    m9abb_06ba_odBoxOk 3
      ⟨641, 643, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_68 :
    m9abb_06ba_odBoxOk 3
      ⟨643, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_69 :
    m9abb_06ba_odBoxOk 3
      ⟨645, 647, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_70 :
    m9abb_06ba_odBoxOk 3
      ⟨647, 649, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_71 :
    m9abb_06ba_odBoxOk 3
      ⟨649, 651, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_72 :
    m9abb_06ba_odBoxOk 3
      ⟨651, 653, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_73 :
    m9abb_06ba_odBoxOk 3
      ⟨653, 655, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_74 :
    m9abb_06ba_odBoxOk 3
      ⟨655, 657, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_75 :
    m9abb_06ba_odBoxOk 3
      ⟨657, 659, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_76 :
    m9abb_06ba_odBoxOk 3
      ⟨659, 661, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_77 :
    m9abb_06ba_odBoxOk 3
      ⟨661, 663, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_78 :
    m9abb_06ba_odBoxOk 3
      ⟨663, 665, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_79 :
    m9abb_06ba_odBoxOk 3
      ⟨665, 667, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_80 :
    m9abb_06ba_odBoxOk 3
      ⟨667, 669, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_81 :
    m9abb_06ba_odBoxOk 3
      ⟨669, 671, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_82 :
    m9abb_06ba_odBoxOk 3
      ⟨671, 673, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_83 :
    m9abb_06ba_odBoxOk 3
      ⟨673, 675, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_84 :
    m9abb_06ba_odBoxOk 3
      ⟨675, 677, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_85 :
    m9abb_06ba_odBoxOk 3
      ⟨677, 679, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_86 :
    m9abb_06ba_odBoxOk 3
      ⟨679, 681, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_87 :
    m9abb_06ba_odBoxOk 3
      ⟨681, 683, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_88 :
    m9abb_06ba_odBoxOk 3
      ⟨683, 685, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_89 :
    m9abb_06ba_odBoxOk 3
      ⟨685, 687, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_90 :
    m9abb_06ba_odBoxOk 3
      ⟨687, 689, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_91 :
    m9abb_06ba_odBoxOk 3
      ⟨689, 691, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_92 :
    m9abb_06ba_odBoxOk 3
      ⟨691, 693, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_93 :
    m9abb_06ba_odBoxOk 3
      ⟨693, 695, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_94 :
    m9abb_06ba_odBoxOk 3
      ⟨695, 697, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_95 :
    m9abb_06ba_odBoxOk 3
      ⟨697, 699, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_96 :
    m9abb_06ba_odBoxOk 3
      ⟨699, 701, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_97 :
    m9abb_06ba_odBoxOk 3
      ⟨701, 703, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_98 :
    m9abb_06ba_odBoxOk 3
      ⟨703, 705, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_99 :
    m9abb_06ba_odBoxOk 3
      ⟨705, 707, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_100 :
    m9abb_06ba_odBoxOk 3
      ⟨707, 709, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_101 :
    m9abb_06ba_odBoxOk 3
      ⟨709, 711, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_102 :
    m9abb_06ba_odBoxOk 3
      ⟨711, 713, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_103 :
    m9abb_06ba_odBoxOk 3
      ⟨713, 717, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_104 :
    m9abb_06ba_odBoxOk 3
      ⟨717, 721, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_105 :
    m9abb_06ba_odBoxOk 3
      ⟨721, 725, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_106 :
    m9abb_06ba_odBoxOk 3
      ⟨725, 729, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_107 :
    m9abb_06ba_odBoxOk 3
      ⟨729, 733, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_108 :
    m9abb_06ba_odBoxOk 3
      ⟨733, 737, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_109 :
    m9abb_06ba_odBoxOk 3
      ⟨737, 741, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_110 :
    m9abb_06ba_odBoxOk 3
      ⟨741, 745, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_111 :
    m9abb_06ba_odBoxOk 3
      ⟨745, 749, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_112 :
    m9abb_06ba_odBoxOk 3
      ⟨749, 753, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_113 :
    m9abb_06ba_odBoxOk 3
      ⟨753, 757, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_114 :
    m9abb_06ba_odBoxOk 3
      ⟨757, 761, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_115 :
    m9abb_06ba_odBoxOk 3
      ⟨761, 765, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_116 :
    m9abb_06ba_odBoxOk 3
      ⟨765, 773, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_117 :
    m9abb_06ba_odBoxOk 3
      ⟨773, 781, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_118 :
    m9abb_06ba_odBoxOk 3
      ⟨781, 789, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_119 :
    m9abb_06ba_odBoxOk 3
      ⟨789, 797, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_120 :
    m9abb_06ba_odBoxOk 3
      ⟨797, 805, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_121 :
    m9abb_06ba_odBoxOk 3
      ⟨805, 813, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_122 :
    m9abb_06ba_odBoxOk 3
      ⟨813, 821, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_123 :
    m9abb_06ba_odBoxOk 3
      ⟨821, 829, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_124 :
    m9abb_06ba_odBoxOk 3
      ⟨829, 837, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_125 :
    m9abb_06ba_odBoxOk 3
      ⟨837, 845, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_126 :
    m9abb_06ba_odBoxOk 3
      ⟨845, 853, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_127 :
    m9abb_06ba_odBoxOk 3
      ⟨853, 861, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_128 :
    m9abb_06ba_odBoxOk 3
      ⟨861, 869, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_129 :
    m9abb_06ba_odBoxOk 3
      ⟨869, 885, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_130 :
    m9abb_06ba_odBoxOk 3
      ⟨885, 901, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_131 :
    m9abb_06ba_odBoxOk 3
      ⟨901, 917, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_132 :
    m9abb_06ba_odBoxOk 3
      ⟨917, 933, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_133 :
    m9abb_06ba_odBoxOk 3
      ⟨933, 949, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_134 :
    m9abb_06ba_odBoxOk 3
      ⟨949, 965, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_135 :
    m9abb_06ba_odBoxOk 3
      ⟨965, 981, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_136 :
    m9abb_06ba_odBoxOk 3
      ⟨981, 997, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_137 :
    m9abb_06ba_odBoxOk 3
      ⟨997, 1013, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_138 :
    m9abb_06ba_odBoxOk 3
      ⟨1013, 1029, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_139 :
    m9abb_06ba_odBoxOk 3
      ⟨1029, 1045, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_140 :
    m9abb_06ba_odBoxOk 3
      ⟨1045, 1061, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_141 :
    m9abb_06ba_odBoxOk 3
      ⟨1061, 1077, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_142 :
    m9abb_06ba_odBoxOk 3
      ⟨1077, 1093, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_143 :
    m9abb_06ba_odBoxOk 3
      ⟨1093, 1109, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_144 :
    m9abb_06ba_odBoxOk 3
      ⟨1109, 1125, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_145 :
    m9abb_06ba_odBoxOk 3
      ⟨1125, 1141, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_146 :
    m9abb_06ba_odBoxOk 3
      ⟨1141, 1157, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_147 :
    m9abb_06ba_odBoxOk 3
      ⟨1157, 1173, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_148 :
    m9abb_06ba_odBoxOk 3
      ⟨1173, 1205, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_149 :
    m9abb_06ba_odBoxOk 3
      ⟨1205, 1237, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_150 :
    m9abb_06ba_odBoxOk 3
      ⟨1237, 1269, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_151 :
    m9abb_06ba_odBoxOk 3
      ⟨1269, 1301, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_152 :
    m9abb_06ba_odBoxOk 3
      ⟨1301, 1333, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_153 :
    m9abb_06ba_odBoxOk 3
      ⟨1333, 1365, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_154 :
    m9abb_06ba_odBoxOk 3
      ⟨1365, 1397, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_155 :
    m9abb_06ba_odBoxOk 3
      ⟨1397, 1429, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_156 :
    m9abb_06ba_odBoxOk 3
      ⟨1429, 1461, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_157 :
    m9abb_06ba_odBoxOk 3
      ⟨1461, 1493, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_158 :
    m9abb_06ba_odBoxOk 3
      ⟨1493, 1525, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_159 :
    m9abb_06ba_odBoxOk 3
      ⟨1525, 1557, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_160 :
    m9abb_06ba_odBoxOk 3
      ⟨1557, 1589, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_161 :
    m9abb_06ba_odBoxOk 3
      ⟨1589, 1621, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_162 :
    m9abb_06ba_odBoxOk 3
      ⟨1621, 1653, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_163 :
    m9abb_06ba_odBoxOk 3
      ⟨1653, 1685, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_164 :
    m9abb_06ba_odBoxOk 3
      ⟨1685, 1717, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_165 :
    m9abb_06ba_odBoxOk 3
      ⟨1717, 1749, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_166 :
    m9abb_06ba_odBoxOk 3
      ⟨1749, 1781, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_167 :
    m9abb_06ba_odBoxOk 3
      ⟨1781, 1813, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_168 :
    m9abb_06ba_odBoxOk 3
      ⟨1813, 1845, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_169 :
    m9abb_06ba_odBoxOk 3
      ⟨1845, 1877, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_170 :
    m9abb_06ba_odBoxOk 3
      ⟨1877, 1909, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_171 :
    m9abb_06ba_odBoxOk 3
      ⟨1909, 1941, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_172 :
    m9abb_06ba_odBoxOk 3
      ⟨1941, 1973, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_173 :
    m9abb_06ba_odBoxOk 3
      ⟨1973, 2005, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_174 :
    m9abb_06ba_odBoxOk 3
      ⟨2005, 2069, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_175 :
    m9abb_06ba_odBoxOk 3
      ⟨2069, 2133, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_176 :
    m9abb_06ba_odBoxOk 3
      ⟨2133, 2197, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_177 :
    m9abb_06ba_odBoxOk 3
      ⟨2197, 2261, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_178 :
    m9abb_06ba_odBoxOk 3
      ⟨2261, 2325, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_179 :
    m9abb_06ba_odBoxOk 3
      ⟨2325, 2389, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_180 :
    m9abb_06ba_odBoxOk 3
      ⟨2389, 2453, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_181 :
    m9abb_06ba_odBoxOk 3
      ⟨2453, 2517, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_182 :
    m9abb_06ba_odBoxOk 3
      ⟨2517, 2581, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_183 :
    m9abb_06ba_odBoxOk 3
      ⟨2581, 2645, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_184 :
    m9abb_06ba_odBoxOk 3
      ⟨2645, 2709, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_185 :
    m9abb_06ba_odBoxOk 3
      ⟨2709, 2773, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_186 :
    m9abb_06ba_odBoxOk 3
      ⟨2773, 2837, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_187 :
    m9abb_06ba_odBoxOk 3
      ⟨2837, 2901, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_188 :
    m9abb_06ba_odBoxOk 3
      ⟨2901, 3029, 128, 26, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_189 :
    m9abb_06ba_odBoxOk 3
      ⟨3029, 3157, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_190 :
    m9abb_06ba_odBoxOk 3
      ⟨3157, 3285, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_191 :
    m9abb_06ba_odBoxOk 3
      ⟨3285, 3413, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_192 :
    m9abb_06ba_odBoxOk 3
      ⟨3413, 3541, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_193 :
    m9abb_06ba_odBoxOk 3
      ⟨3541, 3669, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_194 :
    m9abb_06ba_odBoxOk 3
      ⟨3669, 3797, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_195 :
    m9abb_06ba_odBoxOk 3
      ⟨3797, 3925, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_196 :
    m9abb_06ba_odBoxOk 3
      ⟨3925, 4053, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_197 :
    m9abb_06ba_odBoxOk 3
      ⟨4053, 4181, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_198 :
    m9abb_06ba_odBoxOk 3
      ⟨4181, 4309, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_199 :
    m9abb_06ba_odBoxOk 3
      ⟨4309, 4437, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_200 :
    m9abb_06ba_odBoxOk 3
      ⟨4437, 4565, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_201 :
    m9abb_06ba_odBoxOk 3
      ⟨4565, 4821, 128, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_202 :
    m9abb_06ba_odBoxOk 3
      ⟨4821, 5077, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_203 :
    m9abb_06ba_odBoxOk 3
      ⟨5077, 5333, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_204 :
    m9abb_06ba_odBoxOk 3
      ⟨5333, 5589, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_205 :
    m9abb_06ba_odBoxOk 3
      ⟨5589, 5845, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_206 :
    m9abb_06ba_odBoxOk 3
      ⟨5845, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06ba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06ba_pPos m9abb_06ba_pNeg m9abb_06ba_pPosCol m9abb_06ba_pNegCol
      16528 16544 44220 44245 32000 3
      48 1
      627 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06ba_pPos m9abb_06ba_pNeg m9abb_06ba_pPosCol m9abb_06ba_pNegCol
      16528 16544 44220 44245 32000 3
      48 1
      4 1 (m9abb_06ba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_59 <|
  hr
private theorem m9abb_06ba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06ba_pPos m9abb_06ba_pNeg m9abb_06ba_pPosCol m9abb_06ba_pNegCol
      16528 16544 44220 44245 32000 3
      48 1
      797 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06ba_pPos m9abb_06ba_pNeg m9abb_06ba_pPosCol m9abb_06ba_pNegCol
      16528 16544 44220 44245 32000 3
      48 1
      627 128 (m9abb_06ba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_119 <|
  hr
private theorem m9abb_06ba_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06ba_pPos m9abb_06ba_pNeg m9abb_06ba_pPosCol m9abb_06ba_pNegCol
      16528 16544 44220 44245 32000 3
      48 1
      2389 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06ba_pPos m9abb_06ba_pNeg m9abb_06ba_pPosCol m9abb_06ba_pNegCol
      16528 16544 44220 44245 32000 3
      48 1
      797 128 (m9abb_06ba_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_179 <|
  hr
private theorem m9abb_06ba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06ba_pPos m9abb_06ba_pNeg m9abb_06ba_pPosCol m9abb_06ba_pNegCol
      16528 16544 44220 44245 32000 3
      48 1
      2389 128 m9abb_06ba_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06ba_od3_206 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9abb_06ba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06ba_pPos m9abb_06ba_pNeg m9abb_06ba_pPosCol m9abb_06ba_pNegCol
      16528 16544 44220 44245 32000 3
      48 1
      4 1 m9abb_06ba_od3_boxes = true :=
  m9abb_06ba_od3_ok_s0 <|
  m9abb_06ba_od3_ok_s1 <|
  m9abb_06ba_od3_ok_s2 <|
  m9abb_06ba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
