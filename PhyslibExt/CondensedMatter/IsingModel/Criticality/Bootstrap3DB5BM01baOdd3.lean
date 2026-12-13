/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BM01baCore

/-!
# Mixed Odd Chunk 3 for `[0.51805,0.5184]x[1.38725,1.38775]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b5bm_01ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bm_01ba_od3_0 :
    b5bm_01ba_odBoxOk 3
      ⟨256, 257, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_1 :
    b5bm_01ba_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_2 :
    b5bm_01ba_odBoxOk 3
      ⟨259, 261, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_3 :
    b5bm_01ba_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_4 :
    b5bm_01ba_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_5 :
    b5bm_01ba_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_6 :
    b5bm_01ba_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_7 :
    b5bm_01ba_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_8 :
    b5bm_01ba_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_9 :
    b5bm_01ba_odBoxOk 3
      ⟨273, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_10 :
    b5bm_01ba_odBoxOk 3
      ⟨275, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_11 :
    b5bm_01ba_odBoxOk 3
      ⟨277, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_12 :
    b5bm_01ba_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_13 :
    b5bm_01ba_odBoxOk 3
      ⟨281, 282, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_14 :
    b5bm_01ba_odBoxOk 3
      ⟨282, 283, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_15 :
    b5bm_01ba_odBoxOk 3
      ⟨283, 284, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_16 :
    b5bm_01ba_odBoxOk 3
      ⟨284, 285, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_17 :
    b5bm_01ba_odBoxOk 3
      ⟨285, 286, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_18 :
    b5bm_01ba_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_19 :
    b5bm_01ba_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_20 :
    b5bm_01ba_odBoxOk 3
      ⟨576, 577, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_21 :
    b5bm_01ba_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_22 :
    b5bm_01ba_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_23 :
    b5bm_01ba_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_24 :
    b5bm_01ba_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_25 :
    b5bm_01ba_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_26 :
    b5bm_01ba_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_27 :
    b5bm_01ba_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_28 :
    b5bm_01ba_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_29 :
    b5bm_01ba_odBoxOk 3
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_30 :
    b5bm_01ba_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_31 :
    b5bm_01ba_odBoxOk 3
      ⟨587, 588, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_32 :
    b5bm_01ba_odBoxOk 3
      ⟨588, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_33 :
    b5bm_01ba_odBoxOk 3
      ⟨589, 590, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_34 :
    b5bm_01ba_odBoxOk 3
      ⟨590, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_35 :
    b5bm_01ba_odBoxOk 3
      ⟨591, 592, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_36 :
    b5bm_01ba_odBoxOk 3
      ⟨592, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_37 :
    b5bm_01ba_odBoxOk 3
      ⟨593, 594, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_38 :
    b5bm_01ba_odBoxOk 3
      ⟨594, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_39 :
    b5bm_01ba_odBoxOk 3
      ⟨595, 597, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_40 :
    b5bm_01ba_odBoxOk 3
      ⟨597, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_41 :
    b5bm_01ba_odBoxOk 3
      ⟨599, 601, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_42 :
    b5bm_01ba_odBoxOk 3
      ⟨601, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_43 :
    b5bm_01ba_odBoxOk 3
      ⟨603, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_44 :
    b5bm_01ba_odBoxOk 3
      ⟨605, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_45 :
    b5bm_01ba_odBoxOk 3
      ⟨607, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_46 :
    b5bm_01ba_odBoxOk 3
      ⟨609, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_47 :
    b5bm_01ba_odBoxOk 3
      ⟨611, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_48 :
    b5bm_01ba_odBoxOk 3
      ⟨613, 615, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_49 :
    b5bm_01ba_odBoxOk 3
      ⟨615, 617, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_50 :
    b5bm_01ba_odBoxOk 3
      ⟨617, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_51 :
    b5bm_01ba_odBoxOk 3
      ⟨619, 621, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_52 :
    b5bm_01ba_odBoxOk 3
      ⟨621, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_53 :
    b5bm_01ba_odBoxOk 3
      ⟨623, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_54 :
    b5bm_01ba_odBoxOk 3
      ⟨625, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_55 :
    b5bm_01ba_odBoxOk 3
      ⟨627, 629, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_56 :
    b5bm_01ba_odBoxOk 3
      ⟨629, 631, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_57 :
    b5bm_01ba_odBoxOk 3
      ⟨631, 633, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_58 :
    b5bm_01ba_odBoxOk 3
      ⟨633, 635, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_59 :
    b5bm_01ba_odBoxOk 3
      ⟨635, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_60 :
    b5bm_01ba_odBoxOk 3
      ⟨637, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_61 :
    b5bm_01ba_odBoxOk 3
      ⟨639, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_62 :
    b5bm_01ba_odBoxOk 3
      ⟨641, 643, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_63 :
    b5bm_01ba_odBoxOk 3
      ⟨643, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_64 :
    b5bm_01ba_odBoxOk 3
      ⟨645, 647, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_65 :
    b5bm_01ba_odBoxOk 3
      ⟨647, 649, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_66 :
    b5bm_01ba_odBoxOk 3
      ⟨649, 651, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_67 :
    b5bm_01ba_odBoxOk 3
      ⟨651, 653, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_68 :
    b5bm_01ba_odBoxOk 3
      ⟨653, 655, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_69 :
    b5bm_01ba_odBoxOk 3
      ⟨655, 657, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_70 :
    b5bm_01ba_odBoxOk 3
      ⟨657, 659, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_71 :
    b5bm_01ba_odBoxOk 3
      ⟨659, 661, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_72 :
    b5bm_01ba_odBoxOk 3
      ⟨661, 663, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_73 :
    b5bm_01ba_odBoxOk 3
      ⟨663, 665, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_74 :
    b5bm_01ba_odBoxOk 3
      ⟨665, 667, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_75 :
    b5bm_01ba_odBoxOk 3
      ⟨667, 669, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_76 :
    b5bm_01ba_odBoxOk 3
      ⟨669, 671, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_77 :
    b5bm_01ba_odBoxOk 3
      ⟨671, 673, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_78 :
    b5bm_01ba_odBoxOk 3
      ⟨673, 675, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_79 :
    b5bm_01ba_odBoxOk 3
      ⟨675, 677, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_80 :
    b5bm_01ba_odBoxOk 3
      ⟨677, 679, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_81 :
    b5bm_01ba_odBoxOk 3
      ⟨679, 681, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_82 :
    b5bm_01ba_odBoxOk 3
      ⟨681, 683, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_83 :
    b5bm_01ba_odBoxOk 3
      ⟨683, 685, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_84 :
    b5bm_01ba_odBoxOk 3
      ⟨685, 687, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_85 :
    b5bm_01ba_odBoxOk 3
      ⟨687, 689, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_86 :
    b5bm_01ba_odBoxOk 3
      ⟨689, 691, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_87 :
    b5bm_01ba_odBoxOk 3
      ⟨691, 693, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_88 :
    b5bm_01ba_odBoxOk 3
      ⟨693, 695, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_89 :
    b5bm_01ba_odBoxOk 3
      ⟨695, 697, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_90 :
    b5bm_01ba_odBoxOk 3
      ⟨697, 699, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_91 :
    b5bm_01ba_odBoxOk 3
      ⟨699, 701, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_92 :
    b5bm_01ba_odBoxOk 3
      ⟨701, 703, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_93 :
    b5bm_01ba_odBoxOk 3
      ⟨703, 705, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_94 :
    b5bm_01ba_odBoxOk 3
      ⟨705, 707, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_95 :
    b5bm_01ba_odBoxOk 3
      ⟨707, 709, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_96 :
    b5bm_01ba_odBoxOk 3
      ⟨709, 711, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_97 :
    b5bm_01ba_odBoxOk 3
      ⟨711, 713, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_98 :
    b5bm_01ba_odBoxOk 3
      ⟨713, 715, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_99 :
    b5bm_01ba_odBoxOk 3
      ⟨715, 719, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_100 :
    b5bm_01ba_odBoxOk 3
      ⟨719, 723, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_101 :
    b5bm_01ba_odBoxOk 3
      ⟨723, 727, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_102 :
    b5bm_01ba_odBoxOk 3
      ⟨727, 731, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_103 :
    b5bm_01ba_odBoxOk 3
      ⟨731, 735, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_104 :
    b5bm_01ba_odBoxOk 3
      ⟨735, 739, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_105 :
    b5bm_01ba_odBoxOk 3
      ⟨739, 743, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_106 :
    b5bm_01ba_odBoxOk 3
      ⟨743, 747, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_107 :
    b5bm_01ba_odBoxOk 3
      ⟨747, 751, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_108 :
    b5bm_01ba_odBoxOk 3
      ⟨751, 755, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_109 :
    b5bm_01ba_odBoxOk 3
      ⟨755, 759, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_110 :
    b5bm_01ba_odBoxOk 3
      ⟨759, 763, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_111 :
    b5bm_01ba_odBoxOk 3
      ⟨763, 767, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_112 :
    b5bm_01ba_odBoxOk 3
      ⟨767, 771, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_113 :
    b5bm_01ba_odBoxOk 3
      ⟨771, 779, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_114 :
    b5bm_01ba_odBoxOk 3
      ⟨779, 787, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_115 :
    b5bm_01ba_odBoxOk 3
      ⟨787, 795, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_116 :
    b5bm_01ba_odBoxOk 3
      ⟨795, 803, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_117 :
    b5bm_01ba_odBoxOk 3
      ⟨803, 811, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_118 :
    b5bm_01ba_odBoxOk 3
      ⟨811, 819, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_119 :
    b5bm_01ba_odBoxOk 3
      ⟨819, 827, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_120 :
    b5bm_01ba_odBoxOk 3
      ⟨827, 835, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_121 :
    b5bm_01ba_odBoxOk 3
      ⟨835, 843, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_122 :
    b5bm_01ba_odBoxOk 3
      ⟨843, 851, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_123 :
    b5bm_01ba_odBoxOk 3
      ⟨851, 859, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_124 :
    b5bm_01ba_odBoxOk 3
      ⟨859, 867, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_125 :
    b5bm_01ba_odBoxOk 3
      ⟨867, 875, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_126 :
    b5bm_01ba_odBoxOk 3
      ⟨875, 891, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_127 :
    b5bm_01ba_odBoxOk 3
      ⟨891, 907, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_128 :
    b5bm_01ba_odBoxOk 3
      ⟨907, 923, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_129 :
    b5bm_01ba_odBoxOk 3
      ⟨923, 939, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_130 :
    b5bm_01ba_odBoxOk 3
      ⟨939, 955, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_131 :
    b5bm_01ba_odBoxOk 3
      ⟨955, 971, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_132 :
    b5bm_01ba_odBoxOk 3
      ⟨971, 987, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_133 :
    b5bm_01ba_odBoxOk 3
      ⟨987, 1003, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_134 :
    b5bm_01ba_odBoxOk 3
      ⟨1003, 1019, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_135 :
    b5bm_01ba_odBoxOk 3
      ⟨1019, 1035, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_136 :
    b5bm_01ba_odBoxOk 3
      ⟨1035, 1051, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_137 :
    b5bm_01ba_odBoxOk 3
      ⟨1051, 1067, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_138 :
    b5bm_01ba_odBoxOk 3
      ⟨1067, 1083, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_139 :
    b5bm_01ba_odBoxOk 3
      ⟨1083, 1099, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_140 :
    b5bm_01ba_odBoxOk 3
      ⟨1099, 1115, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_141 :
    b5bm_01ba_odBoxOk 3
      ⟨1115, 1131, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_142 :
    b5bm_01ba_odBoxOk 3
      ⟨1131, 1147, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_143 :
    b5bm_01ba_odBoxOk 3
      ⟨1147, 1163, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_144 :
    b5bm_01ba_odBoxOk 3
      ⟨1163, 1195, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_145 :
    b5bm_01ba_odBoxOk 3
      ⟨1195, 1227, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_146 :
    b5bm_01ba_odBoxOk 3
      ⟨1227, 1259, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_147 :
    b5bm_01ba_odBoxOk 3
      ⟨1259, 1291, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_148 :
    b5bm_01ba_odBoxOk 3
      ⟨1291, 1323, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_149 :
    b5bm_01ba_odBoxOk 3
      ⟨1323, 1355, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_150 :
    b5bm_01ba_odBoxOk 3
      ⟨1355, 1387, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_151 :
    b5bm_01ba_odBoxOk 3
      ⟨1387, 1419, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_152 :
    b5bm_01ba_odBoxOk 3
      ⟨1419, 1451, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_153 :
    b5bm_01ba_odBoxOk 3
      ⟨1451, 1483, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_154 :
    b5bm_01ba_odBoxOk 3
      ⟨1483, 1515, 128, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_155 :
    b5bm_01ba_odBoxOk 3
      ⟨1515, 1547, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_156 :
    b5bm_01ba_odBoxOk 3
      ⟨1547, 1579, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_157 :
    b5bm_01ba_odBoxOk 3
      ⟨1579, 1611, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_158 :
    b5bm_01ba_odBoxOk 3
      ⟨1611, 1643, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_159 :
    b5bm_01ba_odBoxOk 3
      ⟨1643, 1675, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_160 :
    b5bm_01ba_odBoxOk 3
      ⟨1675, 1707, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_161 :
    b5bm_01ba_odBoxOk 3
      ⟨1707, 1739, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_162 :
    b5bm_01ba_odBoxOk 3
      ⟨1739, 1771, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_163 :
    b5bm_01ba_odBoxOk 3
      ⟨1771, 1803, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_164 :
    b5bm_01ba_odBoxOk 3
      ⟨1803, 1867, 128, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_165 :
    b5bm_01ba_odBoxOk 3
      ⟨1867, 1931, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_166 :
    b5bm_01ba_odBoxOk 3
      ⟨1931, 1995, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_167 :
    b5bm_01ba_odBoxOk 3
      ⟨1995, 2059, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_168 :
    b5bm_01ba_odBoxOk 3
      ⟨2059, 2123, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_169 :
    b5bm_01ba_odBoxOk 3
      ⟨2123, 2187, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_170 :
    b5bm_01ba_odBoxOk 3
      ⟨2187, 2251, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_171 :
    b5bm_01ba_odBoxOk 3
      ⟨2251, 2315, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_172 :
    b5bm_01ba_odBoxOk 3
      ⟨2315, 2379, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_173 :
    b5bm_01ba_odBoxOk 3
      ⟨2379, 2443, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_174 :
    b5bm_01ba_odBoxOk 3
      ⟨2443, 2507, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_175 :
    b5bm_01ba_odBoxOk 3
      ⟨2507, 2571, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_176 :
    b5bm_01ba_odBoxOk 3
      ⟨2571, 2699, 128, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_177 :
    b5bm_01ba_odBoxOk 3
      ⟨2699, 2827, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_178 :
    b5bm_01ba_odBoxOk 3
      ⟨2827, 2955, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_179 :
    b5bm_01ba_odBoxOk 3
      ⟨2955, 3083, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_180 :
    b5bm_01ba_odBoxOk 3
      ⟨3083, 3211, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_181 :
    b5bm_01ba_odBoxOk 3
      ⟨3211, 3339, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_182 :
    b5bm_01ba_odBoxOk 3
      ⟨3339, 3467, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_183 :
    b5bm_01ba_odBoxOk 3
      ⟨3467, 3595, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_184 :
    b5bm_01ba_odBoxOk 3
      ⟨3595, 3723, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_185 :
    b5bm_01ba_odBoxOk 3
      ⟨3723, 3851, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_186 :
    b5bm_01ba_odBoxOk 3
      ⟨3851, 4107, 128, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_187 :
    b5bm_01ba_odBoxOk 3
      ⟨4107, 4363, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_188 :
    b5bm_01ba_odBoxOk 3
      ⟨4363, 4619, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_189 :
    b5bm_01ba_odBoxOk 3
      ⟨4619, 4875, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_190 :
    b5bm_01ba_odBoxOk 3
      ⟨4875, 5131, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_191 :
    b5bm_01ba_odBoxOk 3
      ⟨5131, 5387, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_192 :
    b5bm_01ba_odBoxOk 3
      ⟨5387, 5643, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_193 :
    b5bm_01ba_odBoxOk 3
      ⟨11286, 11787, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_194 :
    b5bm_01ba_odBoxOk 3
      ⟨11787, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01ba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01ba_pPos b5bm_01ba_pNeg b5bm_01ba_pPosCol b5bm_01ba_pNegCol
      10361 10368 27745 27755 20000 3
      48 1
      637 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01ba_pPos b5bm_01ba_pNeg b5bm_01ba_pPosCol b5bm_01ba_pNegCol
      10361 10368 27745 27755 20000 3
      48 1
      4 1 (b5bm_01ba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_59 <|
  hr
private theorem b5bm_01ba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01ba_pPos b5bm_01ba_pNeg b5bm_01ba_pPosCol b5bm_01ba_pNegCol
      10361 10368 27745 27755 20000 3
      48 1
      827 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01ba_pPos b5bm_01ba_pNeg b5bm_01ba_pPosCol b5bm_01ba_pNegCol
      10361 10368 27745 27755 20000 3
      48 1
      637 128 (b5bm_01ba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_119 <|
  hr
private theorem b5bm_01ba_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01ba_pPos b5bm_01ba_pNeg b5bm_01ba_pPosCol b5bm_01ba_pNegCol
      10361 10368 27745 27755 20000 3
      48 1
      3083 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01ba_pPos b5bm_01ba_pNeg b5bm_01ba_pPosCol b5bm_01ba_pNegCol
      10361 10368 27745 27755 20000 3
      48 1
      827 128 (b5bm_01ba_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_179 <|
  hr
private theorem b5bm_01ba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01ba_pPos b5bm_01ba_pNeg b5bm_01ba_pPosCol b5bm_01ba_pNegCol
      10361 10368 27745 27755 20000 3
      48 1
      3083 128 b5bm_01ba_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01ba_od3_194 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bm_01ba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01ba_pPos b5bm_01ba_pNeg b5bm_01ba_pPosCol b5bm_01ba_pNegCol
      10361 10368 27745 27755 20000 3
      48 1
      4 1 b5bm_01ba_od3_boxes = true :=
  b5bm_01ba_od3_ok_s0 <|
  b5bm_01ba_od3_ok_s1 <|
  b5bm_01ba_od3_ok_s2 <|
  b5bm_01ba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
