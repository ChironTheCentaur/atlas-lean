/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiB00aCore

/-!
# Mixed Even Chunk 4 for `[0.512,0.5135]x[1.36875,1.370625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `m7bbhb_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhb_00a_ev8_0 :
    m7bbhb_00a_evBoxOk 8 ⟨576, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_1 :
    m7bbhb_00a_evBoxOk 8 ⟨577, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_2 :
    m7bbhb_00a_evBoxOk 8 ⟨579, 581, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_3 :
    m7bbhb_00a_evBoxOk 8 ⟨581, 583, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_4 :
    m7bbhb_00a_evBoxOk 8 ⟨583, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_5 :
    m7bbhb_00a_evBoxOk 8 ⟨585, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_6 :
    m7bbhb_00a_evBoxOk 8 ⟨587, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_7 :
    m7bbhb_00a_evBoxOk 8 ⟨589, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_8 :
    m7bbhb_00a_evBoxOk 8 ⟨591, 593, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_9 :
    m7bbhb_00a_evBoxOk 8 ⟨593, 595, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_10 :
    m7bbhb_00a_evBoxOk 8 ⟨595, 597, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_11 :
    m7bbhb_00a_evBoxOk 8 ⟨597, 599, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_12 :
    m7bbhb_00a_evBoxOk 8 ⟨599, 600, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_13 :
    m7bbhb_00a_evBoxOk 8 ⟨600, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_14 :
    m7bbhb_00a_evBoxOk 8 ⟨601, 602, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_15 :
    m7bbhb_00a_evBoxOk 8 ⟨602, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_16 :
    m7bbhb_00a_evBoxOk 8 ⟨603, 604, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_17 :
    m7bbhb_00a_evBoxOk 8 ⟨604, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_18 :
    m7bbhb_00a_evBoxOk 8 ⟨605, 607, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_19 :
    m7bbhb_00a_evBoxOk 8 ⟨607, 609, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_20 :
    m7bbhb_00a_evBoxOk 8 ⟨609, 611, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_21 :
    m7bbhb_00a_evBoxOk 8 ⟨611, 613, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_22 :
    m7bbhb_00a_evBoxOk 8 ⟨613, 615, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_23 :
    m7bbhb_00a_evBoxOk 8 ⟨615, 617, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_24 :
    m7bbhb_00a_evBoxOk 8 ⟨617, 619, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_25 :
    m7bbhb_00a_evBoxOk 8 ⟨619, 621, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_26 :
    m7bbhb_00a_evBoxOk 8 ⟨621, 623, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_27 :
    m7bbhb_00a_evBoxOk 8 ⟨623, 625, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_28 :
    m7bbhb_00a_evBoxOk 8 ⟨625, 627, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_29 :
    m7bbhb_00a_evBoxOk 8 ⟨627, 629, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_30 :
    m7bbhb_00a_evBoxOk 8 ⟨629, 631, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_31 :
    m7bbhb_00a_evBoxOk 8 ⟨631, 633, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_32 :
    m7bbhb_00a_evBoxOk 8 ⟨633, 635, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_33 :
    m7bbhb_00a_evBoxOk 8 ⟨635, 637, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_34 :
    m7bbhb_00a_evBoxOk 8 ⟨637, 639, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_35 :
    m7bbhb_00a_evBoxOk 8 ⟨639, 641, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_36 :
    m7bbhb_00a_evBoxOk 8 ⟨641, 643, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_37 :
    m7bbhb_00a_evBoxOk 8 ⟨643, 645, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_38 :
    m7bbhb_00a_evBoxOk 8 ⟨645, 647, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_39 :
    m7bbhb_00a_evBoxOk 8 ⟨647, 649, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_40 :
    m7bbhb_00a_evBoxOk 8 ⟨649, 651, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_41 :
    m7bbhb_00a_evBoxOk 8 ⟨651, 653, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_42 :
    m7bbhb_00a_evBoxOk 8 ⟨653, 655, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_43 :
    m7bbhb_00a_evBoxOk 8 ⟨655, 657, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_44 :
    m7bbhb_00a_evBoxOk 8 ⟨657, 659, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_45 :
    m7bbhb_00a_evBoxOk 8 ⟨659, 661, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_46 :
    m7bbhb_00a_evBoxOk 8 ⟨661, 663, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_47 :
    m7bbhb_00a_evBoxOk 8 ⟨663, 665, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_48 :
    m7bbhb_00a_evBoxOk 8 ⟨665, 667, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_49 :
    m7bbhb_00a_evBoxOk 8 ⟨667, 669, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_50 :
    m7bbhb_00a_evBoxOk 8 ⟨669, 671, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_51 :
    m7bbhb_00a_evBoxOk 8 ⟨671, 673, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_52 :
    m7bbhb_00a_evBoxOk 8 ⟨673, 675, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_53 :
    m7bbhb_00a_evBoxOk 8 ⟨675, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_54 :
    m7bbhb_00a_evBoxOk 8 ⟨677, 679, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_55 :
    m7bbhb_00a_evBoxOk 8 ⟨679, 681, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_56 :
    m7bbhb_00a_evBoxOk 8 ⟨681, 683, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_57 :
    m7bbhb_00a_evBoxOk 8 ⟨683, 685, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_58 :
    m7bbhb_00a_evBoxOk 8 ⟨685, 687, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_59 :
    m7bbhb_00a_evBoxOk 8 ⟨687, 689, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_60 :
    m7bbhb_00a_evBoxOk 8 ⟨689, 691, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_61 :
    m7bbhb_00a_evBoxOk 8 ⟨691, 693, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_62 :
    m7bbhb_00a_evBoxOk 8 ⟨693, 695, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_63 :
    m7bbhb_00a_evBoxOk 8 ⟨695, 697, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_64 :
    m7bbhb_00a_evBoxOk 8 ⟨697, 699, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_65 :
    m7bbhb_00a_evBoxOk 8 ⟨699, 701, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_66 :
    m7bbhb_00a_evBoxOk 8 ⟨701, 703, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_67 :
    m7bbhb_00a_evBoxOk 8 ⟨703, 705, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_68 :
    m7bbhb_00a_evBoxOk 8 ⟨705, 709, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_69 :
    m7bbhb_00a_evBoxOk 8 ⟨709, 713, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_70 :
    m7bbhb_00a_evBoxOk 8 ⟨713, 717, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_71 :
    m7bbhb_00a_evBoxOk 8 ⟨717, 721, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_72 :
    m7bbhb_00a_evBoxOk 8 ⟨721, 725, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_73 :
    m7bbhb_00a_evBoxOk 8 ⟨725, 729, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_74 :
    m7bbhb_00a_evBoxOk 8 ⟨729, 733, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_75 :
    m7bbhb_00a_evBoxOk 8 ⟨733, 737, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_76 :
    m7bbhb_00a_evBoxOk 8 ⟨737, 741, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_77 :
    m7bbhb_00a_evBoxOk 8 ⟨741, 745, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_78 :
    m7bbhb_00a_evBoxOk 8 ⟨745, 749, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_79 :
    m7bbhb_00a_evBoxOk 8 ⟨749, 753, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_80 :
    m7bbhb_00a_evBoxOk 8 ⟨753, 757, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_81 :
    m7bbhb_00a_evBoxOk 8 ⟨757, 761, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_82 :
    m7bbhb_00a_evBoxOk 8 ⟨761, 765, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_83 :
    m7bbhb_00a_evBoxOk 8 ⟨765, 769, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_84 :
    m7bbhb_00a_evBoxOk 8 ⟨769, 773, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_85 :
    m7bbhb_00a_evBoxOk 8 ⟨773, 777, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_86 :
    m7bbhb_00a_evBoxOk 8 ⟨777, 781, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_87 :
    m7bbhb_00a_evBoxOk 8 ⟨781, 789, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_88 :
    m7bbhb_00a_evBoxOk 8 ⟨789, 797, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_89 :
    m7bbhb_00a_evBoxOk 8 ⟨797, 805, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_90 :
    m7bbhb_00a_evBoxOk 8 ⟨805, 813, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_91 :
    m7bbhb_00a_evBoxOk 8 ⟨813, 821, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_92 :
    m7bbhb_00a_evBoxOk 8 ⟨821, 829, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_93 :
    m7bbhb_00a_evBoxOk 8 ⟨829, 837, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_94 :
    m7bbhb_00a_evBoxOk 8 ⟨837, 845, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_95 :
    m7bbhb_00a_evBoxOk 8 ⟨845, 853, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_96 :
    m7bbhb_00a_evBoxOk 8 ⟨853, 861, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_97 :
    m7bbhb_00a_evBoxOk 8 ⟨861, 869, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_98 :
    m7bbhb_00a_evBoxOk 8 ⟨869, 877, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_99 :
    m7bbhb_00a_evBoxOk 8 ⟨877, 885, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_100 :
    m7bbhb_00a_evBoxOk 8 ⟨885, 893, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_101 :
    m7bbhb_00a_evBoxOk 8 ⟨893, 901, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_102 :
    m7bbhb_00a_evBoxOk 8 ⟨901, 909, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_103 :
    m7bbhb_00a_evBoxOk 8 ⟨909, 917, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_104 :
    m7bbhb_00a_evBoxOk 8 ⟨917, 925, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_105 :
    m7bbhb_00a_evBoxOk 8 ⟨925, 933, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_106 :
    m7bbhb_00a_evBoxOk 8 ⟨933, 941, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_107 :
    m7bbhb_00a_evBoxOk 8 ⟨941, 949, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_108 :
    m7bbhb_00a_evBoxOk 8 ⟨949, 957, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_109 :
    m7bbhb_00a_evBoxOk 8 ⟨957, 965, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_110 :
    m7bbhb_00a_evBoxOk 8 ⟨965, 973, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_111 :
    m7bbhb_00a_evBoxOk 8 ⟨973, 981, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_112 :
    m7bbhb_00a_evBoxOk 8 ⟨981, 989, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_113 :
    m7bbhb_00a_evBoxOk 8 ⟨989, 997, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_114 :
    m7bbhb_00a_evBoxOk 8 ⟨997, 1005, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_115 :
    m7bbhb_00a_evBoxOk 8 ⟨1005, 1013, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_116 :
    m7bbhb_00a_evBoxOk 8 ⟨1013, 1021, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_117 :
    m7bbhb_00a_evBoxOk 8 ⟨1021, 1029, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_118 :
    m7bbhb_00a_evBoxOk 8 ⟨1029, 1037, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_119 :
    m7bbhb_00a_evBoxOk 8 ⟨1037, 1045, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_120 :
    m7bbhb_00a_evBoxOk 8 ⟨1045, 1053, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_121 :
    m7bbhb_00a_evBoxOk 8 ⟨1053, 1061, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_122 :
    m7bbhb_00a_evBoxOk 8 ⟨1061, 1069, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_123 :
    m7bbhb_00a_evBoxOk 8 ⟨1069, 1077, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_124 :
    m7bbhb_00a_evBoxOk 8 ⟨1077, 1085, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_125 :
    m7bbhb_00a_evBoxOk 8 ⟨1085, 1101, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_126 :
    m7bbhb_00a_evBoxOk 8 ⟨1101, 1117, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_127 :
    m7bbhb_00a_evBoxOk 8 ⟨1117, 1133, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_128 :
    m7bbhb_00a_evBoxOk 8 ⟨1133, 1149, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_129 :
    m7bbhb_00a_evBoxOk 8 ⟨1149, 1165, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_130 :
    m7bbhb_00a_evBoxOk 8 ⟨1165, 1181, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_131 :
    m7bbhb_00a_evBoxOk 8 ⟨1181, 1197, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_132 :
    m7bbhb_00a_evBoxOk 8 ⟨1197, 1213, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_133 :
    m7bbhb_00a_evBoxOk 8 ⟨1213, 1229, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_134 :
    m7bbhb_00a_evBoxOk 8 ⟨1229, 1245, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_135 :
    m7bbhb_00a_evBoxOk 8 ⟨1245, 1261, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_136 :
    m7bbhb_00a_evBoxOk 8 ⟨1261, 1277, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_137 :
    m7bbhb_00a_evBoxOk 8 ⟨1277, 1293, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_138 :
    m7bbhb_00a_evBoxOk 8 ⟨1293, 1309, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_139 :
    m7bbhb_00a_evBoxOk 8 ⟨1309, 1325, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_140 :
    m7bbhb_00a_evBoxOk 8 ⟨1325, 1341, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_141 :
    m7bbhb_00a_evBoxOk 8 ⟨1341, 1357, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_142 :
    m7bbhb_00a_evBoxOk 8 ⟨1357, 1373, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_143 :
    m7bbhb_00a_evBoxOk 8 ⟨1373, 1389, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_144 :
    m7bbhb_00a_evBoxOk 8 ⟨1389, 1405, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_145 :
    m7bbhb_00a_evBoxOk 8 ⟨1405, 1421, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_146 :
    m7bbhb_00a_evBoxOk 8 ⟨1421, 1437, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_147 :
    m7bbhb_00a_evBoxOk 8 ⟨1437, 1469, 64, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_148 :
    m7bbhb_00a_evBoxOk 8 ⟨1469, 1501, 64, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_149 :
    m7bbhb_00a_evBoxOk 8 ⟨1501, 1533, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_150 :
    m7bbhb_00a_evBoxOk 8 ⟨1533, 1565, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_151 :
    m7bbhb_00a_evBoxOk 8 ⟨1565, 1597, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_152 :
    m7bbhb_00a_evBoxOk 8 ⟨1597, 1629, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_153 :
    m7bbhb_00a_evBoxOk 8 ⟨1629, 1661, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_154 :
    m7bbhb_00a_evBoxOk 8 ⟨1661, 1693, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_155 :
    m7bbhb_00a_evBoxOk 8 ⟨1693, 1725, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_156 :
    m7bbhb_00a_evBoxOk 8 ⟨1725, 1757, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_157 :
    m7bbhb_00a_evBoxOk 8 ⟨1757, 1789, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_158 :
    m7bbhb_00a_evBoxOk 8 ⟨1789, 1821, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_159 :
    m7bbhb_00a_evBoxOk 8 ⟨1821, 1853, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_160 :
    m7bbhb_00a_evBoxOk 8 ⟨1853, 1885, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_161 :
    m7bbhb_00a_evBoxOk 8 ⟨1885, 1917, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_162 :
    m7bbhb_00a_evBoxOk 8 ⟨1917, 1949, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_163 :
    m7bbhb_00a_evBoxOk 8 ⟨1949, 1981, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_164 :
    m7bbhb_00a_evBoxOk 8 ⟨1981, 2013, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_165 :
    m7bbhb_00a_evBoxOk 8 ⟨2013, 2077, 64, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_166 :
    m7bbhb_00a_evBoxOk 8 ⟨2077, 2141, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_167 :
    m7bbhb_00a_evBoxOk 8 ⟨2141, 2205, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_168 :
    m7bbhb_00a_evBoxOk 8 ⟨2205, 2269, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_169 :
    m7bbhb_00a_evBoxOk 8 ⟨2269, 2333, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_170 :
    m7bbhb_00a_evBoxOk 8 ⟨2333, 2397, 64, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_171 :
    m7bbhb_00a_evBoxOk 8 ⟨2397, 2461, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_172 :
    m7bbhb_00a_evBoxOk 8 ⟨2461, 2525, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_173 :
    m7bbhb_00a_evBoxOk 8 ⟨2525, 2589, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_174 :
    m7bbhb_00a_evBoxOk 8 ⟨2589, 2653, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_175 :
    m7bbhb_00a_evBoxOk 8 ⟨2653, 2717, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_176 :
    m7bbhb_00a_evBoxOk 8 ⟨2717, 2781, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_177 :
    m7bbhb_00a_evBoxOk 8 ⟨2781, 2845, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_178 :
    m7bbhb_00a_evBoxOk 8 ⟨2845, 2909, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_179 :
    m7bbhb_00a_evBoxOk 8 ⟨2909, 2973, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_180 :
    m7bbhb_00a_evBoxOk 8 ⟨2973, 3072, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_00a_m11 m7bbhb_00a_m12 m7bbhb_00a_m22
      m7bbhb_00a_m11Col m7bbhb_00a_m12Col m7bbhb_00a_m22Col
      m7bbhb_00a_hsI m7bbhb_00a_hσI m7bbhb_00a_heI
      8 48 1
      689 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_00a_m11 m7bbhb_00a_m12 m7bbhb_00a_m22
      m7bbhb_00a_m11Col m7bbhb_00a_m12Col m7bbhb_00a_m22Col
      m7bbhb_00a_hsI m7bbhb_00a_hσI m7bbhb_00a_heI
      8 48 1
      9 1 (m7bbhb_00a_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_59 <|
  hr
private theorem m7bbhb_00a_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_00a_m11 m7bbhb_00a_m12 m7bbhb_00a_m22
      m7bbhb_00a_m11Col m7bbhb_00a_m12Col m7bbhb_00a_m22Col
      m7bbhb_00a_hsI m7bbhb_00a_hσI m7bbhb_00a_heI
      8 48 1
      1045 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_00a_m11 m7bbhb_00a_m12 m7bbhb_00a_m22
      m7bbhb_00a_m11Col m7bbhb_00a_m12Col m7bbhb_00a_m22Col
      m7bbhb_00a_hsI m7bbhb_00a_hσI m7bbhb_00a_heI
      8 48 1
      689 64 (m7bbhb_00a_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_119 <|
  hr
private theorem m7bbhb_00a_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_00a_m11 m7bbhb_00a_m12 m7bbhb_00a_m22
      m7bbhb_00a_m11Col m7bbhb_00a_m12Col m7bbhb_00a_m22Col
      m7bbhb_00a_hsI m7bbhb_00a_hσI m7bbhb_00a_heI
      8 48 1
      2973 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_00a_m11 m7bbhb_00a_m12 m7bbhb_00a_m22
      m7bbhb_00a_m11Col m7bbhb_00a_m12Col m7bbhb_00a_m22Col
      m7bbhb_00a_hsI m7bbhb_00a_hσI m7bbhb_00a_heI
      8 48 1
      1045 64 (m7bbhb_00a_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_179 <|
  hr
private theorem m7bbhb_00a_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_00a_m11 m7bbhb_00a_m12 m7bbhb_00a_m22
      m7bbhb_00a_m11Col m7bbhb_00a_m12Col m7bbhb_00a_m22Col
      m7bbhb_00a_hsI m7bbhb_00a_hσI m7bbhb_00a_heI
      8 48 1
      2973 64 m7bbhb_00a_ev8_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_ev8_180 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m7bbhb_00a_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_00a_m11 m7bbhb_00a_m12 m7bbhb_00a_m22
      m7bbhb_00a_m11Col m7bbhb_00a_m12Col m7bbhb_00a_m22Col
      m7bbhb_00a_hsI m7bbhb_00a_hσI m7bbhb_00a_heI
      8 48 1
      9 1 m7bbhb_00a_ev8_boxes = true :=
  m7bbhb_00a_ev8_ok_s0 <|
  m7bbhb_00a_ev8_ok_s1 <|
  m7bbhb_00a_ev8_ok_s2 <|
  m7bbhb_00a_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
