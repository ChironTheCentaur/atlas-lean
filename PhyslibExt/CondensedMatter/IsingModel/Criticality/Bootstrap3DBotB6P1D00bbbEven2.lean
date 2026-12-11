/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6P1D00bbbCore

/-!
# Mixed Even Chunk 2 for `[0.518225,0.5184]x[1.39375,1.394]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b6p1d_00bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6p1d_00bbb_ev4_0 :
    b6p1d_00bbb_evBoxOk 4 ⟨640, 641, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_1 :
    b6p1d_00bbb_evBoxOk 4 ⟨641, 642, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_2 :
    b6p1d_00bbb_evBoxOk 4 ⟨321, 322, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_3 :
    b6p1d_00bbb_evBoxOk 4 ⟨322, 323, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_4 :
    b6p1d_00bbb_evBoxOk 4 ⟨323, 324, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_5 :
    b6p1d_00bbb_evBoxOk 4 ⟨324, 325, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_6 :
    b6p1d_00bbb_evBoxOk 4 ⟨325, 326, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_7 :
    b6p1d_00bbb_evBoxOk 4 ⟨326, 327, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_8 :
    b6p1d_00bbb_evBoxOk 4 ⟨327, 328, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_9 :
    b6p1d_00bbb_evBoxOk 4 ⟨328, 329, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_10 :
    b6p1d_00bbb_evBoxOk 4 ⟨329, 330, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_11 :
    b6p1d_00bbb_evBoxOk 4 ⟨330, 331, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_12 :
    b6p1d_00bbb_evBoxOk 4 ⟨331, 332, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_13 :
    b6p1d_00bbb_evBoxOk 4 ⟨332, 333, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_14 :
    b6p1d_00bbb_evBoxOk 4 ⟨333, 334, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_15 :
    b6p1d_00bbb_evBoxOk 4 ⟨334, 335, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_16 :
    b6p1d_00bbb_evBoxOk 4 ⟨335, 336, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_17 :
    b6p1d_00bbb_evBoxOk 4 ⟨336, 337, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_18 :
    b6p1d_00bbb_evBoxOk 4 ⟨337, 338, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_19 :
    b6p1d_00bbb_evBoxOk 4 ⟨338, 339, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_20 :
    b6p1d_00bbb_evBoxOk 4 ⟨339, 340, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_21 :
    b6p1d_00bbb_evBoxOk 4 ⟨340, 341, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_22 :
    b6p1d_00bbb_evBoxOk 4 ⟨682, 683, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_23 :
    b6p1d_00bbb_evBoxOk 4 ⟨683, 684, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_24 :
    b6p1d_00bbb_evBoxOk 4 ⟨684, 685, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_25 :
    b6p1d_00bbb_evBoxOk 4 ⟨685, 686, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_26 :
    b6p1d_00bbb_evBoxOk 4 ⟨686, 687, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_27 :
    b6p1d_00bbb_evBoxOk 4 ⟨687, 688, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_28 :
    b6p1d_00bbb_evBoxOk 4 ⟨688, 689, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_29 :
    b6p1d_00bbb_evBoxOk 4 ⟨689, 690, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_30 :
    b6p1d_00bbb_evBoxOk 4 ⟨690, 691, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_31 :
    b6p1d_00bbb_evBoxOk 4 ⟨691, 692, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_32 :
    b6p1d_00bbb_evBoxOk 4 ⟨692, 693, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_33 :
    b6p1d_00bbb_evBoxOk 4 ⟨693, 694, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_34 :
    b6p1d_00bbb_evBoxOk 4 ⟨694, 695, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_35 :
    b6p1d_00bbb_evBoxOk 4 ⟨695, 696, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_36 :
    b6p1d_00bbb_evBoxOk 4 ⟨696, 697, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_37 :
    b6p1d_00bbb_evBoxOk 4 ⟨697, 698, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_38 :
    b6p1d_00bbb_evBoxOk 4 ⟨698, 699, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_39 :
    b6p1d_00bbb_evBoxOk 4 ⟨699, 700, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_40 :
    b6p1d_00bbb_evBoxOk 4 ⟨700, 701, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_41 :
    b6p1d_00bbb_evBoxOk 4 ⟨701, 702, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_42 :
    b6p1d_00bbb_evBoxOk 4 ⟨702, 703, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_43 :
    b6p1d_00bbb_evBoxOk 4 ⟨703, 704, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_44 :
    b6p1d_00bbb_evBoxOk 4 ⟨704, 705, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_45 :
    b6p1d_00bbb_evBoxOk 4 ⟨705, 706, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_46 :
    b6p1d_00bbb_evBoxOk 4 ⟨706, 707, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_47 :
    b6p1d_00bbb_evBoxOk 4 ⟨707, 708, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_48 :
    b6p1d_00bbb_evBoxOk 4 ⟨708, 709, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_49 :
    b6p1d_00bbb_evBoxOk 4 ⟨709, 710, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_50 :
    b6p1d_00bbb_evBoxOk 4 ⟨710, 711, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_51 :
    b6p1d_00bbb_evBoxOk 4 ⟨711, 712, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_52 :
    b6p1d_00bbb_evBoxOk 4 ⟨712, 713, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_53 :
    b6p1d_00bbb_evBoxOk 4 ⟨713, 714, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_54 :
    b6p1d_00bbb_evBoxOk 4 ⟨714, 715, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_55 :
    b6p1d_00bbb_evBoxOk 4 ⟨715, 716, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_56 :
    b6p1d_00bbb_evBoxOk 4 ⟨716, 717, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_57 :
    b6p1d_00bbb_evBoxOk 4 ⟨717, 718, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_58 :
    b6p1d_00bbb_evBoxOk 4 ⟨718, 719, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_59 :
    b6p1d_00bbb_evBoxOk 4 ⟨719, 720, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_60 :
    b6p1d_00bbb_evBoxOk 4 ⟨720, 721, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_61 :
    b6p1d_00bbb_evBoxOk 4 ⟨721, 722, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_62 :
    b6p1d_00bbb_evBoxOk 4 ⟨722, 723, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_63 :
    b6p1d_00bbb_evBoxOk 4 ⟨723, 724, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_64 :
    b6p1d_00bbb_evBoxOk 4 ⟨724, 725, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_65 :
    b6p1d_00bbb_evBoxOk 4 ⟨725, 727, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_66 :
    b6p1d_00bbb_evBoxOk 4 ⟨727, 729, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_67 :
    b6p1d_00bbb_evBoxOk 4 ⟨729, 731, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_68 :
    b6p1d_00bbb_evBoxOk 4 ⟨731, 733, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_69 :
    b6p1d_00bbb_evBoxOk 4 ⟨733, 735, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_70 :
    b6p1d_00bbb_evBoxOk 4 ⟨735, 737, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_71 :
    b6p1d_00bbb_evBoxOk 4 ⟨737, 739, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_72 :
    b6p1d_00bbb_evBoxOk 4 ⟨739, 741, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_73 :
    b6p1d_00bbb_evBoxOk 4 ⟨741, 743, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_74 :
    b6p1d_00bbb_evBoxOk 4 ⟨743, 745, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_75 :
    b6p1d_00bbb_evBoxOk 4 ⟨745, 747, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_76 :
    b6p1d_00bbb_evBoxOk 4 ⟨747, 749, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_77 :
    b6p1d_00bbb_evBoxOk 4 ⟨749, 751, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_78 :
    b6p1d_00bbb_evBoxOk 4 ⟨751, 753, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_79 :
    b6p1d_00bbb_evBoxOk 4 ⟨753, 755, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_80 :
    b6p1d_00bbb_evBoxOk 4 ⟨755, 757, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_81 :
    b6p1d_00bbb_evBoxOk 4 ⟨757, 759, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_82 :
    b6p1d_00bbb_evBoxOk 4 ⟨759, 761, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_83 :
    b6p1d_00bbb_evBoxOk 4 ⟨761, 763, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_84 :
    b6p1d_00bbb_evBoxOk 4 ⟨763, 765, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_85 :
    b6p1d_00bbb_evBoxOk 4 ⟨765, 767, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_86 :
    b6p1d_00bbb_evBoxOk 4 ⟨767, 769, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_87 :
    b6p1d_00bbb_evBoxOk 4 ⟨769, 771, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_88 :
    b6p1d_00bbb_evBoxOk 4 ⟨771, 773, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_89 :
    b6p1d_00bbb_evBoxOk 4 ⟨773, 775, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_90 :
    b6p1d_00bbb_evBoxOk 4 ⟨775, 777, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_91 :
    b6p1d_00bbb_evBoxOk 4 ⟨777, 779, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_92 :
    b6p1d_00bbb_evBoxOk 4 ⟨779, 781, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_93 :
    b6p1d_00bbb_evBoxOk 4 ⟨781, 783, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_94 :
    b6p1d_00bbb_evBoxOk 4 ⟨783, 785, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_95 :
    b6p1d_00bbb_evBoxOk 4 ⟨785, 787, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_96 :
    b6p1d_00bbb_evBoxOk 4 ⟨787, 789, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_97 :
    b6p1d_00bbb_evBoxOk 4 ⟨789, 791, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_98 :
    b6p1d_00bbb_evBoxOk 4 ⟨791, 793, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_99 :
    b6p1d_00bbb_evBoxOk 4 ⟨793, 795, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_100 :
    b6p1d_00bbb_evBoxOk 4 ⟨795, 797, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_101 :
    b6p1d_00bbb_evBoxOk 4 ⟨797, 799, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_102 :
    b6p1d_00bbb_evBoxOk 4 ⟨799, 801, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_103 :
    b6p1d_00bbb_evBoxOk 4 ⟨801, 803, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_104 :
    b6p1d_00bbb_evBoxOk 4 ⟨803, 805, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_105 :
    b6p1d_00bbb_evBoxOk 4 ⟨805, 807, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_106 :
    b6p1d_00bbb_evBoxOk 4 ⟨807, 809, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_107 :
    b6p1d_00bbb_evBoxOk 4 ⟨809, 811, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_108 :
    b6p1d_00bbb_evBoxOk 4 ⟨811, 815, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_109 :
    b6p1d_00bbb_evBoxOk 4 ⟨815, 819, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_110 :
    b6p1d_00bbb_evBoxOk 4 ⟨819, 823, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_111 :
    b6p1d_00bbb_evBoxOk 4 ⟨823, 827, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_112 :
    b6p1d_00bbb_evBoxOk 4 ⟨827, 831, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_113 :
    b6p1d_00bbb_evBoxOk 4 ⟨831, 835, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_114 :
    b6p1d_00bbb_evBoxOk 4 ⟨835, 839, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_115 :
    b6p1d_00bbb_evBoxOk 4 ⟨839, 843, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_116 :
    b6p1d_00bbb_evBoxOk 4 ⟨843, 847, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_117 :
    b6p1d_00bbb_evBoxOk 4 ⟨847, 851, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_118 :
    b6p1d_00bbb_evBoxOk 4 ⟨851, 855, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_119 :
    b6p1d_00bbb_evBoxOk 4 ⟨855, 859, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_120 :
    b6p1d_00bbb_evBoxOk 4 ⟨859, 863, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_121 :
    b6p1d_00bbb_evBoxOk 4 ⟨863, 867, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_122 :
    b6p1d_00bbb_evBoxOk 4 ⟨867, 869, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_123 :
    b6p1d_00bbb_evBoxOk 4 ⟨869, 871, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_124 :
    b6p1d_00bbb_evBoxOk 4 ⟨871, 873, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_125 :
    b6p1d_00bbb_evBoxOk 4 ⟨873, 875, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_126 :
    b6p1d_00bbb_evBoxOk 4 ⟨875, 877, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_127 :
    b6p1d_00bbb_evBoxOk 4 ⟨877, 879, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_128 :
    b6p1d_00bbb_evBoxOk 4 ⟨879, 881, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_129 :
    b6p1d_00bbb_evBoxOk 4 ⟨881, 883, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_130 :
    b6p1d_00bbb_evBoxOk 4 ⟨883, 885, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_131 :
    b6p1d_00bbb_evBoxOk 4 ⟨885, 887, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_132 :
    b6p1d_00bbb_evBoxOk 4 ⟨887, 889, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_133 :
    b6p1d_00bbb_evBoxOk 4 ⟨889, 891, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_134 :
    b6p1d_00bbb_evBoxOk 4 ⟨891, 893, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_135 :
    b6p1d_00bbb_evBoxOk 4 ⟨893, 895, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_136 :
    b6p1d_00bbb_evBoxOk 4 ⟨895, 897, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_137 :
    b6p1d_00bbb_evBoxOk 4 ⟨897, 899, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_138 :
    b6p1d_00bbb_evBoxOk 4 ⟨899, 901, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_139 :
    b6p1d_00bbb_evBoxOk 4 ⟨901, 903, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_140 :
    b6p1d_00bbb_evBoxOk 4 ⟨903, 905, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_141 :
    b6p1d_00bbb_evBoxOk 4 ⟨905, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_142 :
    b6p1d_00bbb_evBoxOk 4 ⟨907, 909, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_143 :
    b6p1d_00bbb_evBoxOk 4 ⟨909, 911, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_144 :
    b6p1d_00bbb_evBoxOk 4 ⟨911, 913, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_145 :
    b6p1d_00bbb_evBoxOk 4 ⟨913, 915, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_146 :
    b6p1d_00bbb_evBoxOk 4 ⟨915, 917, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_147 :
    b6p1d_00bbb_evBoxOk 4 ⟨917, 919, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_148 :
    b6p1d_00bbb_evBoxOk 4 ⟨919, 921, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_149 :
    b6p1d_00bbb_evBoxOk 4 ⟨921, 923, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_150 :
    b6p1d_00bbb_evBoxOk 4 ⟨923, 925, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_151 :
    b6p1d_00bbb_evBoxOk 4 ⟨925, 927, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_152 :
    b6p1d_00bbb_evBoxOk 4 ⟨927, 929, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_153 :
    b6p1d_00bbb_evBoxOk 4 ⟨929, 931, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_154 :
    b6p1d_00bbb_evBoxOk 4 ⟨931, 933, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_155 :
    b6p1d_00bbb_evBoxOk 4 ⟨933, 935, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_156 :
    b6p1d_00bbb_evBoxOk 4 ⟨935, 937, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_157 :
    b6p1d_00bbb_evBoxOk 4 ⟨937, 939, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_158 :
    b6p1d_00bbb_evBoxOk 4 ⟨939, 941, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_159 :
    b6p1d_00bbb_evBoxOk 4 ⟨941, 943, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_160 :
    b6p1d_00bbb_evBoxOk 4 ⟨943, 945, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_161 :
    b6p1d_00bbb_evBoxOk 4 ⟨945, 947, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_162 :
    b6p1d_00bbb_evBoxOk 4 ⟨947, 948, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_163 :
    b6p1d_00bbb_evBoxOk 4 ⟨948, 949, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_164 :
    b6p1d_00bbb_evBoxOk 4 ⟨949, 950, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_165 :
    b6p1d_00bbb_evBoxOk 4 ⟨950, 951, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_166 :
    b6p1d_00bbb_evBoxOk 4 ⟨951, 952, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_167 :
    b6p1d_00bbb_evBoxOk 4 ⟨952, 953, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_168 :
    b6p1d_00bbb_evBoxOk 4 ⟨953, 954, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_169 :
    b6p1d_00bbb_evBoxOk 4 ⟨954, 955, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_170 :
    b6p1d_00bbb_evBoxOk 4 ⟨955, 956, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_171 :
    b6p1d_00bbb_evBoxOk 4 ⟨956, 957, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_172 :
    b6p1d_00bbb_evBoxOk 4 ⟨957, 958, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_173 :
    b6p1d_00bbb_evBoxOk 4 ⟨958, 959, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_174 :
    b6p1d_00bbb_evBoxOk 4 ⟨959, 960, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_175 :
    b6p1d_00bbb_evBoxOk 4 ⟨960, 961, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_176 :
    b6p1d_00bbb_evBoxOk 4 ⟨961, 962, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_177 :
    b6p1d_00bbb_evBoxOk 4 ⟨962, 963, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_178 :
    b6p1d_00bbb_evBoxOk 4 ⟨963, 964, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_179 :
    b6p1d_00bbb_evBoxOk 4 ⟨964, 965, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_180 :
    b6p1d_00bbb_evBoxOk 4 ⟨965, 966, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_181 :
    b6p1d_00bbb_evBoxOk 4 ⟨966, 967, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_182 :
    b6p1d_00bbb_evBoxOk 4 ⟨967, 968, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_183 :
    b6p1d_00bbb_evBoxOk 4 ⟨968, 969, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_184 :
    b6p1d_00bbb_evBoxOk 4 ⟨969, 970, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_185 :
    b6p1d_00bbb_evBoxOk 4 ⟨970, 971, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_186 :
    b6p1d_00bbb_evBoxOk 4 ⟨971, 972, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_187 :
    b6p1d_00bbb_evBoxOk 4 ⟨972, 973, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_188 :
    b6p1d_00bbb_evBoxOk 4 ⟨973, 974, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_189 :
    b6p1d_00bbb_evBoxOk 4 ⟨974, 975, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_190 :
    b6p1d_00bbb_evBoxOk 4 ⟨975, 976, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_191 :
    b6p1d_00bbb_evBoxOk 4 ⟨976, 977, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_192 :
    b6p1d_00bbb_evBoxOk 4 ⟨977, 978, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_193 :
    b6p1d_00bbb_evBoxOk 4 ⟨978, 979, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_194 :
    b6p1d_00bbb_evBoxOk 4 ⟨979, 980, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_195 :
    b6p1d_00bbb_evBoxOk 4 ⟨980, 981, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_196 :
    b6p1d_00bbb_evBoxOk 4 ⟨981, 982, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_197 :
    b6p1d_00bbb_evBoxOk 4 ⟨982, 983, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_198 :
    b6p1d_00bbb_evBoxOk 4 ⟨983, 984, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_199 :
    b6p1d_00bbb_evBoxOk 4 ⟨984, 985, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_200 :
    b6p1d_00bbb_evBoxOk 4 ⟨985, 986, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_201 :
    b6p1d_00bbb_evBoxOk 4 ⟨986, 987, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_202 :
    b6p1d_00bbb_evBoxOk 4 ⟨987, 988, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_203 :
    b6p1d_00bbb_evBoxOk 4 ⟨988, 989, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_204 :
    b6p1d_00bbb_evBoxOk 4 ⟨989, 990, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_205 :
    b6p1d_00bbb_evBoxOk 4 ⟨990, 991, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_206 :
    b6p1d_00bbb_evBoxOk 4 ⟨991, 992, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_207 :
    b6p1d_00bbb_evBoxOk 4 ⟨992, 993, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_208 :
    b6p1d_00bbb_evBoxOk 4 ⟨993, 994, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_209 :
    b6p1d_00bbb_evBoxOk 4 ⟨994, 995, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_210 :
    b6p1d_00bbb_evBoxOk 4 ⟨995, 996, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_211 :
    b6p1d_00bbb_evBoxOk 4 ⟨996, 997, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_212 :
    b6p1d_00bbb_evBoxOk 4 ⟨997, 999, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_213 :
    b6p1d_00bbb_evBoxOk 4 ⟨999, 1001, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_214 :
    b6p1d_00bbb_evBoxOk 4 ⟨1001, 1003, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_215 :
    b6p1d_00bbb_evBoxOk 4 ⟨1003, 1005, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_216 :
    b6p1d_00bbb_evBoxOk 4 ⟨1005, 1007, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_217 :
    b6p1d_00bbb_evBoxOk 4 ⟨1007, 1009, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_218 :
    b6p1d_00bbb_evBoxOk 4 ⟨1009, 1011, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_219 :
    b6p1d_00bbb_evBoxOk 4 ⟨1011, 1013, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_220 :
    b6p1d_00bbb_evBoxOk 4 ⟨1013, 1015, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_221 :
    b6p1d_00bbb_evBoxOk 4 ⟨1015, 1017, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_222 :
    b6p1d_00bbb_evBoxOk 4 ⟨1017, 1019, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_223 :
    b6p1d_00bbb_evBoxOk 4 ⟨1019, 1021, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_224 :
    b6p1d_00bbb_evBoxOk 4 ⟨1021, 1023, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_225 :
    b6p1d_00bbb_evBoxOk 4 ⟨1023, 1025, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_226 :
    b6p1d_00bbb_evBoxOk 4 ⟨1025, 1027, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_227 :
    b6p1d_00bbb_evBoxOk 4 ⟨1027, 1029, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_228 :
    b6p1d_00bbb_evBoxOk 4 ⟨1029, 1031, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_229 :
    b6p1d_00bbb_evBoxOk 4 ⟨1031, 1033, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_230 :
    b6p1d_00bbb_evBoxOk 4 ⟨1033, 1035, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_231 :
    b6p1d_00bbb_evBoxOk 4 ⟨1035, 1037, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_232 :
    b6p1d_00bbb_evBoxOk 4 ⟨1037, 1039, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_233 :
    b6p1d_00bbb_evBoxOk 4 ⟨1039, 1041, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_234 :
    b6p1d_00bbb_evBoxOk 4 ⟨1041, 1043, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_235 :
    b6p1d_00bbb_evBoxOk 4 ⟨1043, 1045, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_236 :
    b6p1d_00bbb_evBoxOk 4 ⟨1045, 1047, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_237 :
    b6p1d_00bbb_evBoxOk 4 ⟨1047, 1049, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_238 :
    b6p1d_00bbb_evBoxOk 4 ⟨1049, 1051, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_239 :
    b6p1d_00bbb_evBoxOk 4 ⟨1051, 1053, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_240 :
    b6p1d_00bbb_evBoxOk 4 ⟨1053, 1055, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_241 :
    b6p1d_00bbb_evBoxOk 4 ⟨1055, 1057, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_242 :
    b6p1d_00bbb_evBoxOk 4 ⟨1057, 1059, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_243 :
    b6p1d_00bbb_evBoxOk 4 ⟨1059, 1061, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_244 :
    b6p1d_00bbb_evBoxOk 4 ⟨1061, 1063, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_245 :
    b6p1d_00bbb_evBoxOk 4 ⟨1063, 1065, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_246 :
    b6p1d_00bbb_evBoxOk 4 ⟨1065, 1067, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_247 :
    b6p1d_00bbb_evBoxOk 4 ⟨1067, 1069, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_248 :
    b6p1d_00bbb_evBoxOk 4 ⟨1069, 1071, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_249 :
    b6p1d_00bbb_evBoxOk 4 ⟨1071, 1073, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_250 :
    b6p1d_00bbb_evBoxOk 4 ⟨1073, 1075, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_251 :
    b6p1d_00bbb_evBoxOk 4 ⟨1075, 1079, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_252 :
    b6p1d_00bbb_evBoxOk 4 ⟨1079, 1083, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_253 :
    b6p1d_00bbb_evBoxOk 4 ⟨1083, 1087, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_254 :
    b6p1d_00bbb_evBoxOk 4 ⟨1087, 1091, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_255 :
    b6p1d_00bbb_evBoxOk 4 ⟨1091, 1095, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_256 :
    b6p1d_00bbb_evBoxOk 4 ⟨1095, 1099, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_257 :
    b6p1d_00bbb_evBoxOk 4 ⟨1099, 1103, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_258 :
    b6p1d_00bbb_evBoxOk 4 ⟨1103, 1107, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_259 :
    b6p1d_00bbb_evBoxOk 4 ⟨1107, 1111, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_260 :
    b6p1d_00bbb_evBoxOk 4 ⟨1111, 1115, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_261 :
    b6p1d_00bbb_evBoxOk 4 ⟨1115, 1119, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_262 :
    b6p1d_00bbb_evBoxOk 4 ⟨1119, 1123, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_263 :
    b6p1d_00bbb_evBoxOk 4 ⟨1123, 1127, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_264 :
    b6p1d_00bbb_evBoxOk 4 ⟨1127, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_265 :
    b6p1d_00bbb_evBoxOk 4 ⟨1131, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_266 :
    b6p1d_00bbb_evBoxOk 4 ⟨1135, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_267 :
    b6p1d_00bbb_evBoxOk 4 ⟨1139, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_268 :
    b6p1d_00bbb_evBoxOk 4 ⟨1143, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_269 :
    b6p1d_00bbb_evBoxOk 4 ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_270 :
    b6p1d_00bbb_evBoxOk 4 ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_271 :
    b6p1d_00bbb_evBoxOk 4 ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_272 :
    b6p1d_00bbb_evBoxOk 4 ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_273 :
    b6p1d_00bbb_evBoxOk 4 ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_274 :
    b6p1d_00bbb_evBoxOk 4 ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_275 :
    b6p1d_00bbb_evBoxOk 4 ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_276 :
    b6p1d_00bbb_evBoxOk 4 ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_277 :
    b6p1d_00bbb_evBoxOk 4 ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_278 :
    b6p1d_00bbb_evBoxOk 4 ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_279 :
    b6p1d_00bbb_evBoxOk 4 ⟨1187, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_280 :
    b6p1d_00bbb_evBoxOk 4 ⟨1191, 1195, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_281 :
    b6p1d_00bbb_evBoxOk 4 ⟨1195, 1199, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_282 :
    b6p1d_00bbb_evBoxOk 4 ⟨1199, 1203, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_283 :
    b6p1d_00bbb_evBoxOk 4 ⟨1203, 1207, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_284 :
    b6p1d_00bbb_evBoxOk 4 ⟨1207, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_285 :
    b6p1d_00bbb_evBoxOk 4 ⟨1211, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_286 :
    b6p1d_00bbb_evBoxOk 4 ⟨1215, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_287 :
    b6p1d_00bbb_evBoxOk 4 ⟨1219, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_288 :
    b6p1d_00bbb_evBoxOk 4 ⟨1223, 1227, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_289 :
    b6p1d_00bbb_evBoxOk 4 ⟨1227, 1231, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_290 :
    b6p1d_00bbb_evBoxOk 4 ⟨1231, 1235, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_291 :
    b6p1d_00bbb_evBoxOk 4 ⟨1235, 1239, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_292 :
    b6p1d_00bbb_evBoxOk 4 ⟨1239, 1243, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_293 :
    b6p1d_00bbb_evBoxOk 4 ⟨1243, 1247, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_294 :
    b6p1d_00bbb_evBoxOk 4 ⟨1247, 1251, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_295 :
    b6p1d_00bbb_evBoxOk 4 ⟨1251, 1255, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_296 :
    b6p1d_00bbb_evBoxOk 4 ⟨1255, 1259, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_297 :
    b6p1d_00bbb_evBoxOk 4 ⟨1259, 1263, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_298 :
    b6p1d_00bbb_evBoxOk 4 ⟨1263, 1267, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_299 :
    b6p1d_00bbb_evBoxOk 4 ⟨1267, 1271, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_300 :
    b6p1d_00bbb_evBoxOk 4 ⟨1271, 1275, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_301 :
    b6p1d_00bbb_evBoxOk 4 ⟨1275, 1277, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_302 :
    b6p1d_00bbb_evBoxOk 4 ⟨1277, 1279, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_303 :
    b6p1d_00bbb_evBoxOk 4 ⟨1279, 1281, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_304 :
    b6p1d_00bbb_evBoxOk 4 ⟨1281, 1283, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_305 :
    b6p1d_00bbb_evBoxOk 4 ⟨1283, 1285, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_306 :
    b6p1d_00bbb_evBoxOk 4 ⟨1285, 1287, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_307 :
    b6p1d_00bbb_evBoxOk 4 ⟨1287, 1289, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_308 :
    b6p1d_00bbb_evBoxOk 4 ⟨1289, 1291, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_309 :
    b6p1d_00bbb_evBoxOk 4 ⟨1291, 1293, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_310 :
    b6p1d_00bbb_evBoxOk 4 ⟨1293, 1295, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_311 :
    b6p1d_00bbb_evBoxOk 4 ⟨1295, 1297, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_312 :
    b6p1d_00bbb_evBoxOk 4 ⟨1297, 1299, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_313 :
    b6p1d_00bbb_evBoxOk 4 ⟨1299, 1301, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_314 :
    b6p1d_00bbb_evBoxOk 4 ⟨1301, 1303, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_315 :
    b6p1d_00bbb_evBoxOk 4 ⟨1303, 1305, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_316 :
    b6p1d_00bbb_evBoxOk 4 ⟨1305, 1307, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_317 :
    b6p1d_00bbb_evBoxOk 4 ⟨1307, 1309, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_318 :
    b6p1d_00bbb_evBoxOk 4 ⟨1309, 1311, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_319 :
    b6p1d_00bbb_evBoxOk 4 ⟨1311, 1313, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_320 :
    b6p1d_00bbb_evBoxOk 4 ⟨1313, 1315, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_321 :
    b6p1d_00bbb_evBoxOk 4 ⟨1315, 1317, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_322 :
    b6p1d_00bbb_evBoxOk 4 ⟨1317, 1319, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_323 :
    b6p1d_00bbb_evBoxOk 4 ⟨1319, 1321, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_324 :
    b6p1d_00bbb_evBoxOk 4 ⟨1321, 1323, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_325 :
    b6p1d_00bbb_evBoxOk 4 ⟨1323, 1325, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_326 :
    b6p1d_00bbb_evBoxOk 4 ⟨1325, 1327, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_327 :
    b6p1d_00bbb_evBoxOk 4 ⟨1327, 1329, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_328 :
    b6p1d_00bbb_evBoxOk 4 ⟨1329, 1331, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_329 :
    b6p1d_00bbb_evBoxOk 4 ⟨1331, 1333, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_330 :
    b6p1d_00bbb_evBoxOk 4 ⟨1333, 1335, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_331 :
    b6p1d_00bbb_evBoxOk 4 ⟨1335, 1337, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_332 :
    b6p1d_00bbb_evBoxOk 4 ⟨1337, 1339, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_333 :
    b6p1d_00bbb_evBoxOk 4 ⟨1339, 1341, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_334 :
    b6p1d_00bbb_evBoxOk 4 ⟨1341, 1343, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_335 :
    b6p1d_00bbb_evBoxOk 4 ⟨1343, 1345, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_336 :
    b6p1d_00bbb_evBoxOk 4 ⟨1345, 1347, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_337 :
    b6p1d_00bbb_evBoxOk 4 ⟨1347, 1349, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_338 :
    b6p1d_00bbb_evBoxOk 4 ⟨1349, 1351, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_339 :
    b6p1d_00bbb_evBoxOk 4 ⟨1351, 1353, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_340 :
    b6p1d_00bbb_evBoxOk 4 ⟨1353, 1355, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_341 :
    b6p1d_00bbb_evBoxOk 4 ⟨1355, 1357, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_342 :
    b6p1d_00bbb_evBoxOk 4 ⟨1357, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_343 :
    b6p1d_00bbb_evBoxOk 4 ⟨1359, 1361, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_344 :
    b6p1d_00bbb_evBoxOk 4 ⟨1361, 1363, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_345 :
    b6p1d_00bbb_evBoxOk 4 ⟨1363, 1365, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_346 :
    b6p1d_00bbb_evBoxOk 4 ⟨1365, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_347 :
    b6p1d_00bbb_evBoxOk 4 ⟨1367, 1369, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_348 :
    b6p1d_00bbb_evBoxOk 4 ⟨1369, 1373, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_349 :
    b6p1d_00bbb_evBoxOk 4 ⟨1373, 1377, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_350 :
    b6p1d_00bbb_evBoxOk 4 ⟨1377, 1381, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_351 :
    b6p1d_00bbb_evBoxOk 4 ⟨1381, 1385, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_352 :
    b6p1d_00bbb_evBoxOk 4 ⟨1385, 1389, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_353 :
    b6p1d_00bbb_evBoxOk 4 ⟨1389, 1393, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_354 :
    b6p1d_00bbb_evBoxOk 4 ⟨1393, 1397, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_355 :
    b6p1d_00bbb_evBoxOk 4 ⟨1397, 1401, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_356 :
    b6p1d_00bbb_evBoxOk 4 ⟨1401, 1405, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_357 :
    b6p1d_00bbb_evBoxOk 4 ⟨1405, 1409, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_358 :
    b6p1d_00bbb_evBoxOk 4 ⟨1409, 1413, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_359 :
    b6p1d_00bbb_evBoxOk 4 ⟨1413, 1417, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_360 :
    b6p1d_00bbb_evBoxOk 4 ⟨1417, 1421, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_361 :
    b6p1d_00bbb_evBoxOk 4 ⟨1421, 1425, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_362 :
    b6p1d_00bbb_evBoxOk 4 ⟨1425, 1429, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_363 :
    b6p1d_00bbb_evBoxOk 4 ⟨1429, 1433, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_364 :
    b6p1d_00bbb_evBoxOk 4 ⟨1433, 1437, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_365 :
    b6p1d_00bbb_evBoxOk 4 ⟨1437, 1441, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_366 :
    b6p1d_00bbb_evBoxOk 4 ⟨1441, 1445, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_367 :
    b6p1d_00bbb_evBoxOk 4 ⟨1445, 1449, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_368 :
    b6p1d_00bbb_evBoxOk 4 ⟨1449, 1457, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_369 :
    b6p1d_00bbb_evBoxOk 4 ⟨1457, 1465, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_370 :
    b6p1d_00bbb_evBoxOk 4 ⟨1465, 1473, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_371 :
    b6p1d_00bbb_evBoxOk 4 ⟨1473, 1481, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_372 :
    b6p1d_00bbb_evBoxOk 4 ⟨1481, 1489, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_373 :
    b6p1d_00bbb_evBoxOk 4 ⟨1489, 1497, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_374 :
    b6p1d_00bbb_evBoxOk 4 ⟨1497, 1505, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_375 :
    b6p1d_00bbb_evBoxOk 4 ⟨1505, 1513, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_376 :
    b6p1d_00bbb_evBoxOk 4 ⟨1513, 1521, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_377 :
    b6p1d_00bbb_evBoxOk 4 ⟨1521, 1529, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_378 :
    b6p1d_00bbb_evBoxOk 4 ⟨1529, 1537, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_379 :
    b6p1d_00bbb_evBoxOk 4 ⟨1537, 1545, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_380 :
    b6p1d_00bbb_evBoxOk 4 ⟨1545, 1553, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_381 :
    b6p1d_00bbb_evBoxOk 4 ⟨1553, 1561, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_382 :
    b6p1d_00bbb_evBoxOk 4 ⟨1561, 1569, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_383 :
    b6p1d_00bbb_evBoxOk 4 ⟨1569, 1577, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_384 :
    b6p1d_00bbb_evBoxOk 4 ⟨1577, 1585, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_385 :
    b6p1d_00bbb_evBoxOk 4 ⟨1585, 1593, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_386 :
    b6p1d_00bbb_evBoxOk 4 ⟨1593, 1609, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_387 :
    b6p1d_00bbb_evBoxOk 4 ⟨1609, 1625, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_388 :
    b6p1d_00bbb_evBoxOk 4 ⟨1625, 1641, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_389 :
    b6p1d_00bbb_evBoxOk 4 ⟨1641, 1657, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_390 :
    b6p1d_00bbb_evBoxOk 4 ⟨1657, 1673, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_391 :
    b6p1d_00bbb_evBoxOk 4 ⟨1673, 1689, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_392 :
    b6p1d_00bbb_evBoxOk 4 ⟨1689, 1705, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_393 :
    b6p1d_00bbb_evBoxOk 4 ⟨1705, 1721, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_394 :
    b6p1d_00bbb_evBoxOk 4 ⟨1721, 1737, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_395 :
    b6p1d_00bbb_evBoxOk 4 ⟨1737, 1753, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_396 :
    b6p1d_00bbb_evBoxOk 4 ⟨1753, 1769, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_397 :
    b6p1d_00bbb_evBoxOk 4 ⟨1769, 1785, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_398 :
    b6p1d_00bbb_evBoxOk 4 ⟨1785, 1801, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_399 :
    b6p1d_00bbb_evBoxOk 4 ⟨1801, 1817, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_400 :
    b6p1d_00bbb_evBoxOk 4 ⟨1817, 1833, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_401 :
    b6p1d_00bbb_evBoxOk 4 ⟨1833, 1849, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_402 :
    b6p1d_00bbb_evBoxOk 4 ⟨1849, 1865, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_403 :
    b6p1d_00bbb_evBoxOk 4 ⟨1865, 1881, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_404 :
    b6p1d_00bbb_evBoxOk 4 ⟨1881, 1897, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_405 :
    b6p1d_00bbb_evBoxOk 4 ⟨1897, 1929, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_406 :
    b6p1d_00bbb_evBoxOk 4 ⟨1929, 1961, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_407 :
    b6p1d_00bbb_evBoxOk 4 ⟨1961, 1993, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_408 :
    b6p1d_00bbb_evBoxOk 4 ⟨1993, 2025, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_409 :
    b6p1d_00bbb_evBoxOk 4 ⟨2025, 2057, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_410 :
    b6p1d_00bbb_evBoxOk 4 ⟨2057, 2089, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_411 :
    b6p1d_00bbb_evBoxOk 4 ⟨2089, 2121, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_412 :
    b6p1d_00bbb_evBoxOk 4 ⟨2121, 2153, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_413 :
    b6p1d_00bbb_evBoxOk 4 ⟨2153, 2185, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_414 :
    b6p1d_00bbb_evBoxOk 4 ⟨2185, 2217, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_415 :
    b6p1d_00bbb_evBoxOk 4 ⟨2217, 2249, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_416 :
    b6p1d_00bbb_evBoxOk 4 ⟨2249, 2281, 128, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_417 :
    b6p1d_00bbb_evBoxOk 4 ⟨2281, 2313, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_418 :
    b6p1d_00bbb_evBoxOk 4 ⟨2313, 2345, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_419 :
    b6p1d_00bbb_evBoxOk 4 ⟨2345, 2377, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_420 :
    b6p1d_00bbb_evBoxOk 4 ⟨2377, 2409, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_421 :
    b6p1d_00bbb_evBoxOk 4 ⟨2409, 2441, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_422 :
    b6p1d_00bbb_evBoxOk 4 ⟨2441, 2473, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_423 :
    b6p1d_00bbb_evBoxOk 4 ⟨2473, 2505, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_424 :
    b6p1d_00bbb_evBoxOk 4 ⟨2505, 2569, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_425 :
    b6p1d_00bbb_evBoxOk 4 ⟨2569, 2633, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_426 :
    b6p1d_00bbb_evBoxOk 4 ⟨2633, 2697, 128, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_427 :
    b6p1d_00bbb_evBoxOk 4 ⟨2697, 2761, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_428 :
    b6p1d_00bbb_evBoxOk 4 ⟨2761, 2825, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_429 :
    b6p1d_00bbb_evBoxOk 4 ⟨2825, 2889, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_430 :
    b6p1d_00bbb_evBoxOk 4 ⟨2889, 2953, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_431 :
    b6p1d_00bbb_evBoxOk 4 ⟨2953, 3017, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_432 :
    b6p1d_00bbb_evBoxOk 4 ⟨3017, 3081, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_433 :
    b6p1d_00bbb_evBoxOk 4 ⟨3081, 3145, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_434 :
    b6p1d_00bbb_evBoxOk 4 ⟨3145, 3209, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_435 :
    b6p1d_00bbb_evBoxOk 4 ⟨3209, 3273, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_436 :
    b6p1d_00bbb_evBoxOk 4 ⟨3273, 3337, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_437 :
    b6p1d_00bbb_evBoxOk 4 ⟨3337, 3401, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_438 :
    b6p1d_00bbb_evBoxOk 4 ⟨3401, 3465, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_439 :
    b6p1d_00bbb_evBoxOk 4 ⟨3465, 3529, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_440 :
    b6p1d_00bbb_evBoxOk 4 ⟨3529, 3593, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_441 :
    b6p1d_00bbb_evBoxOk 4 ⟨3593, 3657, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_442 :
    b6p1d_00bbb_evBoxOk 4 ⟨3657, 3721, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_443 :
    b6p1d_00bbb_evBoxOk 4 ⟨3721, 3849, 128, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_444 :
    b6p1d_00bbb_evBoxOk 4 ⟨3849, 3977, 128, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_445 :
    b6p1d_00bbb_evBoxOk 4 ⟨3977, 4105, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_446 :
    b6p1d_00bbb_evBoxOk 4 ⟨4105, 4233, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_447 :
    b6p1d_00bbb_evBoxOk 4 ⟨4233, 4361, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_448 :
    b6p1d_00bbb_evBoxOk 4 ⟨4361, 4489, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_449 :
    b6p1d_00bbb_evBoxOk 4 ⟨4489, 4617, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_450 :
    b6p1d_00bbb_evBoxOk 4 ⟨4617, 4745, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_451 :
    b6p1d_00bbb_evBoxOk 4 ⟨4745, 4873, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_452 :
    b6p1d_00bbb_evBoxOk 4 ⟨4873, 5001, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_453 :
    b6p1d_00bbb_evBoxOk 4 ⟨5001, 5129, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_454 :
    b6p1d_00bbb_evBoxOk 4 ⟨5129, 5257, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_455 :
    b6p1d_00bbb_evBoxOk 4 ⟨5257, 5385, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_456 :
    b6p1d_00bbb_evBoxOk 4 ⟨5385, 5513, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_457 :
    b6p1d_00bbb_evBoxOk 4 ⟨5513, 5641, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_458 :
    b6p1d_00bbb_evBoxOk 4 ⟨5641, 5769, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_459 :
    b6p1d_00bbb_evBoxOk 4 ⟨5769, 5897, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_460 :
    b6p1d_00bbb_evBoxOk 4 ⟨11794, 12041, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_461 :
    b6p1d_00bbb_evBoxOk 4 ⟨12041, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6p1d_00bbb_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbb_m11 b6p1d_00bbb_m12 b6p1d_00bbb_m22
      b6p1d_00bbb_m11Col b6p1d_00bbb_m12Col b6p1d_00bbb_m22Col
      b6p1d_00bbb_hsI b6p1d_00bbb_hσI b6p1d_00bbb_heI
      4 48 1
      720 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbb_m11 b6p1d_00bbb_m12 b6p1d_00bbb_m22
      b6p1d_00bbb_m11Col b6p1d_00bbb_m12Col b6p1d_00bbb_m22Col
      b6p1d_00bbb_hsI b6p1d_00bbb_hσI b6p1d_00bbb_heI
      4 48 1
      5 1 (b6p1d_00bbb_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_59 <|
  hr
private theorem b6p1d_00bbb_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbb_m11 b6p1d_00bbb_m12 b6p1d_00bbb_m22
      b6p1d_00bbb_m11Col b6p1d_00bbb_m12Col b6p1d_00bbb_m22Col
      b6p1d_00bbb_hsI b6p1d_00bbb_hσI b6p1d_00bbb_heI
      4 48 1
      859 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbb_m11 b6p1d_00bbb_m12 b6p1d_00bbb_m22
      b6p1d_00bbb_m11Col b6p1d_00bbb_m12Col b6p1d_00bbb_m22Col
      b6p1d_00bbb_hsI b6p1d_00bbb_hσI b6p1d_00bbb_heI
      4 48 1
      720 128 (b6p1d_00bbb_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_119 <|
  hr
private theorem b6p1d_00bbb_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbb_m11 b6p1d_00bbb_m12 b6p1d_00bbb_m22
      b6p1d_00bbb_m11Col b6p1d_00bbb_m12Col b6p1d_00bbb_m22Col
      b6p1d_00bbb_hsI b6p1d_00bbb_hσI b6p1d_00bbb_heI
      4 48 1
      965 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbb_m11 b6p1d_00bbb_m12 b6p1d_00bbb_m22
      b6p1d_00bbb_m11Col b6p1d_00bbb_m12Col b6p1d_00bbb_m22Col
      b6p1d_00bbb_hsI b6p1d_00bbb_hσI b6p1d_00bbb_heI
      4 48 1
      859 128 (b6p1d_00bbb_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_179 <|
  hr
private theorem b6p1d_00bbb_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbb_m11 b6p1d_00bbb_m12 b6p1d_00bbb_m22
      b6p1d_00bbb_m11Col b6p1d_00bbb_m12Col b6p1d_00bbb_m22Col
      b6p1d_00bbb_hsI b6p1d_00bbb_hσI b6p1d_00bbb_heI
      4 48 1
      1053 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbb_m11 b6p1d_00bbb_m12 b6p1d_00bbb_m22
      b6p1d_00bbb_m11Col b6p1d_00bbb_m12Col b6p1d_00bbb_m22Col
      b6p1d_00bbb_hsI b6p1d_00bbb_hσI b6p1d_00bbb_heI
      4 48 1
      965 128 (b6p1d_00bbb_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_239 <|
  hr
private theorem b6p1d_00bbb_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbb_m11 b6p1d_00bbb_m12 b6p1d_00bbb_m22
      b6p1d_00bbb_m11Col b6p1d_00bbb_m12Col b6p1d_00bbb_m22Col
      b6p1d_00bbb_hsI b6p1d_00bbb_hσI b6p1d_00bbb_heI
      4 48 1
      1271 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbb_m11 b6p1d_00bbb_m12 b6p1d_00bbb_m22
      b6p1d_00bbb_m11Col b6p1d_00bbb_m12Col b6p1d_00bbb_m22Col
      b6p1d_00bbb_hsI b6p1d_00bbb_hσI b6p1d_00bbb_heI
      4 48 1
      1053 128 (b6p1d_00bbb_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_299 <|
  hr
private theorem b6p1d_00bbb_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbb_m11 b6p1d_00bbb_m12 b6p1d_00bbb_m22
      b6p1d_00bbb_m11Col b6p1d_00bbb_m12Col b6p1d_00bbb_m22Col
      b6p1d_00bbb_hsI b6p1d_00bbb_hσI b6p1d_00bbb_heI
      4 48 1
      1417 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbb_m11 b6p1d_00bbb_m12 b6p1d_00bbb_m22
      b6p1d_00bbb_m11Col b6p1d_00bbb_m12Col b6p1d_00bbb_m22Col
      b6p1d_00bbb_hsI b6p1d_00bbb_hσI b6p1d_00bbb_heI
      4 48 1
      1271 128 (b6p1d_00bbb_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_359 <|
  hr
private theorem b6p1d_00bbb_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbb_m11 b6p1d_00bbb_m12 b6p1d_00bbb_m22
      b6p1d_00bbb_m11Col b6p1d_00bbb_m12Col b6p1d_00bbb_m22Col
      b6p1d_00bbb_hsI b6p1d_00bbb_hσI b6p1d_00bbb_heI
      4 48 1
      2377 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbb_m11 b6p1d_00bbb_m12 b6p1d_00bbb_m22
      b6p1d_00bbb_m11Col b6p1d_00bbb_m12Col b6p1d_00bbb_m22Col
      b6p1d_00bbb_hsI b6p1d_00bbb_hσI b6p1d_00bbb_heI
      4 48 1
      1417 128 (b6p1d_00bbb_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_419 <|
  hr
private theorem b6p1d_00bbb_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbb_m11 b6p1d_00bbb_m12 b6p1d_00bbb_m22
      b6p1d_00bbb_m11Col b6p1d_00bbb_m12Col b6p1d_00bbb_m22Col
      b6p1d_00bbb_hsI b6p1d_00bbb_hσI b6p1d_00bbb_heI
      4 48 1
      2377 128 b6p1d_00bbb_ev4_boxes_c7 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6p1d_00bbb_ev4_461 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6p1d_00bbb_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6p1d_00bbb_m11 b6p1d_00bbb_m12 b6p1d_00bbb_m22
      b6p1d_00bbb_m11Col b6p1d_00bbb_m12Col b6p1d_00bbb_m22Col
      b6p1d_00bbb_hsI b6p1d_00bbb_hσI b6p1d_00bbb_heI
      4 48 1
      5 1 b6p1d_00bbb_ev4_boxes = true :=
  b6p1d_00bbb_ev4_ok_s0 <|
  b6p1d_00bbb_ev4_ok_s1 <|
  b6p1d_00bbb_ev4_ok_s2 <|
  b6p1d_00bbb_ev4_ok_s3 <|
  b6p1d_00bbb_ev4_ok_s4 <|
  b6p1d_00bbb_ev4_ok_s5 <|
  b6p1d_00bbb_ev4_ok_s6 <|
  b6p1d_00bbb_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
