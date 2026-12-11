/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Core

/-!
# Mixed Even Chunk 4 for `[0.5145,0.515]x[1.3695,1.37075]` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `sms2_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms2_00_ev8_0 :
    sms2_00_evBoxOk 8 ⟨576, 577, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_1 :
    sms2_00_evBoxOk 8 ⟨577, 579, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_2 :
    sms2_00_evBoxOk 8 ⟨579, 581, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_3 :
    sms2_00_evBoxOk 8 ⟨581, 583, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_4 :
    sms2_00_evBoxOk 8 ⟨583, 585, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_5 :
    sms2_00_evBoxOk 8 ⟨585, 587, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_6 :
    sms2_00_evBoxOk 8 ⟨587, 589, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_7 :
    sms2_00_evBoxOk 8 ⟨589, 591, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_8 :
    sms2_00_evBoxOk 8 ⟨591, 593, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_9 :
    sms2_00_evBoxOk 8 ⟨593, 594, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_10 :
    sms2_00_evBoxOk 8 ⟨594, 595, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_11 :
    sms2_00_evBoxOk 8 ⟨595, 596, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_12 :
    sms2_00_evBoxOk 8 ⟨596, 597, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_13 :
    sms2_00_evBoxOk 8 ⟨597, 598, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_14 :
    sms2_00_evBoxOk 8 ⟨598, 599, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_15 :
    sms2_00_evBoxOk 8 ⟨599, 600, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_16 :
    sms2_00_evBoxOk 8 ⟨600, 601, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_17 :
    sms2_00_evBoxOk 8 ⟨601, 602, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_18 :
    sms2_00_evBoxOk 8 ⟨602, 603, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_19 :
    sms2_00_evBoxOk 8 ⟨603, 604, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_20 :
    sms2_00_evBoxOk 8 ⟨604, 605, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_21 :
    sms2_00_evBoxOk 8 ⟨605, 606, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_22 :
    sms2_00_evBoxOk 8 ⟨606, 607, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_23 :
    sms2_00_evBoxOk 8 ⟨607, 608, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_24 :
    sms2_00_evBoxOk 8 ⟨304, 305, 32, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_25 :
    sms2_00_evBoxOk 8 ⟨305, 306, 32, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_26 :
    sms2_00_evBoxOk 8 ⟨306, 307, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_27 :
    sms2_00_evBoxOk 8 ⟨307, 308, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_28 :
    sms2_00_evBoxOk 8 ⟨308, 309, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_29 :
    sms2_00_evBoxOk 8 ⟨309, 310, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_30 :
    sms2_00_evBoxOk 8 ⟨310, 311, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_31 :
    sms2_00_evBoxOk 8 ⟨311, 312, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_32 :
    sms2_00_evBoxOk 8 ⟨312, 313, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_33 :
    sms2_00_evBoxOk 8 ⟨313, 314, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_34 :
    sms2_00_evBoxOk 8 ⟨314, 315, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_35 :
    sms2_00_evBoxOk 8 ⟨315, 316, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_36 :
    sms2_00_evBoxOk 8 ⟨316, 317, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_37 :
    sms2_00_evBoxOk 8 ⟨317, 318, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_38 :
    sms2_00_evBoxOk 8 ⟨318, 319, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_39 :
    sms2_00_evBoxOk 8 ⟨319, 320, 32, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_40 :
    sms2_00_evBoxOk 8 ⟨320, 321, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_41 :
    sms2_00_evBoxOk 8 ⟨321, 322, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_42 :
    sms2_00_evBoxOk 8 ⟨322, 323, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_43 :
    sms2_00_evBoxOk 8 ⟨323, 324, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_44 :
    sms2_00_evBoxOk 8 ⟨324, 325, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_45 :
    sms2_00_evBoxOk 8 ⟨325, 326, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_46 :
    sms2_00_evBoxOk 8 ⟨326, 327, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_47 :
    sms2_00_evBoxOk 8 ⟨327, 328, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_48 :
    sms2_00_evBoxOk 8 ⟨328, 329, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_49 :
    sms2_00_evBoxOk 8 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_50 :
    sms2_00_evBoxOk 8 ⟨330, 331, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_51 :
    sms2_00_evBoxOk 8 ⟨331, 332, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_52 :
    sms2_00_evBoxOk 8 ⟨664, 665, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_53 :
    sms2_00_evBoxOk 8 ⟨665, 666, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_54 :
    sms2_00_evBoxOk 8 ⟨666, 667, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_55 :
    sms2_00_evBoxOk 8 ⟨667, 668, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_56 :
    sms2_00_evBoxOk 8 ⟨668, 669, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_57 :
    sms2_00_evBoxOk 8 ⟨669, 670, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_58 :
    sms2_00_evBoxOk 8 ⟨670, 671, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_59 :
    sms2_00_evBoxOk 8 ⟨671, 672, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_60 :
    sms2_00_evBoxOk 8 ⟨672, 673, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_61 :
    sms2_00_evBoxOk 8 ⟨673, 674, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_62 :
    sms2_00_evBoxOk 8 ⟨674, 675, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_63 :
    sms2_00_evBoxOk 8 ⟨675, 676, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_64 :
    sms2_00_evBoxOk 8 ⟨676, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_65 :
    sms2_00_evBoxOk 8 ⟨677, 678, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_66 :
    sms2_00_evBoxOk 8 ⟨678, 679, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_67 :
    sms2_00_evBoxOk 8 ⟨679, 680, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_68 :
    sms2_00_evBoxOk 8 ⟨680, 681, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_69 :
    sms2_00_evBoxOk 8 ⟨681, 682, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_70 :
    sms2_00_evBoxOk 8 ⟨682, 683, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_71 :
    sms2_00_evBoxOk 8 ⟨683, 684, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_72 :
    sms2_00_evBoxOk 8 ⟨684, 685, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_73 :
    sms2_00_evBoxOk 8 ⟨685, 686, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_74 :
    sms2_00_evBoxOk 8 ⟨686, 687, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_75 :
    sms2_00_evBoxOk 8 ⟨687, 689, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_76 :
    sms2_00_evBoxOk 8 ⟨689, 691, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_77 :
    sms2_00_evBoxOk 8 ⟨691, 693, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_78 :
    sms2_00_evBoxOk 8 ⟨693, 695, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_79 :
    sms2_00_evBoxOk 8 ⟨695, 697, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_80 :
    sms2_00_evBoxOk 8 ⟨697, 699, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_81 :
    sms2_00_evBoxOk 8 ⟨699, 701, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_82 :
    sms2_00_evBoxOk 8 ⟨701, 703, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_83 :
    sms2_00_evBoxOk 8 ⟨703, 705, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_84 :
    sms2_00_evBoxOk 8 ⟨705, 707, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_85 :
    sms2_00_evBoxOk 8 ⟨707, 709, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_86 :
    sms2_00_evBoxOk 8 ⟨709, 711, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_87 :
    sms2_00_evBoxOk 8 ⟨711, 713, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_88 :
    sms2_00_evBoxOk 8 ⟨713, 715, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_89 :
    sms2_00_evBoxOk 8 ⟨715, 719, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_90 :
    sms2_00_evBoxOk 8 ⟨719, 723, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_91 :
    sms2_00_evBoxOk 8 ⟨723, 727, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_92 :
    sms2_00_evBoxOk 8 ⟨727, 731, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_93 :
    sms2_00_evBoxOk 8 ⟨731, 735, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_94 :
    sms2_00_evBoxOk 8 ⟨735, 739, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_95 :
    sms2_00_evBoxOk 8 ⟨739, 743, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_96 :
    sms2_00_evBoxOk 8 ⟨743, 747, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_97 :
    sms2_00_evBoxOk 8 ⟨747, 751, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_98 :
    sms2_00_evBoxOk 8 ⟨751, 755, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_99 :
    sms2_00_evBoxOk 8 ⟨755, 759, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_100 :
    sms2_00_evBoxOk 8 ⟨759, 763, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_101 :
    sms2_00_evBoxOk 8 ⟨763, 767, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_102 :
    sms2_00_evBoxOk 8 ⟨767, 771, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_103 :
    sms2_00_evBoxOk 8 ⟨771, 775, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_104 :
    sms2_00_evBoxOk 8 ⟨775, 779, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_105 :
    sms2_00_evBoxOk 8 ⟨779, 783, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_106 :
    sms2_00_evBoxOk 8 ⟨783, 787, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_107 :
    sms2_00_evBoxOk 8 ⟨787, 791, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_108 :
    sms2_00_evBoxOk 8 ⟨791, 795, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_109 :
    sms2_00_evBoxOk 8 ⟨795, 803, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_110 :
    sms2_00_evBoxOk 8 ⟨803, 811, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_111 :
    sms2_00_evBoxOk 8 ⟨811, 819, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_112 :
    sms2_00_evBoxOk 8 ⟨819, 827, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_113 :
    sms2_00_evBoxOk 8 ⟨827, 835, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_114 :
    sms2_00_evBoxOk 8 ⟨835, 843, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_115 :
    sms2_00_evBoxOk 8 ⟨843, 851, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_116 :
    sms2_00_evBoxOk 8 ⟨851, 859, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_117 :
    sms2_00_evBoxOk 8 ⟨859, 867, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_118 :
    sms2_00_evBoxOk 8 ⟨867, 875, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_119 :
    sms2_00_evBoxOk 8 ⟨875, 883, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_120 :
    sms2_00_evBoxOk 8 ⟨883, 891, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_121 :
    sms2_00_evBoxOk 8 ⟨891, 899, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_122 :
    sms2_00_evBoxOk 8 ⟨899, 907, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_123 :
    sms2_00_evBoxOk 8 ⟨907, 915, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_124 :
    sms2_00_evBoxOk 8 ⟨915, 923, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_125 :
    sms2_00_evBoxOk 8 ⟨923, 931, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_126 :
    sms2_00_evBoxOk 8 ⟨931, 939, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_127 :
    sms2_00_evBoxOk 8 ⟨939, 947, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_128 :
    sms2_00_evBoxOk 8 ⟨947, 955, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_129 :
    sms2_00_evBoxOk 8 ⟨955, 963, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_130 :
    sms2_00_evBoxOk 8 ⟨963, 971, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_131 :
    sms2_00_evBoxOk 8 ⟨971, 979, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_132 :
    sms2_00_evBoxOk 8 ⟨979, 987, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_133 :
    sms2_00_evBoxOk 8 ⟨987, 995, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_134 :
    sms2_00_evBoxOk 8 ⟨995, 1003, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_135 :
    sms2_00_evBoxOk 8 ⟨1003, 1011, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_136 :
    sms2_00_evBoxOk 8 ⟨1011, 1019, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_137 :
    sms2_00_evBoxOk 8 ⟨1019, 1027, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_138 :
    sms2_00_evBoxOk 8 ⟨1027, 1035, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_139 :
    sms2_00_evBoxOk 8 ⟨1035, 1043, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_140 :
    sms2_00_evBoxOk 8 ⟨1043, 1051, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_141 :
    sms2_00_evBoxOk 8 ⟨1051, 1059, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_142 :
    sms2_00_evBoxOk 8 ⟨1059, 1067, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_143 :
    sms2_00_evBoxOk 8 ⟨1067, 1075, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_144 :
    sms2_00_evBoxOk 8 ⟨1075, 1083, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_145 :
    sms2_00_evBoxOk 8 ⟨1083, 1091, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_146 :
    sms2_00_evBoxOk 8 ⟨1091, 1099, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_147 :
    sms2_00_evBoxOk 8 ⟨1099, 1107, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_148 :
    sms2_00_evBoxOk 8 ⟨1107, 1115, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_149 :
    sms2_00_evBoxOk 8 ⟨1115, 1123, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_150 :
    sms2_00_evBoxOk 8 ⟨1123, 1131, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_151 :
    sms2_00_evBoxOk 8 ⟨1131, 1139, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_152 :
    sms2_00_evBoxOk 8 ⟨1139, 1155, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_153 :
    sms2_00_evBoxOk 8 ⟨1155, 1171, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_154 :
    sms2_00_evBoxOk 8 ⟨1171, 1187, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_155 :
    sms2_00_evBoxOk 8 ⟨1187, 1203, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_156 :
    sms2_00_evBoxOk 8 ⟨1203, 1219, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_157 :
    sms2_00_evBoxOk 8 ⟨1219, 1235, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_158 :
    sms2_00_evBoxOk 8 ⟨1235, 1251, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_159 :
    sms2_00_evBoxOk 8 ⟨1251, 1267, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_160 :
    sms2_00_evBoxOk 8 ⟨1267, 1283, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_161 :
    sms2_00_evBoxOk 8 ⟨1283, 1299, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_162 :
    sms2_00_evBoxOk 8 ⟨1299, 1315, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_163 :
    sms2_00_evBoxOk 8 ⟨1315, 1331, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_164 :
    sms2_00_evBoxOk 8 ⟨1331, 1347, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_165 :
    sms2_00_evBoxOk 8 ⟨1347, 1363, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_166 :
    sms2_00_evBoxOk 8 ⟨1363, 1379, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_167 :
    sms2_00_evBoxOk 8 ⟨1379, 1395, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_168 :
    sms2_00_evBoxOk 8 ⟨1395, 1411, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_169 :
    sms2_00_evBoxOk 8 ⟨1411, 1427, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_170 :
    sms2_00_evBoxOk 8 ⟨1427, 1443, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_171 :
    sms2_00_evBoxOk 8 ⟨1443, 1459, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_172 :
    sms2_00_evBoxOk 8 ⟨1459, 1475, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_173 :
    sms2_00_evBoxOk 8 ⟨1475, 1507, 64, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_174 :
    sms2_00_evBoxOk 8 ⟨1507, 1539, 64, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_175 :
    sms2_00_evBoxOk 8 ⟨1539, 1571, 64, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_176 :
    sms2_00_evBoxOk 8 ⟨1571, 1603, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_177 :
    sms2_00_evBoxOk 8 ⟨1603, 1635, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_178 :
    sms2_00_evBoxOk 8 ⟨1635, 1667, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_179 :
    sms2_00_evBoxOk 8 ⟨1667, 1699, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_180 :
    sms2_00_evBoxOk 8 ⟨1699, 1731, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_181 :
    sms2_00_evBoxOk 8 ⟨1731, 1763, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_182 :
    sms2_00_evBoxOk 8 ⟨1763, 1795, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_183 :
    sms2_00_evBoxOk 8 ⟨1795, 1827, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_184 :
    sms2_00_evBoxOk 8 ⟨1827, 1859, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_185 :
    sms2_00_evBoxOk 8 ⟨1859, 1891, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_186 :
    sms2_00_evBoxOk 8 ⟨1891, 1923, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_187 :
    sms2_00_evBoxOk 8 ⟨1923, 1955, 64, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_188 :
    sms2_00_evBoxOk 8 ⟨1955, 1987, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_189 :
    sms2_00_evBoxOk 8 ⟨1987, 2019, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_190 :
    sms2_00_evBoxOk 8 ⟨2019, 2051, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_191 :
    sms2_00_evBoxOk 8 ⟨2051, 2083, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_192 :
    sms2_00_evBoxOk 8 ⟨2083, 2147, 64, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_193 :
    sms2_00_evBoxOk 8 ⟨2147, 2211, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_194 :
    sms2_00_evBoxOk 8 ⟨2211, 2275, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_195 :
    sms2_00_evBoxOk 8 ⟨2275, 2339, 64, 7, 5, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_196 :
    sms2_00_evBoxOk 8 ⟨2339, 2403, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_197 :
    sms2_00_evBoxOk 8 ⟨2403, 2467, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_198 :
    sms2_00_evBoxOk 8 ⟨2467, 2531, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_199 :
    sms2_00_evBoxOk 8 ⟨2531, 2595, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_200 :
    sms2_00_evBoxOk 8 ⟨2595, 2659, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_201 :
    sms2_00_evBoxOk 8 ⟨2659, 2723, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_202 :
    sms2_00_evBoxOk 8 ⟨2723, 2787, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_203 :
    sms2_00_evBoxOk 8 ⟨2787, 2851, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_204 :
    sms2_00_evBoxOk 8 ⟨2851, 2915, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_205 :
    sms2_00_evBoxOk 8 ⟨2915, 2979, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_206 :
    sms2_00_evBoxOk 8 ⟨2979, 3072, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev8_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      8 48 1
      672 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      8 48 1
      9 1 (sms2_00_ev8_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_59 <|
  hr
private theorem sms2_00_ev8_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      8 48 1
      883 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      8 48 1
      672 64 (sms2_00_ev8_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_119 <|
  hr
private theorem sms2_00_ev8_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      8 48 1
      1699 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      8 48 1
      883 64 (sms2_00_ev8_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_179 <|
  hr
private theorem sms2_00_ev8_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      8 48 1
      1699 64 sms2_00_ev8_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev8_206 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem sms2_00_ev8_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      8 48 1
      9 1 sms2_00_ev8_boxes = true :=
  sms2_00_ev8_ok_s0 <|
  sms2_00_ev8_ok_s1 <|
  sms2_00_ev8_ok_s2 <|
  sms2_00_ev8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
