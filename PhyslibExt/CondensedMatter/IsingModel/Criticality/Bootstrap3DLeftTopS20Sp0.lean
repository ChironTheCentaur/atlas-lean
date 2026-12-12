/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS20Core

/-!
# Single Spin Chunk 0 for `[0.5030, 0.5035] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS20` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS20_sp2_0 :
    ltS20_boxOk 2 ⟨384, 385, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_1 :
    ltS20_boxOk 2 ⟨385, 387, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_2 :
    ltS20_boxOk 2 ⟨387, 389, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_3 :
    ltS20_boxOk 2 ⟨389, 393, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_4 :
    ltS20_boxOk 2 ⟨393, 397, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_5 :
    ltS20_boxOk 2 ⟨397, 401, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_6 :
    ltS20_boxOk 2 ⟨401, 405, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_7 :
    ltS20_boxOk 2 ⟨405, 409, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_8 :
    ltS20_boxOk 2 ⟨409, 413, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_9 :
    ltS20_boxOk 2 ⟨413, 417, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_10 :
    ltS20_boxOk 2 ⟨417, 421, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_11 :
    ltS20_boxOk 2 ⟨421, 425, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_12 :
    ltS20_boxOk 2 ⟨425, 429, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_13 :
    ltS20_boxOk 2 ⟨429, 437, 128, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_14 :
    ltS20_boxOk 2 ⟨437, 445, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_15 :
    ltS20_boxOk 2 ⟨445, 453, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_16 :
    ltS20_boxOk 2 ⟨453, 461, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_17 :
    ltS20_boxOk 2 ⟨461, 469, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_18 :
    ltS20_boxOk 2 ⟨469, 477, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_19 :
    ltS20_boxOk 2 ⟨477, 485, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_20 :
    ltS20_boxOk 2 ⟨485, 493, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_21 :
    ltS20_boxOk 2 ⟨493, 501, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_22 :
    ltS20_boxOk 2 ⟨501, 509, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_23 :
    ltS20_boxOk 2 ⟨509, 517, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_24 :
    ltS20_boxOk 2 ⟨517, 525, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_25 :
    ltS20_boxOk 2 ⟨525, 533, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_26 :
    ltS20_boxOk 2 ⟨533, 541, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_27 :
    ltS20_boxOk 2 ⟨541, 549, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_28 :
    ltS20_boxOk 2 ⟨549, 557, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_29 :
    ltS20_boxOk 2 ⟨557, 565, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_30 :
    ltS20_boxOk 2 ⟨565, 573, 128, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_31 :
    ltS20_boxOk 2 ⟨573, 577, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_32 :
    ltS20_boxOk 2 ⟨577, 581, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_33 :
    ltS20_boxOk 2 ⟨581, 585, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_34 :
    ltS20_boxOk 2 ⟨585, 589, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_35 :
    ltS20_boxOk 2 ⟨589, 593, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_36 :
    ltS20_boxOk 2 ⟨593, 597, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_37 :
    ltS20_boxOk 2 ⟨597, 601, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_38 :
    ltS20_boxOk 2 ⟨601, 605, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_39 :
    ltS20_boxOk 2 ⟨605, 609, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_40 :
    ltS20_boxOk 2 ⟨609, 613, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_41 :
    ltS20_boxOk 2 ⟨613, 617, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_42 :
    ltS20_boxOk 2 ⟨617, 621, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_43 :
    ltS20_boxOk 2 ⟨621, 625, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_44 :
    ltS20_boxOk 2 ⟨625, 629, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_45 :
    ltS20_boxOk 2 ⟨629, 633, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_46 :
    ltS20_boxOk 2 ⟨633, 637, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_47 :
    ltS20_boxOk 2 ⟨637, 641, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_48 :
    ltS20_boxOk 2 ⟨641, 645, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_49 :
    ltS20_boxOk 2 ⟨645, 649, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_50 :
    ltS20_boxOk 2 ⟨649, 653, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_51 :
    ltS20_boxOk 2 ⟨653, 657, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_52 :
    ltS20_boxOk 2 ⟨657, 661, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_53 :
    ltS20_boxOk 2 ⟨661, 665, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_54 :
    ltS20_boxOk 2 ⟨665, 669, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_55 :
    ltS20_boxOk 2 ⟨669, 673, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_56 :
    ltS20_boxOk 2 ⟨673, 677, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_57 :
    ltS20_boxOk 2 ⟨677, 681, 128, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_58 :
    ltS20_boxOk 2 ⟨681, 683, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_59 :
    ltS20_boxOk 2 ⟨683, 685, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_60 :
    ltS20_boxOk 2 ⟨685, 687, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_61 :
    ltS20_boxOk 2 ⟨687, 689, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_62 :
    ltS20_boxOk 2 ⟨689, 691, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_63 :
    ltS20_boxOk 2 ⟨691, 693, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_64 :
    ltS20_boxOk 2 ⟨693, 695, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_65 :
    ltS20_boxOk 2 ⟨695, 697, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_66 :
    ltS20_boxOk 2 ⟨697, 699, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_67 :
    ltS20_boxOk 2 ⟨699, 701, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_68 :
    ltS20_boxOk 2 ⟨701, 703, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_69 :
    ltS20_boxOk 2 ⟨703, 705, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_70 :
    ltS20_boxOk 2 ⟨705, 707, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_71 :
    ltS20_boxOk 2 ⟨707, 709, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_72 :
    ltS20_boxOk 2 ⟨709, 711, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_73 :
    ltS20_boxOk 2 ⟨711, 713, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_74 :
    ltS20_boxOk 2 ⟨713, 715, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_75 :
    ltS20_boxOk 2 ⟨715, 717, 128, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_76 :
    ltS20_boxOk 2 ⟨717, 719, 128, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_77 :
    ltS20_boxOk 2 ⟨719, 721, 128, 26, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_78 :
    ltS20_boxOk 2 ⟨721, 722, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_79 :
    ltS20_boxOk 2 ⟨722, 723, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_80 :
    ltS20_boxOk 2 ⟨723, 724, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_81 :
    ltS20_boxOk 2 ⟨724, 725, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_82 :
    ltS20_boxOk 2 ⟨725, 726, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_83 :
    ltS20_boxOk 2 ⟨726, 727, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_84 :
    ltS20_boxOk 2 ⟨727, 728, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_85 :
    ltS20_boxOk 2 ⟨728, 729, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_86 :
    ltS20_boxOk 2 ⟨729, 730, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_87 :
    ltS20_boxOk 2 ⟨730, 731, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_88 :
    ltS20_boxOk 2 ⟨731, 732, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_89 :
    ltS20_boxOk 2 ⟨732, 733, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_90 :
    ltS20_boxOk 2 ⟨733, 734, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_91 :
    ltS20_boxOk 2 ⟨734, 735, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_92 :
    ltS20_boxOk 2 ⟨735, 736, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_93 :
    ltS20_boxOk 2 ⟨736, 737, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_94 :
    ltS20_boxOk 2 ⟨737, 738, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_95 :
    ltS20_boxOk 2 ⟨738, 739, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_96 :
    ltS20_boxOk 2 ⟨739, 740, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_97 :
    ltS20_boxOk 2 ⟨740, 741, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_98 :
    ltS20_boxOk 2 ⟨741, 742, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_99 :
    ltS20_boxOk 2 ⟨742, 743, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_100 :
    ltS20_boxOk 2 ⟨743, 744, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_101 :
    ltS20_boxOk 2 ⟨744, 745, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_102 :
    ltS20_boxOk 2 ⟨745, 747, 128, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_103 :
    ltS20_boxOk 2 ⟨747, 749, 128, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_104 :
    ltS20_boxOk 2 ⟨749, 751, 128, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_105 :
    ltS20_boxOk 2 ⟨751, 753, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_106 :
    ltS20_boxOk 2 ⟨753, 755, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_107 :
    ltS20_boxOk 2 ⟨755, 757, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_108 :
    ltS20_boxOk 2 ⟨757, 759, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_109 :
    ltS20_boxOk 2 ⟨759, 761, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_110 :
    ltS20_boxOk 2 ⟨761, 763, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_111 :
    ltS20_boxOk 2 ⟨763, 765, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_112 :
    ltS20_boxOk 2 ⟨765, 767, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_113 :
    ltS20_boxOk 2 ⟨767, 769, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_114 :
    ltS20_boxOk 2 ⟨769, 771, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_115 :
    ltS20_boxOk 2 ⟨771, 773, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_116 :
    ltS20_boxOk 2 ⟨773, 775, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_117 :
    ltS20_boxOk 2 ⟨775, 777, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_118 :
    ltS20_boxOk 2 ⟨777, 779, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_119 :
    ltS20_boxOk 2 ⟨779, 781, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_120 :
    ltS20_boxOk 2 ⟨781, 783, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_121 :
    ltS20_boxOk 2 ⟨783, 785, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_122 :
    ltS20_boxOk 2 ⟨785, 787, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_123 :
    ltS20_boxOk 2 ⟨787, 789, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_124 :
    ltS20_boxOk 2 ⟨789, 793, 128, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_125 :
    ltS20_boxOk 2 ⟨793, 797, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_126 :
    ltS20_boxOk 2 ⟨797, 801, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_127 :
    ltS20_boxOk 2 ⟨801, 805, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_128 :
    ltS20_boxOk 2 ⟨805, 809, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_129 :
    ltS20_boxOk 2 ⟨809, 813, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_130 :
    ltS20_boxOk 2 ⟨813, 817, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_131 :
    ltS20_boxOk 2 ⟨817, 821, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_132 :
    ltS20_boxOk 2 ⟨821, 825, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_133 :
    ltS20_boxOk 2 ⟨825, 829, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_134 :
    ltS20_boxOk 2 ⟨829, 833, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_135 :
    ltS20_boxOk 2 ⟨833, 837, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_136 :
    ltS20_boxOk 2 ⟨837, 841, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_137 :
    ltS20_boxOk 2 ⟨841, 845, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_138 :
    ltS20_boxOk 2 ⟨845, 849, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_139 :
    ltS20_boxOk 2 ⟨849, 853, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_140 :
    ltS20_boxOk 2 ⟨853, 857, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_141 :
    ltS20_boxOk 2 ⟨857, 861, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_142 :
    ltS20_boxOk 2 ⟨861, 865, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_143 :
    ltS20_boxOk 2 ⟨865, 869, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_144 :
    ltS20_boxOk 2 ⟨869, 873, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_145 :
    ltS20_boxOk 2 ⟨873, 877, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_146 :
    ltS20_boxOk 2 ⟨877, 881, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_147 :
    ltS20_boxOk 2 ⟨881, 885, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_148 :
    ltS20_boxOk 2 ⟨885, 889, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_149 :
    ltS20_boxOk 2 ⟨889, 893, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_150 :
    ltS20_boxOk 2 ⟨893, 897, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_151 :
    ltS20_boxOk 2 ⟨897, 901, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_152 :
    ltS20_boxOk 2 ⟨901, 905, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_153 :
    ltS20_boxOk 2 ⟨905, 909, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_154 :
    ltS20_boxOk 2 ⟨909, 913, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_155 :
    ltS20_boxOk 2 ⟨913, 917, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_156 :
    ltS20_boxOk 2 ⟨917, 921, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_157 :
    ltS20_boxOk 2 ⟨921, 925, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_158 :
    ltS20_boxOk 2 ⟨925, 929, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_159 :
    ltS20_boxOk 2 ⟨929, 933, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_160 :
    ltS20_boxOk 2 ⟨933, 937, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_161 :
    ltS20_boxOk 2 ⟨937, 941, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_162 :
    ltS20_boxOk 2 ⟨941, 949, 128, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_163 :
    ltS20_boxOk 2 ⟨949, 957, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_164 :
    ltS20_boxOk 2 ⟨957, 965, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_165 :
    ltS20_boxOk 2 ⟨965, 973, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_166 :
    ltS20_boxOk 2 ⟨973, 981, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_167 :
    ltS20_boxOk 2 ⟨981, 989, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_168 :
    ltS20_boxOk 2 ⟨989, 997, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_169 :
    ltS20_boxOk 2 ⟨997, 1005, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_170 :
    ltS20_boxOk 2 ⟨1005, 1013, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_171 :
    ltS20_boxOk 2 ⟨1013, 1021, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_172 :
    ltS20_boxOk 2 ⟨1021, 1029, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_173 :
    ltS20_boxOk 2 ⟨1029, 1037, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_174 :
    ltS20_boxOk 2 ⟨1037, 1045, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_175 :
    ltS20_boxOk 2 ⟨1045, 1053, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_176 :
    ltS20_boxOk 2 ⟨1053, 1061, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_177 :
    ltS20_boxOk 2 ⟨1061, 1069, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_178 :
    ltS20_boxOk 2 ⟨1069, 1077, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_179 :
    ltS20_boxOk 2 ⟨1077, 1085, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_180 :
    ltS20_boxOk 2 ⟨1085, 1093, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_181 :
    ltS20_boxOk 2 ⟨1093, 1101, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_182 :
    ltS20_boxOk 2 ⟨1101, 1109, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_183 :
    ltS20_boxOk 2 ⟨1109, 1117, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_184 :
    ltS20_boxOk 2 ⟨1117, 1125, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_185 :
    ltS20_boxOk 2 ⟨1125, 1133, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_186 :
    ltS20_boxOk 2 ⟨1133, 1141, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_187 :
    ltS20_boxOk 2 ⟨1141, 1149, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_188 :
    ltS20_boxOk 2 ⟨1149, 1157, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_189 :
    ltS20_boxOk 2 ⟨1157, 1165, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_190 :
    ltS20_boxOk 2 ⟨1165, 1173, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_191 :
    ltS20_boxOk 2 ⟨1173, 1181, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_192 :
    ltS20_boxOk 2 ⟨1181, 1189, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_193 :
    ltS20_boxOk 2 ⟨1189, 1197, 128, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_194 :
    ltS20_boxOk 2 ⟨1197, 1201, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_195 :
    ltS20_boxOk 2 ⟨1201, 1205, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_196 :
    ltS20_boxOk 2 ⟨1205, 1209, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_197 :
    ltS20_boxOk 2 ⟨1209, 1213, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_198 :
    ltS20_boxOk 2 ⟨1213, 1217, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_199 :
    ltS20_boxOk 2 ⟨1217, 1221, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_200 :
    ltS20_boxOk 2 ⟨1221, 1225, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_201 :
    ltS20_boxOk 2 ⟨1225, 1229, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_202 :
    ltS20_boxOk 2 ⟨1229, 1233, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_203 :
    ltS20_boxOk 2 ⟨1233, 1237, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_204 :
    ltS20_boxOk 2 ⟨1237, 1241, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_205 :
    ltS20_boxOk 2 ⟨1241, 1245, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_206 :
    ltS20_boxOk 2 ⟨1245, 1249, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_207 :
    ltS20_boxOk 2 ⟨1249, 1253, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_208 :
    ltS20_boxOk 2 ⟨1253, 1257, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_209 :
    ltS20_boxOk 2 ⟨1257, 1261, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_210 :
    ltS20_boxOk 2 ⟨1261, 1265, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_211 :
    ltS20_boxOk 2 ⟨1265, 1269, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_212 :
    ltS20_boxOk 2 ⟨1269, 1273, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_213 :
    ltS20_boxOk 2 ⟨1273, 1277, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_214 :
    ltS20_boxOk 2 ⟨1277, 1281, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_215 :
    ltS20_boxOk 2 ⟨1281, 1285, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_216 :
    ltS20_boxOk 2 ⟨1285, 1289, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_217 :
    ltS20_boxOk 2 ⟨1289, 1293, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_218 :
    ltS20_boxOk 2 ⟨1293, 1297, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_219 :
    ltS20_boxOk 2 ⟨1297, 1301, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_220 :
    ltS20_boxOk 2 ⟨1301, 1305, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_221 :
    ltS20_boxOk 2 ⟨1305, 1309, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_222 :
    ltS20_boxOk 2 ⟨1309, 1313, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_223 :
    ltS20_boxOk 2 ⟨1313, 1317, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_224 :
    ltS20_boxOk 2 ⟨1317, 1321, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_225 :
    ltS20_boxOk 2 ⟨1321, 1325, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_226 :
    ltS20_boxOk 2 ⟨1325, 1329, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_227 :
    ltS20_boxOk 2 ⟨1329, 1333, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_228 :
    ltS20_boxOk 2 ⟨1333, 1337, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_229 :
    ltS20_boxOk 2 ⟨1337, 1341, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_230 :
    ltS20_boxOk 2 ⟨1341, 1345, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_231 :
    ltS20_boxOk 2 ⟨1345, 1349, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_232 :
    ltS20_boxOk 2 ⟨1349, 1353, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_233 :
    ltS20_boxOk 2 ⟨1353, 1357, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_234 :
    ltS20_boxOk 2 ⟨1357, 1361, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_235 :
    ltS20_boxOk 2 ⟨1361, 1365, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_236 :
    ltS20_boxOk 2 ⟨1365, 1369, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_237 :
    ltS20_boxOk 2 ⟨1369, 1373, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_238 :
    ltS20_boxOk 2 ⟨1373, 1377, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_239 :
    ltS20_boxOk 2 ⟨1377, 1381, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_240 :
    ltS20_boxOk 2 ⟨1381, 1385, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_241 :
    ltS20_boxOk 2 ⟨1385, 1389, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_242 :
    ltS20_boxOk 2 ⟨1389, 1393, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_243 :
    ltS20_boxOk 2 ⟨1393, 1397, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_244 :
    ltS20_boxOk 2 ⟨1397, 1401, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_245 :
    ltS20_boxOk 2 ⟨1401, 1405, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_246 :
    ltS20_boxOk 2 ⟨1405, 1409, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_247 :
    ltS20_boxOk 2 ⟨1409, 1413, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_248 :
    ltS20_boxOk 2 ⟨1413, 1417, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_249 :
    ltS20_boxOk 2 ⟨1417, 1421, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_250 :
    ltS20_boxOk 2 ⟨1421, 1425, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_251 :
    ltS20_boxOk 2 ⟨1425, 1429, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_252 :
    ltS20_boxOk 2 ⟨1429, 1433, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_253 :
    ltS20_boxOk 2 ⟨1433, 1437, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_254 :
    ltS20_boxOk 2 ⟨1437, 1441, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_255 :
    ltS20_boxOk 2 ⟨1441, 1445, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_256 :
    ltS20_boxOk 2 ⟨1445, 1449, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_257 :
    ltS20_boxOk 2 ⟨1449, 1453, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_258 :
    ltS20_boxOk 2 ⟨1453, 1457, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_259 :
    ltS20_boxOk 2 ⟨1457, 1461, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_260 :
    ltS20_boxOk 2 ⟨1461, 1465, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_261 :
    ltS20_boxOk 2 ⟨1465, 1469, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_262 :
    ltS20_boxOk 2 ⟨1469, 1473, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_263 :
    ltS20_boxOk 2 ⟨1473, 1477, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_264 :
    ltS20_boxOk 2 ⟨1477, 1485, 128, 23, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_265 :
    ltS20_boxOk 2 ⟨1485, 1493, 128, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_266 :
    ltS20_boxOk 2 ⟨1493, 1501, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_267 :
    ltS20_boxOk 2 ⟨1501, 1509, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_268 :
    ltS20_boxOk 2 ⟨1509, 1517, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_269 :
    ltS20_boxOk 2 ⟨1517, 1525, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_270 :
    ltS20_boxOk 2 ⟨1525, 1533, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_271 :
    ltS20_boxOk 2 ⟨1533, 1541, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_272 :
    ltS20_boxOk 2 ⟨1541, 1549, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_273 :
    ltS20_boxOk 2 ⟨1549, 1557, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_274 :
    ltS20_boxOk 2 ⟨1557, 1565, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_275 :
    ltS20_boxOk 2 ⟨1565, 1573, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_276 :
    ltS20_boxOk 2 ⟨1573, 1581, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_277 :
    ltS20_boxOk 2 ⟨1581, 1589, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_278 :
    ltS20_boxOk 2 ⟨1589, 1597, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_279 :
    ltS20_boxOk 2 ⟨1597, 1605, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_280 :
    ltS20_boxOk 2 ⟨1605, 1613, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_281 :
    ltS20_boxOk 2 ⟨1613, 1621, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_282 :
    ltS20_boxOk 2 ⟨1621, 1629, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_283 :
    ltS20_boxOk 2 ⟨1629, 1637, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_284 :
    ltS20_boxOk 2 ⟨1637, 1645, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_285 :
    ltS20_boxOk 2 ⟨1645, 1653, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_286 :
    ltS20_boxOk 2 ⟨1653, 1661, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_287 :
    ltS20_boxOk 2 ⟨1661, 1669, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_288 :
    ltS20_boxOk 2 ⟨1669, 1685, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_289 :
    ltS20_boxOk 2 ⟨1685, 1701, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_290 :
    ltS20_boxOk 2 ⟨1701, 1717, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_291 :
    ltS20_boxOk 2 ⟨1717, 1733, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_292 :
    ltS20_boxOk 2 ⟨1733, 1749, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_293 :
    ltS20_boxOk 2 ⟨1749, 1765, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_294 :
    ltS20_boxOk 2 ⟨1765, 1781, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_295 :
    ltS20_boxOk 2 ⟨1781, 1797, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_296 :
    ltS20_boxOk 2 ⟨1797, 1813, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_297 :
    ltS20_boxOk 2 ⟨1813, 1829, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_298 :
    ltS20_boxOk 2 ⟨1829, 1845, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_299 :
    ltS20_boxOk 2 ⟨1845, 1861, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_300 :
    ltS20_boxOk 2 ⟨1861, 1877, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_301 :
    ltS20_boxOk 2 ⟨1877, 1893, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_302 :
    ltS20_boxOk 2 ⟨1893, 1909, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_303 :
    ltS20_boxOk 2 ⟨1909, 1925, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_304 :
    ltS20_boxOk 2 ⟨1925, 1941, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_305 :
    ltS20_boxOk 2 ⟨1941, 1957, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_306 :
    ltS20_boxOk 2 ⟨1957, 1973, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_307 :
    ltS20_boxOk 2 ⟨1973, 1989, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_308 :
    ltS20_boxOk 2 ⟨1989, 2005, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_309 :
    ltS20_boxOk 2 ⟨2005, 2021, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_310 :
    ltS20_boxOk 2 ⟨2021, 2037, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_311 :
    ltS20_boxOk 2 ⟨2037, 2069, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_312 :
    ltS20_boxOk 2 ⟨2069, 2101, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_313 :
    ltS20_boxOk 2 ⟨2101, 2133, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_314 :
    ltS20_boxOk 2 ⟨2133, 2165, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_315 :
    ltS20_boxOk 2 ⟨2165, 2197, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_316 :
    ltS20_boxOk 2 ⟨2197, 2229, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_317 :
    ltS20_boxOk 2 ⟨2229, 2261, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_318 :
    ltS20_boxOk 2 ⟨2261, 2293, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_319 :
    ltS20_boxOk 2 ⟨2293, 2325, 128, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_320 :
    ltS20_boxOk 2 ⟨2325, 2357, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_321 :
    ltS20_boxOk 2 ⟨2357, 2389, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_322 :
    ltS20_boxOk 2 ⟨2389, 2421, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_323 :
    ltS20_boxOk 2 ⟨2421, 2453, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_324 :
    ltS20_boxOk 2 ⟨2453, 2485, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_325 :
    ltS20_boxOk 2 ⟨2485, 2517, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_326 :
    ltS20_boxOk 2 ⟨2517, 2549, 128, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_327 :
    ltS20_boxOk 2 ⟨2549, 2581, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_328 :
    ltS20_boxOk 2 ⟨2581, 2613, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_329 :
    ltS20_boxOk 2 ⟨2613, 2645, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_330 :
    ltS20_boxOk 2 ⟨2645, 2677, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_331 :
    ltS20_boxOk 2 ⟨2677, 2709, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_332 :
    ltS20_boxOk 2 ⟨2709, 2741, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_333 :
    ltS20_boxOk 2 ⟨2741, 2773, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_334 :
    ltS20_boxOk 2 ⟨2773, 2837, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_335 :
    ltS20_boxOk 2 ⟨2837, 2901, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_336 :
    ltS20_boxOk 2 ⟨2901, 2965, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_337 :
    ltS20_boxOk 2 ⟨2965, 3029, 128, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_338 :
    ltS20_boxOk 2 ⟨3029, 3093, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_339 :
    ltS20_boxOk 2 ⟨3093, 3157, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_340 :
    ltS20_boxOk 2 ⟨3157, 3221, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_341 :
    ltS20_boxOk 2 ⟨3221, 3285, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_342 :
    ltS20_boxOk 2 ⟨3285, 3349, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_343 :
    ltS20_boxOk 2 ⟨3349, 3413, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_344 :
    ltS20_boxOk 2 ⟨3413, 3477, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_345 :
    ltS20_boxOk 2 ⟨3477, 3541, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_346 :
    ltS20_boxOk 2 ⟨3541, 3605, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_347 :
    ltS20_boxOk 2 ⟨3605, 3669, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_348 :
    ltS20_boxOk 2 ⟨3669, 3733, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_349 :
    ltS20_boxOk 2 ⟨3733, 3797, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_350 :
    ltS20_boxOk 2 ⟨3797, 3861, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_351 :
    ltS20_boxOk 2 ⟨3861, 3925, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_352 :
    ltS20_boxOk 2 ⟨3925, 3989, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_353 :
    ltS20_boxOk 2 ⟨3989, 4053, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_354 :
    ltS20_boxOk 2 ⟨4053, 4117, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_355 :
    ltS20_boxOk 2 ⟨4117, 4245, 128, 12, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_356 :
    ltS20_boxOk 2 ⟨4245, 4373, 128, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_357 :
    ltS20_boxOk 2 ⟨4373, 4501, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_358 :
    ltS20_boxOk 2 ⟨4501, 4629, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_359 :
    ltS20_boxOk 2 ⟨4629, 4757, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_360 :
    ltS20_boxOk 2 ⟨4757, 4885, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_361 :
    ltS20_boxOk 2 ⟨4885, 5013, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_362 :
    ltS20_boxOk 2 ⟨5013, 5141, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_363 :
    ltS20_boxOk 2 ⟨5141, 5269, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_364 :
    ltS20_boxOk 2 ⟨5269, 5397, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_365 :
    ltS20_boxOk 2 ⟨5397, 5525, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_366 :
    ltS20_boxOk 2 ⟨5525, 5653, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_367 :
    ltS20_boxOk 2 ⟨5653, 5781, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_368 :
    ltS20_boxOk 2 ⟨5781, 5909, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_369 :
    ltS20_boxOk 2 ⟨5909, 6037, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_370 :
    ltS20_boxOk 2 ⟨6037, 6165, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_371 :
    ltS20_boxOk 2 ⟨6165, 6293, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_372 :
    ltS20_boxOk 2 ⟨6293, 6421, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_373 :
    ltS20_boxOk 2 ⟨6421, 6549, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_374 :
    ltS20_boxOk 2 ⟨6549, 6677, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_375 :
    ltS20_boxOk 2 ⟨6677, 6805, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_376 :
    ltS20_boxOk 2 ⟨6805, 7061, 128, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_377 :
    ltS20_boxOk 2 ⟨7061, 7168, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS20_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      2 56 1
      685 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      2 56 1
      3 1 (ltS20_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_59 <|
  hr
private theorem ltS20_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      2 56 1
      781 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      2 56 1
      685 128 (ltS20_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_119 <|
  hr
private theorem ltS20_sp2_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      2 56 1
      1085 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      2 56 1
      781 128 (ltS20_sp2_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_179 <|
  hr
private theorem ltS20_sp2_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      2 56 1
      1381 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      2 56 1
      1085 128 (ltS20_sp2_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_239 <|
  hr
private theorem ltS20_sp2_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      2 56 1
      1861 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      2 56 1
      1381 128 (ltS20_sp2_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_299 <|
  hr
private theorem ltS20_sp2_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      2 56 1
      4757 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      2 56 1
      1861 128 (ltS20_sp2_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_359 <|
  hr
private theorem ltS20_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      2 56 1
      4757 128 ltS20_sp2_boxes_c6 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS20_sp2_377 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS20_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS20_m11 ltS20_m11Col ltS20_hsI
      2 56 1
      3 1 ltS20_sp2_boxes = true :=
  ltS20_sp2_ok_s0 <|
  ltS20_sp2_ok_s1 <|
  ltS20_sp2_ok_s2 <|
  ltS20_sp2_ok_s3 <|
  ltS20_sp2_ok_s4 <|
  ltS20_sp2_ok_s5 <|
  ltS20_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
