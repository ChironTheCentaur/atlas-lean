/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS21Core

/-!
# Single Spin Chunk 0 for `[0.5035, 0.5040] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS21` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS21_sp2_0 :
    ltS21_boxOk 2 ⟨384, 385, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_1 :
    ltS21_boxOk 2 ⟨385, 387, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_2 :
    ltS21_boxOk 2 ⟨387, 389, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_3 :
    ltS21_boxOk 2 ⟨389, 393, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_4 :
    ltS21_boxOk 2 ⟨393, 397, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_5 :
    ltS21_boxOk 2 ⟨397, 401, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_6 :
    ltS21_boxOk 2 ⟨401, 405, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_7 :
    ltS21_boxOk 2 ⟨405, 409, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_8 :
    ltS21_boxOk 2 ⟨409, 413, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_9 :
    ltS21_boxOk 2 ⟨413, 417, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_10 :
    ltS21_boxOk 2 ⟨417, 421, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_11 :
    ltS21_boxOk 2 ⟨421, 425, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_12 :
    ltS21_boxOk 2 ⟨425, 429, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_13 :
    ltS21_boxOk 2 ⟨429, 437, 128, 29, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_14 :
    ltS21_boxOk 2 ⟨437, 445, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_15 :
    ltS21_boxOk 2 ⟨445, 453, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_16 :
    ltS21_boxOk 2 ⟨453, 461, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_17 :
    ltS21_boxOk 2 ⟨461, 469, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_18 :
    ltS21_boxOk 2 ⟨469, 477, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_19 :
    ltS21_boxOk 2 ⟨477, 485, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_20 :
    ltS21_boxOk 2 ⟨485, 493, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_21 :
    ltS21_boxOk 2 ⟨493, 501, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_22 :
    ltS21_boxOk 2 ⟨501, 509, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_23 :
    ltS21_boxOk 2 ⟨509, 517, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_24 :
    ltS21_boxOk 2 ⟨517, 525, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_25 :
    ltS21_boxOk 2 ⟨525, 533, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_26 :
    ltS21_boxOk 2 ⟨533, 541, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_27 :
    ltS21_boxOk 2 ⟨541, 549, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_28 :
    ltS21_boxOk 2 ⟨549, 557, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_29 :
    ltS21_boxOk 2 ⟨557, 565, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_30 :
    ltS21_boxOk 2 ⟨565, 573, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_31 :
    ltS21_boxOk 2 ⟨573, 577, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_32 :
    ltS21_boxOk 2 ⟨577, 581, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_33 :
    ltS21_boxOk 2 ⟨581, 585, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_34 :
    ltS21_boxOk 2 ⟨585, 589, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_35 :
    ltS21_boxOk 2 ⟨589, 593, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_36 :
    ltS21_boxOk 2 ⟨593, 597, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_37 :
    ltS21_boxOk 2 ⟨597, 601, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_38 :
    ltS21_boxOk 2 ⟨601, 605, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_39 :
    ltS21_boxOk 2 ⟨605, 609, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_40 :
    ltS21_boxOk 2 ⟨609, 613, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_41 :
    ltS21_boxOk 2 ⟨613, 617, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_42 :
    ltS21_boxOk 2 ⟨617, 621, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_43 :
    ltS21_boxOk 2 ⟨621, 625, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_44 :
    ltS21_boxOk 2 ⟨625, 629, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_45 :
    ltS21_boxOk 2 ⟨629, 633, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_46 :
    ltS21_boxOk 2 ⟨633, 637, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_47 :
    ltS21_boxOk 2 ⟨637, 641, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_48 :
    ltS21_boxOk 2 ⟨641, 645, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_49 :
    ltS21_boxOk 2 ⟨645, 649, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_50 :
    ltS21_boxOk 2 ⟨649, 653, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_51 :
    ltS21_boxOk 2 ⟨653, 657, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_52 :
    ltS21_boxOk 2 ⟨657, 661, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_53 :
    ltS21_boxOk 2 ⟨661, 665, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_54 :
    ltS21_boxOk 2 ⟨665, 669, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_55 :
    ltS21_boxOk 2 ⟨669, 673, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_56 :
    ltS21_boxOk 2 ⟨673, 677, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_57 :
    ltS21_boxOk 2 ⟨677, 681, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_58 :
    ltS21_boxOk 2 ⟨681, 683, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_59 :
    ltS21_boxOk 2 ⟨683, 685, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_60 :
    ltS21_boxOk 2 ⟨685, 687, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_61 :
    ltS21_boxOk 2 ⟨687, 689, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_62 :
    ltS21_boxOk 2 ⟨689, 691, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_63 :
    ltS21_boxOk 2 ⟨691, 693, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_64 :
    ltS21_boxOk 2 ⟨693, 695, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_65 :
    ltS21_boxOk 2 ⟨695, 697, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_66 :
    ltS21_boxOk 2 ⟨697, 699, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_67 :
    ltS21_boxOk 2 ⟨699, 701, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_68 :
    ltS21_boxOk 2 ⟨701, 703, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_69 :
    ltS21_boxOk 2 ⟨703, 705, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_70 :
    ltS21_boxOk 2 ⟨705, 707, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_71 :
    ltS21_boxOk 2 ⟨707, 709, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_72 :
    ltS21_boxOk 2 ⟨709, 711, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_73 :
    ltS21_boxOk 2 ⟨711, 713, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_74 :
    ltS21_boxOk 2 ⟨713, 715, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_75 :
    ltS21_boxOk 2 ⟨715, 717, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_76 :
    ltS21_boxOk 2 ⟨717, 719, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_77 :
    ltS21_boxOk 2 ⟨719, 720, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_78 :
    ltS21_boxOk 2 ⟨720, 721, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_79 :
    ltS21_boxOk 2 ⟨721, 722, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_80 :
    ltS21_boxOk 2 ⟨722, 723, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_81 :
    ltS21_boxOk 2 ⟨723, 724, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_82 :
    ltS21_boxOk 2 ⟨724, 725, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_83 :
    ltS21_boxOk 2 ⟨725, 726, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_84 :
    ltS21_boxOk 2 ⟨726, 727, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_85 :
    ltS21_boxOk 2 ⟨727, 728, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_86 :
    ltS21_boxOk 2 ⟨728, 729, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_87 :
    ltS21_boxOk 2 ⟨729, 730, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_88 :
    ltS21_boxOk 2 ⟨730, 731, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_89 :
    ltS21_boxOk 2 ⟨731, 732, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_90 :
    ltS21_boxOk 2 ⟨732, 733, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_91 :
    ltS21_boxOk 2 ⟨733, 734, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_92 :
    ltS21_boxOk 2 ⟨734, 735, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_93 :
    ltS21_boxOk 2 ⟨735, 736, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_94 :
    ltS21_boxOk 2 ⟨736, 737, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_95 :
    ltS21_boxOk 2 ⟨737, 738, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_96 :
    ltS21_boxOk 2 ⟨738, 739, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_97 :
    ltS21_boxOk 2 ⟨739, 740, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_98 :
    ltS21_boxOk 2 ⟨740, 741, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_99 :
    ltS21_boxOk 2 ⟨741, 742, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_100 :
    ltS21_boxOk 2 ⟨742, 743, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_101 :
    ltS21_boxOk 2 ⟨743, 744, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_102 :
    ltS21_boxOk 2 ⟨744, 745, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_103 :
    ltS21_boxOk 2 ⟨745, 746, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_104 :
    ltS21_boxOk 2 ⟨746, 747, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_105 :
    ltS21_boxOk 2 ⟨747, 749, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_106 :
    ltS21_boxOk 2 ⟨749, 751, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_107 :
    ltS21_boxOk 2 ⟨751, 753, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_108 :
    ltS21_boxOk 2 ⟨753, 755, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_109 :
    ltS21_boxOk 2 ⟨755, 757, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_110 :
    ltS21_boxOk 2 ⟨757, 759, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_111 :
    ltS21_boxOk 2 ⟨759, 761, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_112 :
    ltS21_boxOk 2 ⟨761, 763, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_113 :
    ltS21_boxOk 2 ⟨763, 765, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_114 :
    ltS21_boxOk 2 ⟨765, 767, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_115 :
    ltS21_boxOk 2 ⟨767, 769, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_116 :
    ltS21_boxOk 2 ⟨769, 771, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_117 :
    ltS21_boxOk 2 ⟨771, 773, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_118 :
    ltS21_boxOk 2 ⟨773, 775, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_119 :
    ltS21_boxOk 2 ⟨775, 777, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_120 :
    ltS21_boxOk 2 ⟨777, 779, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_121 :
    ltS21_boxOk 2 ⟨779, 781, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_122 :
    ltS21_boxOk 2 ⟨781, 783, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_123 :
    ltS21_boxOk 2 ⟨783, 785, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_124 :
    ltS21_boxOk 2 ⟨785, 787, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_125 :
    ltS21_boxOk 2 ⟨787, 789, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_126 :
    ltS21_boxOk 2 ⟨789, 793, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_127 :
    ltS21_boxOk 2 ⟨793, 797, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_128 :
    ltS21_boxOk 2 ⟨797, 801, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_129 :
    ltS21_boxOk 2 ⟨801, 805, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_130 :
    ltS21_boxOk 2 ⟨805, 809, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_131 :
    ltS21_boxOk 2 ⟨809, 813, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_132 :
    ltS21_boxOk 2 ⟨813, 817, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_133 :
    ltS21_boxOk 2 ⟨817, 821, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_134 :
    ltS21_boxOk 2 ⟨821, 825, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_135 :
    ltS21_boxOk 2 ⟨825, 829, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_136 :
    ltS21_boxOk 2 ⟨829, 833, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_137 :
    ltS21_boxOk 2 ⟨833, 837, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_138 :
    ltS21_boxOk 2 ⟨837, 841, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_139 :
    ltS21_boxOk 2 ⟨841, 845, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_140 :
    ltS21_boxOk 2 ⟨845, 849, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_141 :
    ltS21_boxOk 2 ⟨849, 853, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_142 :
    ltS21_boxOk 2 ⟨853, 857, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_143 :
    ltS21_boxOk 2 ⟨857, 861, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_144 :
    ltS21_boxOk 2 ⟨861, 865, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_145 :
    ltS21_boxOk 2 ⟨865, 869, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_146 :
    ltS21_boxOk 2 ⟨869, 873, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_147 :
    ltS21_boxOk 2 ⟨873, 877, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_148 :
    ltS21_boxOk 2 ⟨877, 881, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_149 :
    ltS21_boxOk 2 ⟨881, 885, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_150 :
    ltS21_boxOk 2 ⟨885, 889, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_151 :
    ltS21_boxOk 2 ⟨889, 893, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_152 :
    ltS21_boxOk 2 ⟨893, 897, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_153 :
    ltS21_boxOk 2 ⟨897, 901, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_154 :
    ltS21_boxOk 2 ⟨901, 905, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_155 :
    ltS21_boxOk 2 ⟨905, 909, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_156 :
    ltS21_boxOk 2 ⟨909, 913, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_157 :
    ltS21_boxOk 2 ⟨913, 917, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_158 :
    ltS21_boxOk 2 ⟨917, 921, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_159 :
    ltS21_boxOk 2 ⟨921, 925, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_160 :
    ltS21_boxOk 2 ⟨925, 929, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_161 :
    ltS21_boxOk 2 ⟨929, 933, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_162 :
    ltS21_boxOk 2 ⟨933, 937, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_163 :
    ltS21_boxOk 2 ⟨937, 941, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_164 :
    ltS21_boxOk 2 ⟨941, 949, 128, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_165 :
    ltS21_boxOk 2 ⟨949, 957, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_166 :
    ltS21_boxOk 2 ⟨957, 965, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_167 :
    ltS21_boxOk 2 ⟨965, 973, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_168 :
    ltS21_boxOk 2 ⟨973, 981, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_169 :
    ltS21_boxOk 2 ⟨981, 989, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_170 :
    ltS21_boxOk 2 ⟨989, 997, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_171 :
    ltS21_boxOk 2 ⟨997, 1005, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_172 :
    ltS21_boxOk 2 ⟨1005, 1013, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_173 :
    ltS21_boxOk 2 ⟨1013, 1021, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_174 :
    ltS21_boxOk 2 ⟨1021, 1029, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_175 :
    ltS21_boxOk 2 ⟨1029, 1037, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_176 :
    ltS21_boxOk 2 ⟨1037, 1045, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_177 :
    ltS21_boxOk 2 ⟨1045, 1053, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_178 :
    ltS21_boxOk 2 ⟨1053, 1061, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_179 :
    ltS21_boxOk 2 ⟨1061, 1069, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_180 :
    ltS21_boxOk 2 ⟨1069, 1077, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_181 :
    ltS21_boxOk 2 ⟨1077, 1085, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_182 :
    ltS21_boxOk 2 ⟨1085, 1093, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_183 :
    ltS21_boxOk 2 ⟨1093, 1101, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_184 :
    ltS21_boxOk 2 ⟨1101, 1109, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_185 :
    ltS21_boxOk 2 ⟨1109, 1117, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_186 :
    ltS21_boxOk 2 ⟨1117, 1125, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_187 :
    ltS21_boxOk 2 ⟨1125, 1133, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_188 :
    ltS21_boxOk 2 ⟨1133, 1141, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_189 :
    ltS21_boxOk 2 ⟨1141, 1149, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_190 :
    ltS21_boxOk 2 ⟨1149, 1157, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_191 :
    ltS21_boxOk 2 ⟨1157, 1165, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_192 :
    ltS21_boxOk 2 ⟨1165, 1173, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_193 :
    ltS21_boxOk 2 ⟨1173, 1181, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_194 :
    ltS21_boxOk 2 ⟨1181, 1189, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_195 :
    ltS21_boxOk 2 ⟨1189, 1197, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_196 :
    ltS21_boxOk 2 ⟨1197, 1201, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_197 :
    ltS21_boxOk 2 ⟨1201, 1205, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_198 :
    ltS21_boxOk 2 ⟨1205, 1209, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_199 :
    ltS21_boxOk 2 ⟨1209, 1213, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_200 :
    ltS21_boxOk 2 ⟨1213, 1217, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_201 :
    ltS21_boxOk 2 ⟨1217, 1221, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_202 :
    ltS21_boxOk 2 ⟨1221, 1225, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_203 :
    ltS21_boxOk 2 ⟨1225, 1229, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_204 :
    ltS21_boxOk 2 ⟨1229, 1233, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_205 :
    ltS21_boxOk 2 ⟨1233, 1237, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_206 :
    ltS21_boxOk 2 ⟨1237, 1241, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_207 :
    ltS21_boxOk 2 ⟨1241, 1245, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_208 :
    ltS21_boxOk 2 ⟨1245, 1249, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_209 :
    ltS21_boxOk 2 ⟨1249, 1253, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_210 :
    ltS21_boxOk 2 ⟨1253, 1257, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_211 :
    ltS21_boxOk 2 ⟨1257, 1261, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_212 :
    ltS21_boxOk 2 ⟨1261, 1265, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_213 :
    ltS21_boxOk 2 ⟨1265, 1269, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_214 :
    ltS21_boxOk 2 ⟨1269, 1273, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_215 :
    ltS21_boxOk 2 ⟨1273, 1277, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_216 :
    ltS21_boxOk 2 ⟨1277, 1281, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_217 :
    ltS21_boxOk 2 ⟨1281, 1285, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_218 :
    ltS21_boxOk 2 ⟨1285, 1289, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_219 :
    ltS21_boxOk 2 ⟨1289, 1293, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_220 :
    ltS21_boxOk 2 ⟨1293, 1297, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_221 :
    ltS21_boxOk 2 ⟨1297, 1301, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_222 :
    ltS21_boxOk 2 ⟨1301, 1305, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_223 :
    ltS21_boxOk 2 ⟨1305, 1309, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_224 :
    ltS21_boxOk 2 ⟨1309, 1313, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_225 :
    ltS21_boxOk 2 ⟨1313, 1317, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_226 :
    ltS21_boxOk 2 ⟨1317, 1321, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_227 :
    ltS21_boxOk 2 ⟨1321, 1325, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_228 :
    ltS21_boxOk 2 ⟨1325, 1329, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_229 :
    ltS21_boxOk 2 ⟨1329, 1333, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_230 :
    ltS21_boxOk 2 ⟨1333, 1337, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_231 :
    ltS21_boxOk 2 ⟨1337, 1341, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_232 :
    ltS21_boxOk 2 ⟨1341, 1345, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_233 :
    ltS21_boxOk 2 ⟨1345, 1349, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_234 :
    ltS21_boxOk 2 ⟨1349, 1353, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_235 :
    ltS21_boxOk 2 ⟨1353, 1357, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_236 :
    ltS21_boxOk 2 ⟨1357, 1361, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_237 :
    ltS21_boxOk 2 ⟨1361, 1365, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_238 :
    ltS21_boxOk 2 ⟨1365, 1369, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_239 :
    ltS21_boxOk 2 ⟨1369, 1373, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_240 :
    ltS21_boxOk 2 ⟨1373, 1377, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_241 :
    ltS21_boxOk 2 ⟨1377, 1381, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_242 :
    ltS21_boxOk 2 ⟨1381, 1385, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_243 :
    ltS21_boxOk 2 ⟨1385, 1389, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_244 :
    ltS21_boxOk 2 ⟨1389, 1393, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_245 :
    ltS21_boxOk 2 ⟨1393, 1397, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_246 :
    ltS21_boxOk 2 ⟨1397, 1401, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_247 :
    ltS21_boxOk 2 ⟨1401, 1405, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_248 :
    ltS21_boxOk 2 ⟨1405, 1409, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_249 :
    ltS21_boxOk 2 ⟨1409, 1413, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_250 :
    ltS21_boxOk 2 ⟨1413, 1417, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_251 :
    ltS21_boxOk 2 ⟨1417, 1421, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_252 :
    ltS21_boxOk 2 ⟨1421, 1425, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_253 :
    ltS21_boxOk 2 ⟨1425, 1429, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_254 :
    ltS21_boxOk 2 ⟨1429, 1433, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_255 :
    ltS21_boxOk 2 ⟨1433, 1437, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_256 :
    ltS21_boxOk 2 ⟨1437, 1441, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_257 :
    ltS21_boxOk 2 ⟨1441, 1445, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_258 :
    ltS21_boxOk 2 ⟨1445, 1449, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_259 :
    ltS21_boxOk 2 ⟨1449, 1453, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_260 :
    ltS21_boxOk 2 ⟨1453, 1457, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_261 :
    ltS21_boxOk 2 ⟨1457, 1461, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_262 :
    ltS21_boxOk 2 ⟨1461, 1465, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_263 :
    ltS21_boxOk 2 ⟨1465, 1469, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_264 :
    ltS21_boxOk 2 ⟨1469, 1473, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_265 :
    ltS21_boxOk 2 ⟨1473, 1477, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_266 :
    ltS21_boxOk 2 ⟨1477, 1481, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_267 :
    ltS21_boxOk 2 ⟨1481, 1489, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_268 :
    ltS21_boxOk 2 ⟨1489, 1497, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_269 :
    ltS21_boxOk 2 ⟨1497, 1505, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_270 :
    ltS21_boxOk 2 ⟨1505, 1513, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_271 :
    ltS21_boxOk 2 ⟨1513, 1521, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_272 :
    ltS21_boxOk 2 ⟨1521, 1529, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_273 :
    ltS21_boxOk 2 ⟨1529, 1537, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_274 :
    ltS21_boxOk 2 ⟨1537, 1545, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_275 :
    ltS21_boxOk 2 ⟨1545, 1553, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_276 :
    ltS21_boxOk 2 ⟨1553, 1561, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_277 :
    ltS21_boxOk 2 ⟨1561, 1569, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_278 :
    ltS21_boxOk 2 ⟨1569, 1577, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_279 :
    ltS21_boxOk 2 ⟨1577, 1585, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_280 :
    ltS21_boxOk 2 ⟨1585, 1593, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_281 :
    ltS21_boxOk 2 ⟨1593, 1601, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_282 :
    ltS21_boxOk 2 ⟨1601, 1609, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_283 :
    ltS21_boxOk 2 ⟨1609, 1617, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_284 :
    ltS21_boxOk 2 ⟨1617, 1625, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_285 :
    ltS21_boxOk 2 ⟨1625, 1633, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_286 :
    ltS21_boxOk 2 ⟨1633, 1641, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_287 :
    ltS21_boxOk 2 ⟨1641, 1649, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_288 :
    ltS21_boxOk 2 ⟨1649, 1657, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_289 :
    ltS21_boxOk 2 ⟨1657, 1665, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_290 :
    ltS21_boxOk 2 ⟨1665, 1681, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_291 :
    ltS21_boxOk 2 ⟨1681, 1697, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_292 :
    ltS21_boxOk 2 ⟨1697, 1713, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_293 :
    ltS21_boxOk 2 ⟨1713, 1729, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_294 :
    ltS21_boxOk 2 ⟨1729, 1745, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_295 :
    ltS21_boxOk 2 ⟨1745, 1761, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_296 :
    ltS21_boxOk 2 ⟨1761, 1777, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_297 :
    ltS21_boxOk 2 ⟨1777, 1793, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_298 :
    ltS21_boxOk 2 ⟨1793, 1809, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_299 :
    ltS21_boxOk 2 ⟨1809, 1825, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_300 :
    ltS21_boxOk 2 ⟨1825, 1841, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_301 :
    ltS21_boxOk 2 ⟨1841, 1857, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_302 :
    ltS21_boxOk 2 ⟨1857, 1873, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_303 :
    ltS21_boxOk 2 ⟨1873, 1889, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_304 :
    ltS21_boxOk 2 ⟨1889, 1905, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_305 :
    ltS21_boxOk 2 ⟨1905, 1921, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_306 :
    ltS21_boxOk 2 ⟨1921, 1937, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_307 :
    ltS21_boxOk 2 ⟨1937, 1953, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_308 :
    ltS21_boxOk 2 ⟨1953, 1969, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_309 :
    ltS21_boxOk 2 ⟨1969, 1985, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_310 :
    ltS21_boxOk 2 ⟨1985, 2001, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_311 :
    ltS21_boxOk 2 ⟨2001, 2017, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_312 :
    ltS21_boxOk 2 ⟨2017, 2033, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_313 :
    ltS21_boxOk 2 ⟨2033, 2065, 128, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_314 :
    ltS21_boxOk 2 ⟨2065, 2097, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_315 :
    ltS21_boxOk 2 ⟨2097, 2129, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_316 :
    ltS21_boxOk 2 ⟨2129, 2161, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_317 :
    ltS21_boxOk 2 ⟨2161, 2193, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_318 :
    ltS21_boxOk 2 ⟨2193, 2225, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_319 :
    ltS21_boxOk 2 ⟨2225, 2257, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_320 :
    ltS21_boxOk 2 ⟨2257, 2289, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_321 :
    ltS21_boxOk 2 ⟨2289, 2321, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_322 :
    ltS21_boxOk 2 ⟨2321, 2353, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_323 :
    ltS21_boxOk 2 ⟨2353, 2385, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_324 :
    ltS21_boxOk 2 ⟨2385, 2417, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_325 :
    ltS21_boxOk 2 ⟨2417, 2449, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_326 :
    ltS21_boxOk 2 ⟨2449, 2481, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_327 :
    ltS21_boxOk 2 ⟨2481, 2513, 128, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_328 :
    ltS21_boxOk 2 ⟨2513, 2545, 128, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_329 :
    ltS21_boxOk 2 ⟨2545, 2577, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_330 :
    ltS21_boxOk 2 ⟨2577, 2609, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_331 :
    ltS21_boxOk 2 ⟨2609, 2641, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_332 :
    ltS21_boxOk 2 ⟨2641, 2673, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_333 :
    ltS21_boxOk 2 ⟨2673, 2705, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_334 :
    ltS21_boxOk 2 ⟨2705, 2737, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_335 :
    ltS21_boxOk 2 ⟨2737, 2769, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_336 :
    ltS21_boxOk 2 ⟨2769, 2833, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_337 :
    ltS21_boxOk 2 ⟨2833, 2897, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_338 :
    ltS21_boxOk 2 ⟨2897, 2961, 128, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_339 :
    ltS21_boxOk 2 ⟨2961, 3025, 128, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_340 :
    ltS21_boxOk 2 ⟨3025, 3089, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_341 :
    ltS21_boxOk 2 ⟨3089, 3153, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_342 :
    ltS21_boxOk 2 ⟨3153, 3217, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_343 :
    ltS21_boxOk 2 ⟨3217, 3281, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_344 :
    ltS21_boxOk 2 ⟨3281, 3345, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_345 :
    ltS21_boxOk 2 ⟨3345, 3409, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_346 :
    ltS21_boxOk 2 ⟨3409, 3473, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_347 :
    ltS21_boxOk 2 ⟨3473, 3537, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_348 :
    ltS21_boxOk 2 ⟨3537, 3601, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_349 :
    ltS21_boxOk 2 ⟨3601, 3665, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_350 :
    ltS21_boxOk 2 ⟨3665, 3729, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_351 :
    ltS21_boxOk 2 ⟨3729, 3793, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_352 :
    ltS21_boxOk 2 ⟨3793, 3857, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_353 :
    ltS21_boxOk 2 ⟨3857, 3921, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_354 :
    ltS21_boxOk 2 ⟨3921, 3985, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_355 :
    ltS21_boxOk 2 ⟨3985, 4049, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_356 :
    ltS21_boxOk 2 ⟨4049, 4113, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_357 :
    ltS21_boxOk 2 ⟨4113, 4177, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_358 :
    ltS21_boxOk 2 ⟨4177, 4305, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_359 :
    ltS21_boxOk 2 ⟨4305, 4433, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_360 :
    ltS21_boxOk 2 ⟨4433, 4561, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_361 :
    ltS21_boxOk 2 ⟨4561, 4689, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_362 :
    ltS21_boxOk 2 ⟨4689, 4817, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_363 :
    ltS21_boxOk 2 ⟨4817, 4945, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_364 :
    ltS21_boxOk 2 ⟨4945, 5073, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_365 :
    ltS21_boxOk 2 ⟨5073, 5201, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_366 :
    ltS21_boxOk 2 ⟨5201, 5329, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_367 :
    ltS21_boxOk 2 ⟨5329, 5457, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_368 :
    ltS21_boxOk 2 ⟨5457, 5585, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_369 :
    ltS21_boxOk 2 ⟨5585, 5713, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_370 :
    ltS21_boxOk 2 ⟨5713, 5841, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_371 :
    ltS21_boxOk 2 ⟨5841, 5969, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_372 :
    ltS21_boxOk 2 ⟨5969, 6097, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_373 :
    ltS21_boxOk 2 ⟨6097, 6225, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_374 :
    ltS21_boxOk 2 ⟨6225, 6353, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_375 :
    ltS21_boxOk 2 ⟨6353, 6481, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_376 :
    ltS21_boxOk 2 ⟨6481, 6609, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_377 :
    ltS21_boxOk 2 ⟨6609, 6737, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_378 :
    ltS21_boxOk 2 ⟨6737, 6865, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_379 :
    ltS21_boxOk 2 ⟨6865, 7121, 128, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_380 :
    ltS21_boxOk 2 ⟨7121, 7377, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_381 :
    ltS21_boxOk 2 ⟨14754, 15057, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_382 :
    ltS21_boxOk 2 ⟨15057, 15360, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      2 60 1
      685 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      2 60 1
      3 1 (ltS21_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_59 <|
  hr
private theorem ltS21_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      2 60 1
      777 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      2 60 1
      685 128 (ltS21_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_119 <|
  hr
private theorem ltS21_sp2_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      2 60 1
      1069 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      2 60 1
      777 128 (ltS21_sp2_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_179 <|
  hr
private theorem ltS21_sp2_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      2 60 1
      1373 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      2 60 1
      1069 128 (ltS21_sp2_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_239 <|
  hr
private theorem ltS21_sp2_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      2 60 1
      1825 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      2 60 1
      1373 128 (ltS21_sp2_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_299 <|
  hr
private theorem ltS21_sp2_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      2 60 1
      4433 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      2 60 1
      1825 128 (ltS21_sp2_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_359 <|
  hr
private theorem ltS21_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      2 60 1
      4433 128 ltS21_sp2_boxes_c6 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp2_382 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS21_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      2 60 1
      3 1 ltS21_sp2_boxes = true :=
  ltS21_sp2_ok_s0 <|
  ltS21_sp2_ok_s1 <|
  ltS21_sp2_ok_s2 <|
  ltS21_sp2_ok_s3 <|
  ltS21_sp2_ok_s4 <|
  ltS21_sp2_ok_s5 <|
  ltS21_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
