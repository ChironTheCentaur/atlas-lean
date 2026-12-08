/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS22Core

/-!
# Single Spin Chunk 0 for `[0.5040, 0.5044] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS22` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS22_sp2_0 :
    ltS22_boxOk 2 ⟨384, 385, 128, 29, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_1 :
    ltS22_boxOk 2 ⟨385, 387, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_2 :
    ltS22_boxOk 2 ⟨387, 389, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_3 :
    ltS22_boxOk 2 ⟨389, 393, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_4 :
    ltS22_boxOk 2 ⟨393, 397, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_5 :
    ltS22_boxOk 2 ⟨397, 401, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_6 :
    ltS22_boxOk 2 ⟨401, 405, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_7 :
    ltS22_boxOk 2 ⟨405, 409, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_8 :
    ltS22_boxOk 2 ⟨409, 413, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_9 :
    ltS22_boxOk 2 ⟨413, 417, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_10 :
    ltS22_boxOk 2 ⟨417, 421, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_11 :
    ltS22_boxOk 2 ⟨421, 425, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_12 :
    ltS22_boxOk 2 ⟨425, 429, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_13 :
    ltS22_boxOk 2 ⟨429, 437, 128, 29, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_14 :
    ltS22_boxOk 2 ⟨437, 445, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_15 :
    ltS22_boxOk 2 ⟨445, 453, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_16 :
    ltS22_boxOk 2 ⟨453, 461, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_17 :
    ltS22_boxOk 2 ⟨461, 469, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_18 :
    ltS22_boxOk 2 ⟨469, 477, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_19 :
    ltS22_boxOk 2 ⟨477, 485, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_20 :
    ltS22_boxOk 2 ⟨485, 493, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_21 :
    ltS22_boxOk 2 ⟨493, 501, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_22 :
    ltS22_boxOk 2 ⟨501, 509, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_23 :
    ltS22_boxOk 2 ⟨509, 517, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_24 :
    ltS22_boxOk 2 ⟨517, 525, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_25 :
    ltS22_boxOk 2 ⟨525, 533, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_26 :
    ltS22_boxOk 2 ⟨533, 541, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_27 :
    ltS22_boxOk 2 ⟨541, 549, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_28 :
    ltS22_boxOk 2 ⟨549, 557, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_29 :
    ltS22_boxOk 2 ⟨557, 565, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_30 :
    ltS22_boxOk 2 ⟨565, 573, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_31 :
    ltS22_boxOk 2 ⟨573, 577, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_32 :
    ltS22_boxOk 2 ⟨577, 581, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_33 :
    ltS22_boxOk 2 ⟨581, 585, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_34 :
    ltS22_boxOk 2 ⟨585, 589, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_35 :
    ltS22_boxOk 2 ⟨589, 593, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_36 :
    ltS22_boxOk 2 ⟨593, 597, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_37 :
    ltS22_boxOk 2 ⟨597, 601, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_38 :
    ltS22_boxOk 2 ⟨601, 605, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_39 :
    ltS22_boxOk 2 ⟨605, 609, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_40 :
    ltS22_boxOk 2 ⟨609, 613, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_41 :
    ltS22_boxOk 2 ⟨613, 617, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_42 :
    ltS22_boxOk 2 ⟨617, 621, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_43 :
    ltS22_boxOk 2 ⟨621, 625, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_44 :
    ltS22_boxOk 2 ⟨625, 629, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_45 :
    ltS22_boxOk 2 ⟨629, 633, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_46 :
    ltS22_boxOk 2 ⟨633, 637, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_47 :
    ltS22_boxOk 2 ⟨637, 641, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_48 :
    ltS22_boxOk 2 ⟨641, 645, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_49 :
    ltS22_boxOk 2 ⟨645, 649, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_50 :
    ltS22_boxOk 2 ⟨649, 653, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_51 :
    ltS22_boxOk 2 ⟨653, 657, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_52 :
    ltS22_boxOk 2 ⟨657, 661, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_53 :
    ltS22_boxOk 2 ⟨661, 665, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_54 :
    ltS22_boxOk 2 ⟨665, 669, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_55 :
    ltS22_boxOk 2 ⟨669, 673, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_56 :
    ltS22_boxOk 2 ⟨673, 677, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_57 :
    ltS22_boxOk 2 ⟨677, 681, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_58 :
    ltS22_boxOk 2 ⟨681, 683, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_59 :
    ltS22_boxOk 2 ⟨683, 685, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_60 :
    ltS22_boxOk 2 ⟨685, 687, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_61 :
    ltS22_boxOk 2 ⟨687, 689, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_62 :
    ltS22_boxOk 2 ⟨689, 691, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_63 :
    ltS22_boxOk 2 ⟨691, 693, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_64 :
    ltS22_boxOk 2 ⟨693, 695, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_65 :
    ltS22_boxOk 2 ⟨695, 697, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_66 :
    ltS22_boxOk 2 ⟨697, 699, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_67 :
    ltS22_boxOk 2 ⟨699, 701, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_68 :
    ltS22_boxOk 2 ⟨701, 703, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_69 :
    ltS22_boxOk 2 ⟨703, 705, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_70 :
    ltS22_boxOk 2 ⟨705, 707, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_71 :
    ltS22_boxOk 2 ⟨707, 709, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_72 :
    ltS22_boxOk 2 ⟨709, 711, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_73 :
    ltS22_boxOk 2 ⟨711, 713, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_74 :
    ltS22_boxOk 2 ⟨713, 715, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_75 :
    ltS22_boxOk 2 ⟨715, 717, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_76 :
    ltS22_boxOk 2 ⟨717, 718, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_77 :
    ltS22_boxOk 2 ⟨718, 719, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_78 :
    ltS22_boxOk 2 ⟨719, 720, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_79 :
    ltS22_boxOk 2 ⟨720, 721, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_80 :
    ltS22_boxOk 2 ⟨721, 722, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_81 :
    ltS22_boxOk 2 ⟨722, 723, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_82 :
    ltS22_boxOk 2 ⟨723, 724, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_83 :
    ltS22_boxOk 2 ⟨724, 725, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_84 :
    ltS22_boxOk 2 ⟨725, 726, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_85 :
    ltS22_boxOk 2 ⟨726, 727, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_86 :
    ltS22_boxOk 2 ⟨727, 728, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_87 :
    ltS22_boxOk 2 ⟨728, 729, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_88 :
    ltS22_boxOk 2 ⟨729, 730, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_89 :
    ltS22_boxOk 2 ⟨730, 731, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_90 :
    ltS22_boxOk 2 ⟨731, 732, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_91 :
    ltS22_boxOk 2 ⟨732, 733, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_92 :
    ltS22_boxOk 2 ⟨733, 734, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_93 :
    ltS22_boxOk 2 ⟨734, 735, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_94 :
    ltS22_boxOk 2 ⟨735, 736, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_95 :
    ltS22_boxOk 2 ⟨736, 737, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_96 :
    ltS22_boxOk 2 ⟨737, 738, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_97 :
    ltS22_boxOk 2 ⟨738, 739, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_98 :
    ltS22_boxOk 2 ⟨739, 740, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_99 :
    ltS22_boxOk 2 ⟨740, 741, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_100 :
    ltS22_boxOk 2 ⟨741, 742, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_101 :
    ltS22_boxOk 2 ⟨742, 743, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_102 :
    ltS22_boxOk 2 ⟨743, 744, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_103 :
    ltS22_boxOk 2 ⟨744, 745, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_104 :
    ltS22_boxOk 2 ⟨745, 746, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_105 :
    ltS22_boxOk 2 ⟨746, 747, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_106 :
    ltS22_boxOk 2 ⟨747, 748, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_107 :
    ltS22_boxOk 2 ⟨374, 375, 64, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_108 :
    ltS22_boxOk 2 ⟨375, 376, 64, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_109 :
    ltS22_boxOk 2 ⟨376, 377, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_110 :
    ltS22_boxOk 2 ⟨377, 378, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_111 :
    ltS22_boxOk 2 ⟨378, 379, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_112 :
    ltS22_boxOk 2 ⟨379, 380, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_113 :
    ltS22_boxOk 2 ⟨380, 381, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_114 :
    ltS22_boxOk 2 ⟨381, 382, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_115 :
    ltS22_boxOk 2 ⟨382, 383, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_116 :
    ltS22_boxOk 2 ⟨383, 384, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_117 :
    ltS22_boxOk 2 ⟨384, 385, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_118 :
    ltS22_boxOk 2 ⟨385, 386, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_119 :
    ltS22_boxOk 2 ⟨386, 387, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_120 :
    ltS22_boxOk 2 ⟨387, 388, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_121 :
    ltS22_boxOk 2 ⟨388, 389, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_122 :
    ltS22_boxOk 2 ⟨389, 390, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_123 :
    ltS22_boxOk 2 ⟨390, 391, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_124 :
    ltS22_boxOk 2 ⟨391, 392, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_125 :
    ltS22_boxOk 2 ⟨392, 393, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_126 :
    ltS22_boxOk 2 ⟨393, 394, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_127 :
    ltS22_boxOk 2 ⟨394, 395, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_128 :
    ltS22_boxOk 2 ⟨395, 397, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_129 :
    ltS22_boxOk 2 ⟨397, 399, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_130 :
    ltS22_boxOk 2 ⟨399, 401, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_131 :
    ltS22_boxOk 2 ⟨401, 403, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_132 :
    ltS22_boxOk 2 ⟨403, 405, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_133 :
    ltS22_boxOk 2 ⟨405, 407, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_134 :
    ltS22_boxOk 2 ⟨407, 409, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_135 :
    ltS22_boxOk 2 ⟨409, 411, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_136 :
    ltS22_boxOk 2 ⟨411, 413, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_137 :
    ltS22_boxOk 2 ⟨413, 415, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_138 :
    ltS22_boxOk 2 ⟨415, 417, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_139 :
    ltS22_boxOk 2 ⟨417, 419, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_140 :
    ltS22_boxOk 2 ⟨419, 421, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_141 :
    ltS22_boxOk 2 ⟨421, 423, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_142 :
    ltS22_boxOk 2 ⟨423, 425, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_143 :
    ltS22_boxOk 2 ⟨425, 427, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_144 :
    ltS22_boxOk 2 ⟨427, 429, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_145 :
    ltS22_boxOk 2 ⟨429, 431, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_146 :
    ltS22_boxOk 2 ⟨431, 433, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_147 :
    ltS22_boxOk 2 ⟨433, 435, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_148 :
    ltS22_boxOk 2 ⟨435, 437, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_149 :
    ltS22_boxOk 2 ⟨437, 439, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_150 :
    ltS22_boxOk 2 ⟨439, 441, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_151 :
    ltS22_boxOk 2 ⟨441, 443, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_152 :
    ltS22_boxOk 2 ⟨443, 445, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_153 :
    ltS22_boxOk 2 ⟨445, 447, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_154 :
    ltS22_boxOk 2 ⟨447, 449, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_155 :
    ltS22_boxOk 2 ⟨449, 451, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_156 :
    ltS22_boxOk 2 ⟨451, 453, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_157 :
    ltS22_boxOk 2 ⟨453, 455, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_158 :
    ltS22_boxOk 2 ⟨455, 457, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_159 :
    ltS22_boxOk 2 ⟨457, 459, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_160 :
    ltS22_boxOk 2 ⟨459, 461, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_161 :
    ltS22_boxOk 2 ⟨461, 463, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_162 :
    ltS22_boxOk 2 ⟨463, 465, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_163 :
    ltS22_boxOk 2 ⟨465, 467, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_164 :
    ltS22_boxOk 2 ⟨467, 469, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_165 :
    ltS22_boxOk 2 ⟨469, 471, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_166 :
    ltS22_boxOk 2 ⟨471, 475, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_167 :
    ltS22_boxOk 2 ⟨475, 479, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_168 :
    ltS22_boxOk 2 ⟨479, 483, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_169 :
    ltS22_boxOk 2 ⟨483, 487, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_170 :
    ltS22_boxOk 2 ⟨487, 491, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_171 :
    ltS22_boxOk 2 ⟨491, 495, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_172 :
    ltS22_boxOk 2 ⟨495, 499, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_173 :
    ltS22_boxOk 2 ⟨499, 503, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_174 :
    ltS22_boxOk 2 ⟨503, 507, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_175 :
    ltS22_boxOk 2 ⟨507, 511, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_176 :
    ltS22_boxOk 2 ⟨511, 515, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_177 :
    ltS22_boxOk 2 ⟨515, 519, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_178 :
    ltS22_boxOk 2 ⟨519, 523, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_179 :
    ltS22_boxOk 2 ⟨523, 527, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_180 :
    ltS22_boxOk 2 ⟨527, 531, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_181 :
    ltS22_boxOk 2 ⟨531, 535, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_182 :
    ltS22_boxOk 2 ⟨535, 539, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_183 :
    ltS22_boxOk 2 ⟨539, 543, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_184 :
    ltS22_boxOk 2 ⟨543, 547, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_185 :
    ltS22_boxOk 2 ⟨547, 551, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_186 :
    ltS22_boxOk 2 ⟨551, 555, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_187 :
    ltS22_boxOk 2 ⟨555, 559, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_188 :
    ltS22_boxOk 2 ⟨559, 563, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_189 :
    ltS22_boxOk 2 ⟨563, 567, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_190 :
    ltS22_boxOk 2 ⟨567, 571, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_191 :
    ltS22_boxOk 2 ⟨571, 575, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_192 :
    ltS22_boxOk 2 ⟨575, 579, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_193 :
    ltS22_boxOk 2 ⟨579, 583, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_194 :
    ltS22_boxOk 2 ⟨583, 587, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_195 :
    ltS22_boxOk 2 ⟨587, 591, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_196 :
    ltS22_boxOk 2 ⟨591, 595, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_197 :
    ltS22_boxOk 2 ⟨595, 599, 64, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_198 :
    ltS22_boxOk 2 ⟨599, 601, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_199 :
    ltS22_boxOk 2 ⟨601, 603, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_200 :
    ltS22_boxOk 2 ⟨603, 605, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_201 :
    ltS22_boxOk 2 ⟨605, 607, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_202 :
    ltS22_boxOk 2 ⟨607, 609, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_203 :
    ltS22_boxOk 2 ⟨609, 611, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_204 :
    ltS22_boxOk 2 ⟨611, 613, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_205 :
    ltS22_boxOk 2 ⟨613, 615, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_206 :
    ltS22_boxOk 2 ⟨615, 617, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_207 :
    ltS22_boxOk 2 ⟨617, 619, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_208 :
    ltS22_boxOk 2 ⟨619, 621, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_209 :
    ltS22_boxOk 2 ⟨621, 623, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_210 :
    ltS22_boxOk 2 ⟨623, 625, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_211 :
    ltS22_boxOk 2 ⟨625, 627, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_212 :
    ltS22_boxOk 2 ⟨627, 629, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_213 :
    ltS22_boxOk 2 ⟨629, 631, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_214 :
    ltS22_boxOk 2 ⟨631, 633, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_215 :
    ltS22_boxOk 2 ⟨633, 635, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_216 :
    ltS22_boxOk 2 ⟨635, 637, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_217 :
    ltS22_boxOk 2 ⟨637, 639, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_218 :
    ltS22_boxOk 2 ⟨639, 641, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_219 :
    ltS22_boxOk 2 ⟨641, 643, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_220 :
    ltS22_boxOk 2 ⟨643, 645, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_221 :
    ltS22_boxOk 2 ⟨645, 647, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_222 :
    ltS22_boxOk 2 ⟨647, 649, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_223 :
    ltS22_boxOk 2 ⟨649, 651, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_224 :
    ltS22_boxOk 2 ⟨651, 653, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_225 :
    ltS22_boxOk 2 ⟨653, 655, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_226 :
    ltS22_boxOk 2 ⟨655, 657, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_227 :
    ltS22_boxOk 2 ⟨657, 659, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_228 :
    ltS22_boxOk 2 ⟨659, 661, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_229 :
    ltS22_boxOk 2 ⟨661, 663, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_230 :
    ltS22_boxOk 2 ⟨663, 665, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_231 :
    ltS22_boxOk 2 ⟨665, 667, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_232 :
    ltS22_boxOk 2 ⟨667, 669, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_233 :
    ltS22_boxOk 2 ⟨669, 671, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_234 :
    ltS22_boxOk 2 ⟨671, 673, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_235 :
    ltS22_boxOk 2 ⟨673, 675, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_236 :
    ltS22_boxOk 2 ⟨675, 677, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_237 :
    ltS22_boxOk 2 ⟨677, 679, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_238 :
    ltS22_boxOk 2 ⟨679, 681, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_239 :
    ltS22_boxOk 2 ⟨681, 683, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_240 :
    ltS22_boxOk 2 ⟨683, 685, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_241 :
    ltS22_boxOk 2 ⟨685, 687, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_242 :
    ltS22_boxOk 2 ⟨687, 689, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_243 :
    ltS22_boxOk 2 ⟨689, 691, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_244 :
    ltS22_boxOk 2 ⟨691, 693, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_245 :
    ltS22_boxOk 2 ⟨693, 695, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_246 :
    ltS22_boxOk 2 ⟨695, 697, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_247 :
    ltS22_boxOk 2 ⟨697, 699, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_248 :
    ltS22_boxOk 2 ⟨699, 701, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_249 :
    ltS22_boxOk 2 ⟨701, 703, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_250 :
    ltS22_boxOk 2 ⟨703, 705, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_251 :
    ltS22_boxOk 2 ⟨705, 707, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_252 :
    ltS22_boxOk 2 ⟨707, 709, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_253 :
    ltS22_boxOk 2 ⟨709, 711, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_254 :
    ltS22_boxOk 2 ⟨711, 713, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_255 :
    ltS22_boxOk 2 ⟨713, 715, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_256 :
    ltS22_boxOk 2 ⟨715, 717, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_257 :
    ltS22_boxOk 2 ⟨717, 719, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_258 :
    ltS22_boxOk 2 ⟨719, 721, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_259 :
    ltS22_boxOk 2 ⟨721, 723, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_260 :
    ltS22_boxOk 2 ⟨723, 725, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_261 :
    ltS22_boxOk 2 ⟨725, 727, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_262 :
    ltS22_boxOk 2 ⟨727, 729, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_263 :
    ltS22_boxOk 2 ⟨729, 731, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_264 :
    ltS22_boxOk 2 ⟨731, 733, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_265 :
    ltS22_boxOk 2 ⟨733, 735, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_266 :
    ltS22_boxOk 2 ⟨735, 737, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_267 :
    ltS22_boxOk 2 ⟨737, 739, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_268 :
    ltS22_boxOk 2 ⟨739, 743, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_269 :
    ltS22_boxOk 2 ⟨743, 747, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_270 :
    ltS22_boxOk 2 ⟨747, 751, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_271 :
    ltS22_boxOk 2 ⟨751, 755, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_272 :
    ltS22_boxOk 2 ⟨755, 759, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_273 :
    ltS22_boxOk 2 ⟨759, 763, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_274 :
    ltS22_boxOk 2 ⟨763, 767, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_275 :
    ltS22_boxOk 2 ⟨767, 771, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_276 :
    ltS22_boxOk 2 ⟨771, 775, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_277 :
    ltS22_boxOk 2 ⟨775, 779, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_278 :
    ltS22_boxOk 2 ⟨779, 783, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_279 :
    ltS22_boxOk 2 ⟨783, 787, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_280 :
    ltS22_boxOk 2 ⟨787, 791, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_281 :
    ltS22_boxOk 2 ⟨791, 795, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_282 :
    ltS22_boxOk 2 ⟨795, 799, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_283 :
    ltS22_boxOk 2 ⟨799, 803, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_284 :
    ltS22_boxOk 2 ⟨803, 807, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_285 :
    ltS22_boxOk 2 ⟨807, 811, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_286 :
    ltS22_boxOk 2 ⟨811, 815, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_287 :
    ltS22_boxOk 2 ⟨815, 819, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_288 :
    ltS22_boxOk 2 ⟨819, 823, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_289 :
    ltS22_boxOk 2 ⟨823, 827, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_290 :
    ltS22_boxOk 2 ⟨827, 831, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_291 :
    ltS22_boxOk 2 ⟨831, 835, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_292 :
    ltS22_boxOk 2 ⟨835, 843, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_293 :
    ltS22_boxOk 2 ⟨843, 851, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_294 :
    ltS22_boxOk 2 ⟨851, 859, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_295 :
    ltS22_boxOk 2 ⟨859, 867, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_296 :
    ltS22_boxOk 2 ⟨867, 875, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_297 :
    ltS22_boxOk 2 ⟨875, 883, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_298 :
    ltS22_boxOk 2 ⟨883, 891, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_299 :
    ltS22_boxOk 2 ⟨891, 899, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_300 :
    ltS22_boxOk 2 ⟨899, 907, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_301 :
    ltS22_boxOk 2 ⟨907, 915, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_302 :
    ltS22_boxOk 2 ⟨915, 923, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_303 :
    ltS22_boxOk 2 ⟨923, 931, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_304 :
    ltS22_boxOk 2 ⟨931, 939, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_305 :
    ltS22_boxOk 2 ⟨939, 947, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_306 :
    ltS22_boxOk 2 ⟨947, 955, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_307 :
    ltS22_boxOk 2 ⟨955, 963, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_308 :
    ltS22_boxOk 2 ⟨963, 971, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_309 :
    ltS22_boxOk 2 ⟨971, 979, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_310 :
    ltS22_boxOk 2 ⟨979, 987, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_311 :
    ltS22_boxOk 2 ⟨987, 995, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_312 :
    ltS22_boxOk 2 ⟨995, 1003, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_313 :
    ltS22_boxOk 2 ⟨1003, 1011, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_314 :
    ltS22_boxOk 2 ⟨1011, 1019, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_315 :
    ltS22_boxOk 2 ⟨1019, 1035, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_316 :
    ltS22_boxOk 2 ⟨1035, 1051, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_317 :
    ltS22_boxOk 2 ⟨1051, 1067, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_318 :
    ltS22_boxOk 2 ⟨1067, 1083, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_319 :
    ltS22_boxOk 2 ⟨1083, 1099, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_320 :
    ltS22_boxOk 2 ⟨1099, 1115, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_321 :
    ltS22_boxOk 2 ⟨1115, 1131, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_322 :
    ltS22_boxOk 2 ⟨1131, 1147, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_323 :
    ltS22_boxOk 2 ⟨1147, 1163, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_324 :
    ltS22_boxOk 2 ⟨1163, 1179, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_325 :
    ltS22_boxOk 2 ⟨1179, 1195, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_326 :
    ltS22_boxOk 2 ⟨1195, 1211, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_327 :
    ltS22_boxOk 2 ⟨1211, 1227, 64, 21, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_328 :
    ltS22_boxOk 2 ⟨1227, 1243, 64, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_329 :
    ltS22_boxOk 2 ⟨1243, 1259, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_330 :
    ltS22_boxOk 2 ⟨1259, 1275, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_331 :
    ltS22_boxOk 2 ⟨1275, 1291, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_332 :
    ltS22_boxOk 2 ⟨1291, 1307, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_333 :
    ltS22_boxOk 2 ⟨1307, 1323, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_334 :
    ltS22_boxOk 2 ⟨1323, 1339, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_335 :
    ltS22_boxOk 2 ⟨1339, 1355, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_336 :
    ltS22_boxOk 2 ⟨1355, 1371, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_337 :
    ltS22_boxOk 2 ⟨1371, 1387, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_338 :
    ltS22_boxOk 2 ⟨1387, 1419, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_339 :
    ltS22_boxOk 2 ⟨1419, 1451, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_340 :
    ltS22_boxOk 2 ⟨1451, 1483, 64, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_341 :
    ltS22_boxOk 2 ⟨1483, 1515, 64, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_342 :
    ltS22_boxOk 2 ⟨1515, 1547, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_343 :
    ltS22_boxOk 2 ⟨1547, 1579, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_344 :
    ltS22_boxOk 2 ⟨1579, 1611, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_345 :
    ltS22_boxOk 2 ⟨1611, 1643, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_346 :
    ltS22_boxOk 2 ⟨1643, 1675, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_347 :
    ltS22_boxOk 2 ⟨1675, 1707, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_348 :
    ltS22_boxOk 2 ⟨1707, 1739, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_349 :
    ltS22_boxOk 2 ⟨1739, 1771, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_350 :
    ltS22_boxOk 2 ⟨1771, 1803, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_351 :
    ltS22_boxOk 2 ⟨1803, 1835, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_352 :
    ltS22_boxOk 2 ⟨1835, 1867, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_353 :
    ltS22_boxOk 2 ⟨1867, 1899, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_354 :
    ltS22_boxOk 2 ⟨1899, 1931, 64, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_355 :
    ltS22_boxOk 2 ⟨1931, 1963, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_356 :
    ltS22_boxOk 2 ⟨1963, 1995, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_357 :
    ltS22_boxOk 2 ⟨1995, 2027, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_358 :
    ltS22_boxOk 2 ⟨2027, 2059, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_359 :
    ltS22_boxOk 2 ⟨2059, 2123, 64, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_360 :
    ltS22_boxOk 2 ⟨2123, 2187, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_361 :
    ltS22_boxOk 2 ⟨2187, 2251, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_362 :
    ltS22_boxOk 2 ⟨2251, 2315, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_363 :
    ltS22_boxOk 2 ⟨2315, 2379, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_364 :
    ltS22_boxOk 2 ⟨2379, 2443, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_365 :
    ltS22_boxOk 2 ⟨2443, 2507, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_366 :
    ltS22_boxOk 2 ⟨2507, 2571, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_367 :
    ltS22_boxOk 2 ⟨2571, 2635, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_368 :
    ltS22_boxOk 2 ⟨2635, 2699, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_369 :
    ltS22_boxOk 2 ⟨2699, 2763, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_370 :
    ltS22_boxOk 2 ⟨2763, 2827, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_371 :
    ltS22_boxOk 2 ⟨2827, 2891, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_372 :
    ltS22_boxOk 2 ⟨2891, 2955, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_373 :
    ltS22_boxOk 2 ⟨2955, 3019, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_374 :
    ltS22_boxOk 2 ⟨3019, 3083, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_375 :
    ltS22_boxOk 2 ⟨3083, 3147, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_376 :
    ltS22_boxOk 2 ⟨3147, 3211, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_377 :
    ltS22_boxOk 2 ⟨3211, 3275, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_378 :
    ltS22_boxOk 2 ⟨3275, 3339, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_379 :
    ltS22_boxOk 2 ⟨3339, 3403, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_380 :
    ltS22_boxOk 2 ⟨3403, 3531, 64, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_381 :
    ltS22_boxOk 2 ⟨3531, 3659, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_382 :
    ltS22_boxOk 2 ⟨7318, 7499, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_383 :
    ltS22_boxOk 2 ⟨7499, 7680, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS22_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      2 60 1
      685 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      2 60 1
      3 1 (ltS22_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_59 <|
  hr
private theorem ltS22_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      2 60 1
      387 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      2 60 1
      685 128 (ltS22_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_119 <|
  hr
private theorem ltS22_sp2_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      2 60 1
      527 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      2 60 1
      387 64 (ltS22_sp2_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_179 <|
  hr
private theorem ltS22_sp2_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      2 60 1
      683 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      2 60 1
      527 64 (ltS22_sp2_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_239 <|
  hr
private theorem ltS22_sp2_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      2 60 1
      899 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      2 60 1
      683 64 (ltS22_sp2_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_299 <|
  hr
private theorem ltS22_sp2_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      2 60 1
      2123 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      2 60 1
      899 64 (ltS22_sp2_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_359 <|
  hr
private theorem ltS22_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      2 60 1
      2123 64 ltS22_sp2_boxes_c6 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS22_sp2_383 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS22_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS22_m11 ltS22_m11Col ltS22_hsI
      2 60 1
      3 1 ltS22_sp2_boxes = true :=
  ltS22_sp2_ok_s0 <|
  ltS22_sp2_ok_s1 <|
  ltS22_sp2_ok_s2 <|
  ltS22_sp2_ok_s3 <|
  ltS22_sp2_ok_s4 <|
  ltS22_sp2_ok_s5 <|
  ltS22_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
