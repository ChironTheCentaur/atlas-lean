/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS63Core

/-!
# Single Spin Chunk 0 for `[0.51590, 0.51620] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS63` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS63_sp2_0 :
    ltS63_boxOk 2 ⟨384, 385, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_1 :
    ltS63_boxOk 2 ⟨385, 387, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_2 :
    ltS63_boxOk 2 ⟨387, 391, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_3 :
    ltS63_boxOk 2 ⟨391, 395, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_4 :
    ltS63_boxOk 2 ⟨395, 403, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_5 :
    ltS63_boxOk 2 ⟨403, 411, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_6 :
    ltS63_boxOk 2 ⟨411, 419, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_7 :
    ltS63_boxOk 2 ⟨419, 427, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_8 :
    ltS63_boxOk 2 ⟨427, 435, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_9 :
    ltS63_boxOk 2 ⟨435, 443, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_10 :
    ltS63_boxOk 2 ⟨443, 451, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_11 :
    ltS63_boxOk 2 ⟨451, 459, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_12 :
    ltS63_boxOk 2 ⟨459, 467, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_13 :
    ltS63_boxOk 2 ⟨467, 475, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_14 :
    ltS63_boxOk 2 ⟨475, 483, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_15 :
    ltS63_boxOk 2 ⟨483, 491, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_16 :
    ltS63_boxOk 2 ⟨491, 499, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_17 :
    ltS63_boxOk 2 ⟨499, 507, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_18 :
    ltS63_boxOk 2 ⟨507, 515, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_19 :
    ltS63_boxOk 2 ⟨515, 523, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_20 :
    ltS63_boxOk 2 ⟨523, 531, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_21 :
    ltS63_boxOk 2 ⟨531, 539, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_22 :
    ltS63_boxOk 2 ⟨539, 547, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_23 :
    ltS63_boxOk 2 ⟨547, 555, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_24 :
    ltS63_boxOk 2 ⟨555, 563, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_25 :
    ltS63_boxOk 2 ⟨563, 571, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_26 :
    ltS63_boxOk 2 ⟨571, 579, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_27 :
    ltS63_boxOk 2 ⟨579, 587, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_28 :
    ltS63_boxOk 2 ⟨587, 595, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_29 :
    ltS63_boxOk 2 ⟨595, 603, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_30 :
    ltS63_boxOk 2 ⟨603, 611, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_31 :
    ltS63_boxOk 2 ⟨611, 615, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_32 :
    ltS63_boxOk 2 ⟨615, 619, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_33 :
    ltS63_boxOk 2 ⟨619, 623, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_34 :
    ltS63_boxOk 2 ⟨623, 627, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_35 :
    ltS63_boxOk 2 ⟨627, 631, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_36 :
    ltS63_boxOk 2 ⟨631, 635, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_37 :
    ltS63_boxOk 2 ⟨635, 639, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_38 :
    ltS63_boxOk 2 ⟨639, 643, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_39 :
    ltS63_boxOk 2 ⟨643, 647, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_40 :
    ltS63_boxOk 2 ⟨647, 651, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_41 :
    ltS63_boxOk 2 ⟨651, 655, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_42 :
    ltS63_boxOk 2 ⟨655, 659, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_43 :
    ltS63_boxOk 2 ⟨659, 663, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_44 :
    ltS63_boxOk 2 ⟨663, 667, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_45 :
    ltS63_boxOk 2 ⟨667, 669, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_46 :
    ltS63_boxOk 2 ⟨669, 671, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_47 :
    ltS63_boxOk 2 ⟨671, 673, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_48 :
    ltS63_boxOk 2 ⟨673, 675, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_49 :
    ltS63_boxOk 2 ⟨675, 677, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_50 :
    ltS63_boxOk 2 ⟨677, 679, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_51 :
    ltS63_boxOk 2 ⟨679, 681, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_52 :
    ltS63_boxOk 2 ⟨681, 683, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_53 :
    ltS63_boxOk 2 ⟨683, 685, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_54 :
    ltS63_boxOk 2 ⟨685, 687, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_55 :
    ltS63_boxOk 2 ⟨687, 689, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_56 :
    ltS63_boxOk 2 ⟨689, 691, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_57 :
    ltS63_boxOk 2 ⟨691, 693, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_58 :
    ltS63_boxOk 2 ⟨693, 694, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_59 :
    ltS63_boxOk 2 ⟨694, 695, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_60 :
    ltS63_boxOk 2 ⟨695, 696, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_61 :
    ltS63_boxOk 2 ⟨696, 697, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_62 :
    ltS63_boxOk 2 ⟨697, 698, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_63 :
    ltS63_boxOk 2 ⟨698, 699, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_64 :
    ltS63_boxOk 2 ⟨699, 700, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_65 :
    ltS63_boxOk 2 ⟨700, 701, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_66 :
    ltS63_boxOk 2 ⟨701, 702, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_67 :
    ltS63_boxOk 2 ⟨702, 703, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_68 :
    ltS63_boxOk 2 ⟨703, 704, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_69 :
    ltS63_boxOk 2 ⟨352, 353, 64, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_70 :
    ltS63_boxOk 2 ⟨353, 354, 64, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_71 :
    ltS63_boxOk 2 ⟨354, 355, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_72 :
    ltS63_boxOk 2 ⟨355, 356, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_73 :
    ltS63_boxOk 2 ⟨356, 357, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_74 :
    ltS63_boxOk 2 ⟨357, 358, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_75 :
    ltS63_boxOk 2 ⟨358, 359, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_76 :
    ltS63_boxOk 2 ⟨359, 360, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_77 :
    ltS63_boxOk 2 ⟨360, 361, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_78 :
    ltS63_boxOk 2 ⟨361, 362, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_79 :
    ltS63_boxOk 2 ⟨362, 363, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_80 :
    ltS63_boxOk 2 ⟨363, 364, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_81 :
    ltS63_boxOk 2 ⟨364, 365, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_82 :
    ltS63_boxOk 2 ⟨365, 366, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_83 :
    ltS63_boxOk 2 ⟨183, 184, 32, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_84 :
    ltS63_boxOk 2 ⟨184, 185, 32, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_85 :
    ltS63_boxOk 2 ⟨185, 186, 32, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_86 :
    ltS63_boxOk 2 ⟨186, 187, 32, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_87 :
    ltS63_boxOk 2 ⟨187, 188, 32, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_88 :
    ltS63_boxOk 2 ⟨188, 189, 32, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_89 :
    ltS63_boxOk 2 ⟨189, 190, 32, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_90 :
    ltS63_boxOk 2 ⟨190, 191, 32, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_91 :
    ltS63_boxOk 2 ⟨191, 192, 32, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_92 :
    ltS63_boxOk 2 ⟨192, 193, 32, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_93 :
    ltS63_boxOk 2 ⟨193, 194, 32, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_94 :
    ltS63_boxOk 2 ⟨194, 195, 32, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_95 :
    ltS63_boxOk 2 ⟨195, 196, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_96 :
    ltS63_boxOk 2 ⟨196, 197, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_97 :
    ltS63_boxOk 2 ⟨197, 198, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_98 :
    ltS63_boxOk 2 ⟨198, 199, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_99 :
    ltS63_boxOk 2 ⟨199, 200, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_100 :
    ltS63_boxOk 2 ⟨200, 201, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_101 :
    ltS63_boxOk 2 ⟨201, 202, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_102 :
    ltS63_boxOk 2 ⟨101, 102, 16, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_103 :
    ltS63_boxOk 2 ⟨102, 103, 16, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_104 :
    ltS63_boxOk 2 ⟨103, 104, 16, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_105 :
    ltS63_boxOk 2 ⟨104, 105, 16, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_106 :
    ltS63_boxOk 2 ⟨105, 106, 16, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_107 :
    ltS63_boxOk 2 ⟨106, 107, 16, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_108 :
    ltS63_boxOk 2 ⟨107, 108, 16, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_109 :
    ltS63_boxOk 2 ⟨108, 109, 16, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_110 :
    ltS63_boxOk 2 ⟨109, 110, 16, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_111 :
    ltS63_boxOk 2 ⟨110, 111, 16, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_112 :
    ltS63_boxOk 2 ⟨111, 112, 16, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_113 :
    ltS63_boxOk 2 ⟨112, 113, 16, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_114 :
    ltS63_boxOk 2 ⟨113, 114, 16, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_115 :
    ltS63_boxOk 2 ⟨114, 115, 16, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_116 :
    ltS63_boxOk 2 ⟨115, 116, 16, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_117 :
    ltS63_boxOk 2 ⟨116, 117, 16, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_118 :
    ltS63_boxOk 2 ⟨117, 118, 16, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_119 :
    ltS63_boxOk 2 ⟨118, 119, 16, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_120 :
    ltS63_boxOk 2 ⟨119, 120, 16, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_121 :
    ltS63_boxOk 2 ⟨120, 121, 16, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_122 :
    ltS63_boxOk 2 ⟨121, 122, 16, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_123 :
    ltS63_boxOk 2 ⟨122, 123, 16, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_124 :
    ltS63_boxOk 2 ⟨123, 124, 16, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_125 :
    ltS63_boxOk 2 ⟨124, 125, 16, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_126 :
    ltS63_boxOk 2 ⟨125, 126, 16, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_127 :
    ltS63_boxOk 2 ⟨126, 127, 16, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_128 :
    ltS63_boxOk 2 ⟨127, 128, 16, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_129 :
    ltS63_boxOk 2 ⟨128, 129, 16, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_130 :
    ltS63_boxOk 2 ⟨129, 130, 16, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_131 :
    ltS63_boxOk 2 ⟨130, 131, 16, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_132 :
    ltS63_boxOk 2 ⟨131, 132, 16, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_133 :
    ltS63_boxOk 2 ⟨132, 133, 16, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_134 :
    ltS63_boxOk 2 ⟨133, 134, 16, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_135 :
    ltS63_boxOk 2 ⟨134, 135, 16, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_136 :
    ltS63_boxOk 2 ⟨135, 136, 16, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_137 :
    ltS63_boxOk 2 ⟨136, 137, 16, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_138 :
    ltS63_boxOk 2 ⟨137, 138, 16, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_139 :
    ltS63_boxOk 2 ⟨138, 139, 16, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_140 :
    ltS63_boxOk 2 ⟨139, 140, 16, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_141 :
    ltS63_boxOk 2 ⟨70, 71, 8, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_142 :
    ltS63_boxOk 2 ⟨71, 72, 8, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_143 :
    ltS63_boxOk 2 ⟨72, 73, 8, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_144 :
    ltS63_boxOk 2 ⟨73, 74, 8, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_145 :
    ltS63_boxOk 2 ⟨74, 75, 8, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_146 :
    ltS63_boxOk 2 ⟨75, 76, 8, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_147 :
    ltS63_boxOk 2 ⟨76, 77, 8, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_148 :
    ltS63_boxOk 2 ⟨77, 78, 8, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_149 :
    ltS63_boxOk 2 ⟨78, 79, 8, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_150 :
    ltS63_boxOk 2 ⟨79, 80, 8, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_151 :
    ltS63_boxOk 2 ⟨80, 81, 8, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_152 :
    ltS63_boxOk 2 ⟨81, 82, 8, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_153 :
    ltS63_boxOk 2 ⟨82, 83, 8, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_154 :
    ltS63_boxOk 2 ⟨83, 84, 8, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_155 :
    ltS63_boxOk 2 ⟨84, 85, 8, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_156 :
    ltS63_boxOk 2 ⟨85, 86, 8, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_157 :
    ltS63_boxOk 2 ⟨86, 87, 8, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_158 :
    ltS63_boxOk 2 ⟨87, 88, 8, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_159 :
    ltS63_boxOk 2 ⟨88, 89, 8, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_160 :
    ltS63_boxOk 2 ⟨89, 90, 8, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_161 :
    ltS63_boxOk 2 ⟨90, 91, 8, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_162 :
    ltS63_boxOk 2 ⟨91, 92, 8, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_163 :
    ltS63_boxOk 2 ⟨92, 93, 8, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_164 :
    ltS63_boxOk 2 ⟨93, 94, 8, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_165 :
    ltS63_boxOk 2 ⟨94, 95, 8, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_166 :
    ltS63_boxOk 2 ⟨95, 96, 8, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_167 :
    ltS63_boxOk 2 ⟨48, 49, 4, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_168 :
    ltS63_boxOk 2 ⟨49, 50, 4, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_169 :
    ltS63_boxOk 2 ⟨50, 51, 4, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_170 :
    ltS63_boxOk 2 ⟨51, 52, 4, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_171 :
    ltS63_boxOk 2 ⟨52, 53, 4, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_172 :
    ltS63_boxOk 2 ⟨53, 54, 4, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_173 :
    ltS63_boxOk 2 ⟨54, 55, 4, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_174 :
    ltS63_boxOk 2 ⟨55, 56, 4, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_175 :
    ltS63_boxOk 2 ⟨56, 57, 4, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_176 :
    ltS63_boxOk 2 ⟨57, 58, 4, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_177 :
    ltS63_boxOk 2 ⟨58, 59, 4, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_178 :
    ltS63_boxOk 2 ⟨59, 60, 4, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_179 :
    ltS63_boxOk 2 ⟨60, 61, 4, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_180 :
    ltS63_boxOk 2 ⟨61, 62, 4, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_181 :
    ltS63_boxOk 2 ⟨62, 63, 4, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_182 :
    ltS63_boxOk 2 ⟨63, 64, 4, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_183 :
    ltS63_boxOk 2 ⟨64, 65, 4, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_184 :
    ltS63_boxOk 2 ⟨65, 66, 4, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_185 :
    ltS63_boxOk 2 ⟨33, 34, 2, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_186 :
    ltS63_boxOk 2 ⟨34, 35, 2, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_187 :
    ltS63_boxOk 2 ⟨35, 36, 2, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_188 :
    ltS63_boxOk 2 ⟨36, 37, 2, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_189 :
    ltS63_boxOk 2 ⟨37, 38, 2, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_190 :
    ltS63_boxOk 2 ⟨38, 39, 2, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_191 :
    ltS63_boxOk 2 ⟨39, 40, 2, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_192 :
    ltS63_boxOk 2 ⟨40, 41, 2, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_193 :
    ltS63_boxOk 2 ⟨41, 42, 2, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_194 :
    ltS63_boxOk 2 ⟨42, 43, 2, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_195 :
    ltS63_boxOk 2 ⟨43, 44, 2, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_196 :
    ltS63_boxOk 2 ⟨44, 45, 2, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_197 :
    ltS63_boxOk 2 ⟨45, 46, 2, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_198 :
    ltS63_boxOk 2 ⟨46, 47, 2, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_199 :
    ltS63_boxOk 2 ⟨47, 48, 2, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_200 :
    ltS63_boxOk 2 ⟨24, 25, 1, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_201 :
    ltS63_boxOk 2 ⟨25, 26, 1, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_202 :
    ltS63_boxOk 2 ⟨26, 27, 1, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_203 :
    ltS63_boxOk 2 ⟨27, 28, 1, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_204 :
    ltS63_boxOk 2 ⟨28, 29, 1, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_205 :
    ltS63_boxOk 2 ⟨29, 30, 1, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_206 :
    ltS63_boxOk 2 ⟨30, 31, 1, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_207 :
    ltS63_boxOk 2 ⟨31, 32, 1, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_208 :
    ltS63_boxOk 2 ⟨32, 33, 1, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_209 :
    ltS63_boxOk 2 ⟨33, 34, 1, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_210 :
    ltS63_boxOk 2 ⟨34, 35, 1, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_211 :
    ltS63_boxOk 2 ⟨35, 36, 1, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_212 :
    ltS63_boxOk 2 ⟨36, 37, 1, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_213 :
    ltS63_boxOk 2 ⟨37, 38, 1, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_214 :
    ltS63_boxOk 2 ⟨38, 40, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_215 :
    ltS63_boxOk 2 ⟨40, 42, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_216 :
    ltS63_boxOk 2 ⟨42, 44, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_217 :
    ltS63_boxOk 2 ⟨44, 46, 1, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_218 :
    ltS63_boxOk 2 ⟨46, 48, 1, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_219 :
    ltS63_boxOk 2 ⟨48, 50, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_220 :
    ltS63_boxOk 2 ⟨50, 52, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_221 :
    ltS63_boxOk 2 ⟨52, 54, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_222 :
    ltS63_boxOk 2 ⟨54, 56, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_223 :
    ltS63_boxOk 2 ⟨56, 58, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_224 :
    ltS63_boxOk 2 ⟨58, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp2_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      2 60 1
      695 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      2 60 1
      3 1 (ltS63_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_59 <|
  hr
private theorem ltS63_sp2_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      2 60 1
      119 16 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      2 60 1
      695 128 (ltS63_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_119 <|
  hr
private theorem ltS63_sp2_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      2 60 1
      61 4 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      2 60 1
      119 16 (ltS63_sp2_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_179 <|
  hr
private theorem ltS63_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      2 60 1
      61 4 ltS63_sp2_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp2_224 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS63_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      2 60 1
      3 1 ltS63_sp2_boxes = true :=
  ltS63_sp2_ok_s0 <|
  ltS63_sp2_ok_s1 <|
  ltS63_sp2_ok_s2 <|
  ltS63_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
