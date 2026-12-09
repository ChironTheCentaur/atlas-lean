/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS64Core

/-!
# Single Spin Chunk 0 for `[0.51620, 0.51650] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS64` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS64_sp2_0 :
    ltS64_boxOk 2 ⟨384, 385, 128, 29, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_1 :
    ltS64_boxOk 2 ⟨385, 387, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_2 :
    ltS64_boxOk 2 ⟨387, 391, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_3 :
    ltS64_boxOk 2 ⟨391, 395, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_4 :
    ltS64_boxOk 2 ⟨395, 403, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_5 :
    ltS64_boxOk 2 ⟨403, 411, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_6 :
    ltS64_boxOk 2 ⟨411, 419, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_7 :
    ltS64_boxOk 2 ⟨419, 427, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_8 :
    ltS64_boxOk 2 ⟨427, 435, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_9 :
    ltS64_boxOk 2 ⟨435, 443, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_10 :
    ltS64_boxOk 2 ⟨443, 451, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_11 :
    ltS64_boxOk 2 ⟨451, 459, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_12 :
    ltS64_boxOk 2 ⟨459, 467, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_13 :
    ltS64_boxOk 2 ⟨467, 475, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_14 :
    ltS64_boxOk 2 ⟨475, 483, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_15 :
    ltS64_boxOk 2 ⟨483, 491, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_16 :
    ltS64_boxOk 2 ⟨491, 499, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_17 :
    ltS64_boxOk 2 ⟨499, 507, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_18 :
    ltS64_boxOk 2 ⟨507, 515, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_19 :
    ltS64_boxOk 2 ⟨515, 523, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_20 :
    ltS64_boxOk 2 ⟨523, 531, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_21 :
    ltS64_boxOk 2 ⟨531, 539, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_22 :
    ltS64_boxOk 2 ⟨539, 547, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_23 :
    ltS64_boxOk 2 ⟨547, 555, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_24 :
    ltS64_boxOk 2 ⟨555, 563, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_25 :
    ltS64_boxOk 2 ⟨563, 571, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_26 :
    ltS64_boxOk 2 ⟨571, 579, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_27 :
    ltS64_boxOk 2 ⟨579, 587, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_28 :
    ltS64_boxOk 2 ⟨587, 595, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_29 :
    ltS64_boxOk 2 ⟨595, 603, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_30 :
    ltS64_boxOk 2 ⟨603, 611, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_31 :
    ltS64_boxOk 2 ⟨611, 615, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_32 :
    ltS64_boxOk 2 ⟨615, 619, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_33 :
    ltS64_boxOk 2 ⟨619, 623, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_34 :
    ltS64_boxOk 2 ⟨623, 627, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_35 :
    ltS64_boxOk 2 ⟨627, 631, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_36 :
    ltS64_boxOk 2 ⟨631, 635, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_37 :
    ltS64_boxOk 2 ⟨635, 639, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_38 :
    ltS64_boxOk 2 ⟨639, 643, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_39 :
    ltS64_boxOk 2 ⟨643, 647, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_40 :
    ltS64_boxOk 2 ⟨647, 651, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_41 :
    ltS64_boxOk 2 ⟨651, 655, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_42 :
    ltS64_boxOk 2 ⟨655, 659, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_43 :
    ltS64_boxOk 2 ⟨659, 663, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_44 :
    ltS64_boxOk 2 ⟨663, 667, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_45 :
    ltS64_boxOk 2 ⟨667, 669, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_46 :
    ltS64_boxOk 2 ⟨669, 671, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_47 :
    ltS64_boxOk 2 ⟨671, 673, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_48 :
    ltS64_boxOk 2 ⟨673, 675, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_49 :
    ltS64_boxOk 2 ⟨675, 677, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_50 :
    ltS64_boxOk 2 ⟨677, 679, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_51 :
    ltS64_boxOk 2 ⟨679, 681, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_52 :
    ltS64_boxOk 2 ⟨681, 683, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_53 :
    ltS64_boxOk 2 ⟨683, 685, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_54 :
    ltS64_boxOk 2 ⟨685, 687, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_55 :
    ltS64_boxOk 2 ⟨687, 689, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_56 :
    ltS64_boxOk 2 ⟨689, 691, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_57 :
    ltS64_boxOk 2 ⟨691, 692, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_58 :
    ltS64_boxOk 2 ⟨692, 693, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_59 :
    ltS64_boxOk 2 ⟨693, 694, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_60 :
    ltS64_boxOk 2 ⟨694, 695, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_61 :
    ltS64_boxOk 2 ⟨695, 696, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_62 :
    ltS64_boxOk 2 ⟨696, 697, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_63 :
    ltS64_boxOk 2 ⟨697, 698, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_64 :
    ltS64_boxOk 2 ⟨698, 699, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_65 :
    ltS64_boxOk 2 ⟨699, 700, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_66 :
    ltS64_boxOk 2 ⟨700, 701, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_67 :
    ltS64_boxOk 2 ⟨701, 702, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_68 :
    ltS64_boxOk 2 ⟨702, 703, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_69 :
    ltS64_boxOk 2 ⟨703, 704, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_70 :
    ltS64_boxOk 2 ⟨704, 705, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_71 :
    ltS64_boxOk 2 ⟨705, 706, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_72 :
    ltS64_boxOk 2 ⟨353, 354, 64, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_73 :
    ltS64_boxOk 2 ⟨354, 355, 64, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_74 :
    ltS64_boxOk 2 ⟨355, 356, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_75 :
    ltS64_boxOk 2 ⟨356, 357, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_76 :
    ltS64_boxOk 2 ⟨357, 358, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_77 :
    ltS64_boxOk 2 ⟨358, 359, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_78 :
    ltS64_boxOk 2 ⟨359, 360, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_79 :
    ltS64_boxOk 2 ⟨360, 361, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_80 :
    ltS64_boxOk 2 ⟨361, 362, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_81 :
    ltS64_boxOk 2 ⟨362, 363, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_82 :
    ltS64_boxOk 2 ⟨363, 364, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_83 :
    ltS64_boxOk 2 ⟨364, 365, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_84 :
    ltS64_boxOk 2 ⟨365, 366, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_85 :
    ltS64_boxOk 2 ⟨366, 367, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_86 :
    ltS64_boxOk 2 ⟨367, 369, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_87 :
    ltS64_boxOk 2 ⟨369, 371, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_88 :
    ltS64_boxOk 2 ⟨371, 373, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_89 :
    ltS64_boxOk 2 ⟨373, 375, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_90 :
    ltS64_boxOk 2 ⟨375, 377, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_91 :
    ltS64_boxOk 2 ⟨377, 379, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_92 :
    ltS64_boxOk 2 ⟨379, 381, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_93 :
    ltS64_boxOk 2 ⟨381, 383, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_94 :
    ltS64_boxOk 2 ⟨383, 385, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_95 :
    ltS64_boxOk 2 ⟨385, 387, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_96 :
    ltS64_boxOk 2 ⟨387, 389, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_97 :
    ltS64_boxOk 2 ⟨389, 391, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_98 :
    ltS64_boxOk 2 ⟨391, 393, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_99 :
    ltS64_boxOk 2 ⟨393, 395, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_100 :
    ltS64_boxOk 2 ⟨395, 397, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_101 :
    ltS64_boxOk 2 ⟨397, 399, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_102 :
    ltS64_boxOk 2 ⟨399, 401, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_103 :
    ltS64_boxOk 2 ⟨401, 403, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_104 :
    ltS64_boxOk 2 ⟨403, 405, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_105 :
    ltS64_boxOk 2 ⟨405, 409, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_106 :
    ltS64_boxOk 2 ⟨409, 413, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_107 :
    ltS64_boxOk 2 ⟨413, 417, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_108 :
    ltS64_boxOk 2 ⟨417, 421, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_109 :
    ltS64_boxOk 2 ⟨421, 425, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_110 :
    ltS64_boxOk 2 ⟨425, 429, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_111 :
    ltS64_boxOk 2 ⟨429, 433, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_112 :
    ltS64_boxOk 2 ⟨433, 437, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_113 :
    ltS64_boxOk 2 ⟨437, 441, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_114 :
    ltS64_boxOk 2 ⟨441, 445, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_115 :
    ltS64_boxOk 2 ⟨445, 449, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_116 :
    ltS64_boxOk 2 ⟨449, 453, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_117 :
    ltS64_boxOk 2 ⟨453, 457, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_118 :
    ltS64_boxOk 2 ⟨457, 461, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_119 :
    ltS64_boxOk 2 ⟨461, 465, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_120 :
    ltS64_boxOk 2 ⟨465, 469, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_121 :
    ltS64_boxOk 2 ⟨469, 473, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_122 :
    ltS64_boxOk 2 ⟨473, 477, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_123 :
    ltS64_boxOk 2 ⟨477, 481, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_124 :
    ltS64_boxOk 2 ⟨481, 485, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_125 :
    ltS64_boxOk 2 ⟨485, 489, 64, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_126 :
    ltS64_boxOk 2 ⟨489, 493, 64, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_127 :
    ltS64_boxOk 2 ⟨493, 497, 64, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_128 :
    ltS64_boxOk 2 ⟨497, 501, 64, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_129 :
    ltS64_boxOk 2 ⟨501, 505, 64, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_130 :
    ltS64_boxOk 2 ⟨505, 509, 64, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_131 :
    ltS64_boxOk 2 ⟨509, 513, 64, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_132 :
    ltS64_boxOk 2 ⟨513, 517, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_133 :
    ltS64_boxOk 2 ⟨517, 521, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_134 :
    ltS64_boxOk 2 ⟨521, 525, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_135 :
    ltS64_boxOk 2 ⟨525, 529, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_136 :
    ltS64_boxOk 2 ⟨529, 533, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_137 :
    ltS64_boxOk 2 ⟨533, 537, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_138 :
    ltS64_boxOk 2 ⟨537, 541, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_139 :
    ltS64_boxOk 2 ⟨541, 545, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_140 :
    ltS64_boxOk 2 ⟨545, 549, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_141 :
    ltS64_boxOk 2 ⟨549, 553, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_142 :
    ltS64_boxOk 2 ⟨553, 557, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_143 :
    ltS64_boxOk 2 ⟨557, 561, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_144 :
    ltS64_boxOk 2 ⟨561, 569, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_145 :
    ltS64_boxOk 2 ⟨569, 577, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_146 :
    ltS64_boxOk 2 ⟨577, 585, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_147 :
    ltS64_boxOk 2 ⟨585, 593, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_148 :
    ltS64_boxOk 2 ⟨593, 601, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_149 :
    ltS64_boxOk 2 ⟨601, 609, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_150 :
    ltS64_boxOk 2 ⟨609, 617, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_151 :
    ltS64_boxOk 2 ⟨617, 625, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_152 :
    ltS64_boxOk 2 ⟨625, 633, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_153 :
    ltS64_boxOk 2 ⟨633, 641, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_154 :
    ltS64_boxOk 2 ⟨641, 649, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_155 :
    ltS64_boxOk 2 ⟨649, 657, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_156 :
    ltS64_boxOk 2 ⟨657, 665, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_157 :
    ltS64_boxOk 2 ⟨665, 673, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_158 :
    ltS64_boxOk 2 ⟨673, 681, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_159 :
    ltS64_boxOk 2 ⟨681, 689, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_160 :
    ltS64_boxOk 2 ⟨689, 697, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_161 :
    ltS64_boxOk 2 ⟨697, 705, 64, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_162 :
    ltS64_boxOk 2 ⟨705, 713, 64, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_163 :
    ltS64_boxOk 2 ⟨713, 721, 64, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_164 :
    ltS64_boxOk 2 ⟨721, 729, 64, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_165 :
    ltS64_boxOk 2 ⟨729, 737, 64, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_166 :
    ltS64_boxOk 2 ⟨737, 745, 64, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_167 :
    ltS64_boxOk 2 ⟨745, 753, 64, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_168 :
    ltS64_boxOk 2 ⟨753, 761, 64, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_169 :
    ltS64_boxOk 2 ⟨761, 769, 64, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_170 :
    ltS64_boxOk 2 ⟨769, 785, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_171 :
    ltS64_boxOk 2 ⟨785, 801, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_172 :
    ltS64_boxOk 2 ⟨801, 817, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_173 :
    ltS64_boxOk 2 ⟨817, 833, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_174 :
    ltS64_boxOk 2 ⟨833, 849, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_175 :
    ltS64_boxOk 2 ⟨849, 865, 64, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_176 :
    ltS64_boxOk 2 ⟨865, 881, 64, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_177 :
    ltS64_boxOk 2 ⟨881, 897, 64, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_178 :
    ltS64_boxOk 2 ⟨897, 913, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_179 :
    ltS64_boxOk 2 ⟨913, 929, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_180 :
    ltS64_boxOk 2 ⟨929, 945, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_181 :
    ltS64_boxOk 2 ⟨945, 961, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_182 :
    ltS64_boxOk 2 ⟨961, 977, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_183 :
    ltS64_boxOk 2 ⟨977, 993, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_184 :
    ltS64_boxOk 2 ⟨993, 1009, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_185 :
    ltS64_boxOk 2 ⟨1009, 1025, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_186 :
    ltS64_boxOk 2 ⟨1025, 1041, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_187 :
    ltS64_boxOk 2 ⟨1041, 1057, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_188 :
    ltS64_boxOk 2 ⟨1057, 1089, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_189 :
    ltS64_boxOk 2 ⟨1089, 1121, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_190 :
    ltS64_boxOk 2 ⟨1121, 1153, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_191 :
    ltS64_boxOk 2 ⟨1153, 1185, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_192 :
    ltS64_boxOk 2 ⟨1185, 1217, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_193 :
    ltS64_boxOk 2 ⟨1217, 1249, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_194 :
    ltS64_boxOk 2 ⟨1249, 1281, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_195 :
    ltS64_boxOk 2 ⟨1281, 1313, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_196 :
    ltS64_boxOk 2 ⟨1313, 1345, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_197 :
    ltS64_boxOk 2 ⟨1345, 1377, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_198 :
    ltS64_boxOk 2 ⟨1377, 1409, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_199 :
    ltS64_boxOk 2 ⟨1409, 1441, 64, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_200 :
    ltS64_boxOk 2 ⟨1441, 1473, 64, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_201 :
    ltS64_boxOk 2 ⟨1473, 1505, 64, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_202 :
    ltS64_boxOk 2 ⟨1505, 1537, 64, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_203 :
    ltS64_boxOk 2 ⟨1537, 1601, 64, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_204 :
    ltS64_boxOk 2 ⟨1601, 1665, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_205 :
    ltS64_boxOk 2 ⟨1665, 1729, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_206 :
    ltS64_boxOk 2 ⟨1729, 1793, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_207 :
    ltS64_boxOk 2 ⟨1793, 1857, 64, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_208 :
    ltS64_boxOk 2 ⟨1857, 1921, 64, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_209 :
    ltS64_boxOk 2 ⟨1921, 1985, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_210 :
    ltS64_boxOk 2 ⟨1985, 2049, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_211 :
    ltS64_boxOk 2 ⟨2049, 2113, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_212 :
    ltS64_boxOk 2 ⟨2113, 2177, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_213 :
    ltS64_boxOk 2 ⟨2177, 2241, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_214 :
    ltS64_boxOk 2 ⟨2241, 2305, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_215 :
    ltS64_boxOk 2 ⟨2305, 2369, 64, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_216 :
    ltS64_boxOk 2 ⟨2369, 2433, 64, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_217 :
    ltS64_boxOk 2 ⟨2433, 2561, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_218 :
    ltS64_boxOk 2 ⟨2561, 2689, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_219 :
    ltS64_boxOk 2 ⟨2689, 2817, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_220 :
    ltS64_boxOk 2 ⟨2817, 2945, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_221 :
    ltS64_boxOk 2 ⟨2945, 3073, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_222 :
    ltS64_boxOk 2 ⟨3073, 3201, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_223 :
    ltS64_boxOk 2 ⟨3201, 3329, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_224 :
    ltS64_boxOk 2 ⟨3329, 3457, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_225 :
    ltS64_boxOk 2 ⟨3457, 3585, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_226 :
    ltS64_boxOk 2 ⟨7170, 7425, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_227 :
    ltS64_boxOk 2 ⟨7425, 7680, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS64_sp2_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      2 60 1
      694 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      2 60 1
      3 1 (ltS64_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_59 <|
  hr
private theorem ltS64_sp2_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      2 60 1
      465 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      2 60 1
      694 128 (ltS64_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_119 <|
  hr
private theorem ltS64_sp2_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      2 60 1
      929 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      2 60 1
      465 64 (ltS64_sp2_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_179 <|
  hr
private theorem ltS64_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      2 60 1
      929 64 ltS64_sp2_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS64_sp2_227 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS64_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS64_m11 ltS64_m11Col ltS64_hsI
      2 60 1
      3 1 ltS64_sp2_boxes = true :=
  ltS64_sp2_ok_s0 <|
  ltS64_sp2_ok_s1 <|
  ltS64_sp2_ok_s2 <|
  ltS64_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
