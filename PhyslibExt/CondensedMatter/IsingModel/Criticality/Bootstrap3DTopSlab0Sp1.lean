/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab0Core

/-!
# Single-Correlator Spinning Continuum Chunk 1 for `[0.5170, 0.5177] × [1.4250, ∞)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `top_0` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_0_sp4_0 :
    top_0_boxOk 4 ⟨1280, 1281, 256, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_1 :
    top_0_boxOk 4 ⟨1281, 1282, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_2 :
    top_0_boxOk 4 ⟨1282, 1283, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_3 :
    top_0_boxOk 4 ⟨1283, 1284, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_4 :
    top_0_boxOk 4 ⟨1284, 1285, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_5 :
    top_0_boxOk 4 ⟨1285, 1286, 256, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_6 :
    top_0_boxOk 4 ⟨643, 644, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_7 :
    top_0_boxOk 4 ⟨644, 645, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_8 :
    top_0_boxOk 4 ⟨645, 646, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_9 :
    top_0_boxOk 4 ⟨646, 647, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_10 :
    top_0_boxOk 4 ⟨647, 648, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_11 :
    top_0_boxOk 4 ⟨648, 649, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_12 :
    top_0_boxOk 4 ⟨649, 650, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_13 :
    top_0_boxOk 4 ⟨650, 651, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_14 :
    top_0_boxOk 4 ⟨651, 652, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_15 :
    top_0_boxOk 4 ⟨652, 653, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_16 :
    top_0_boxOk 4 ⟨653, 654, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_17 :
    top_0_boxOk 4 ⟨654, 655, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_18 :
    top_0_boxOk 4 ⟨655, 656, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_19 :
    top_0_boxOk 4 ⟨656, 657, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_20 :
    top_0_boxOk 4 ⟨657, 658, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_21 :
    top_0_boxOk 4 ⟨658, 659, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_22 :
    top_0_boxOk 4 ⟨659, 660, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_23 :
    top_0_boxOk 4 ⟨660, 661, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_24 :
    top_0_boxOk 4 ⟨661, 662, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_25 :
    top_0_boxOk 4 ⟨662, 663, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_26 :
    top_0_boxOk 4 ⟨663, 664, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_27 :
    top_0_boxOk 4 ⟨664, 665, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_28 :
    top_0_boxOk 4 ⟨665, 666, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_29 :
    top_0_boxOk 4 ⟨666, 667, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_30 :
    top_0_boxOk 4 ⟨667, 668, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_31 :
    top_0_boxOk 4 ⟨668, 669, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_32 :
    top_0_boxOk 4 ⟨669, 670, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_33 :
    top_0_boxOk 4 ⟨670, 671, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_34 :
    top_0_boxOk 4 ⟨671, 672, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_35 :
    top_0_boxOk 4 ⟨672, 673, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_36 :
    top_0_boxOk 4 ⟨673, 674, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_37 :
    top_0_boxOk 4 ⟨674, 675, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_38 :
    top_0_boxOk 4 ⟨675, 676, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_39 :
    top_0_boxOk 4 ⟨676, 677, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_40 :
    top_0_boxOk 4 ⟨677, 678, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_41 :
    top_0_boxOk 4 ⟨678, 679, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_42 :
    top_0_boxOk 4 ⟨679, 680, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_43 :
    top_0_boxOk 4 ⟨680, 681, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_44 :
    top_0_boxOk 4 ⟨681, 682, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_45 :
    top_0_boxOk 4 ⟨682, 683, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_46 :
    top_0_boxOk 4 ⟨683, 684, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_47 :
    top_0_boxOk 4 ⟨684, 685, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_48 :
    top_0_boxOk 4 ⟨685, 686, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_49 :
    top_0_boxOk 4 ⟨686, 687, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_50 :
    top_0_boxOk 4 ⟨687, 688, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_51 :
    top_0_boxOk 4 ⟨688, 689, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_52 :
    top_0_boxOk 4 ⟨689, 690, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_53 :
    top_0_boxOk 4 ⟨690, 691, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_54 :
    top_0_boxOk 4 ⟨691, 692, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_55 :
    top_0_boxOk 4 ⟨692, 693, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_56 :
    top_0_boxOk 4 ⟨693, 694, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_57 :
    top_0_boxOk 4 ⟨347, 348, 64, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_58 :
    top_0_boxOk 4 ⟨348, 349, 64, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_59 :
    top_0_boxOk 4 ⟨349, 350, 64, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_60 :
    top_0_boxOk 4 ⟨350, 351, 64, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_61 :
    top_0_boxOk 4 ⟨351, 352, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_62 :
    top_0_boxOk 4 ⟨352, 353, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_63 :
    top_0_boxOk 4 ⟨353, 354, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_64 :
    top_0_boxOk 4 ⟨354, 355, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_65 :
    top_0_boxOk 4 ⟨355, 356, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_66 :
    top_0_boxOk 4 ⟨356, 357, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_67 :
    top_0_boxOk 4 ⟨357, 358, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_68 :
    top_0_boxOk 4 ⟨358, 359, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_69 :
    top_0_boxOk 4 ⟨359, 360, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_70 :
    top_0_boxOk 4 ⟨360, 361, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_71 :
    top_0_boxOk 4 ⟨361, 362, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_72 :
    top_0_boxOk 4 ⟨362, 363, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_73 :
    top_0_boxOk 4 ⟨363, 364, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_74 :
    top_0_boxOk 4 ⟨364, 365, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_75 :
    top_0_boxOk 4 ⟨365, 366, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_76 :
    top_0_boxOk 4 ⟨366, 367, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_77 :
    top_0_boxOk 4 ⟨367, 368, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_78 :
    top_0_boxOk 4 ⟨368, 369, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_79 :
    top_0_boxOk 4 ⟨369, 370, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_80 :
    top_0_boxOk 4 ⟨370, 371, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_81 :
    top_0_boxOk 4 ⟨371, 372, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_82 :
    top_0_boxOk 4 ⟨372, 373, 64, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_83 :
    top_0_boxOk 4 ⟨373, 375, 64, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_84 :
    top_0_boxOk 4 ⟨375, 377, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_85 :
    top_0_boxOk 4 ⟨377, 379, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_86 :
    top_0_boxOk 4 ⟨379, 381, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_87 :
    top_0_boxOk 4 ⟨381, 383, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_88 :
    top_0_boxOk 4 ⟨383, 385, 64, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_89 :
    top_0_boxOk 4 ⟨385, 387, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_90 :
    top_0_boxOk 4 ⟨387, 389, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_91 :
    top_0_boxOk 4 ⟨389, 391, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_92 :
    top_0_boxOk 4 ⟨391, 393, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_93 :
    top_0_boxOk 4 ⟨393, 395, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_94 :
    top_0_boxOk 4 ⟨395, 397, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_95 :
    top_0_boxOk 4 ⟨397, 399, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_96 :
    top_0_boxOk 4 ⟨399, 401, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_97 :
    top_0_boxOk 4 ⟨401, 403, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_98 :
    top_0_boxOk 4 ⟨403, 405, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_99 :
    top_0_boxOk 4 ⟨405, 407, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_100 :
    top_0_boxOk 4 ⟨407, 409, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_101 :
    top_0_boxOk 4 ⟨409, 411, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_102 :
    top_0_boxOk 4 ⟨411, 413, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_103 :
    top_0_boxOk 4 ⟨413, 415, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_104 :
    top_0_boxOk 4 ⟨415, 417, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_105 :
    top_0_boxOk 4 ⟨417, 419, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_106 :
    top_0_boxOk 4 ⟨419, 421, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_107 :
    top_0_boxOk 4 ⟨421, 423, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_108 :
    top_0_boxOk 4 ⟨423, 425, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_109 :
    top_0_boxOk 4 ⟨425, 427, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_110 :
    top_0_boxOk 4 ⟨427, 429, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_111 :
    top_0_boxOk 4 ⟨429, 431, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_112 :
    top_0_boxOk 4 ⟨431, 433, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_113 :
    top_0_boxOk 4 ⟨433, 435, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_114 :
    top_0_boxOk 4 ⟨435, 437, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_115 :
    top_0_boxOk 4 ⟨437, 439, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_116 :
    top_0_boxOk 4 ⟨439, 441, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_117 :
    top_0_boxOk 4 ⟨441, 443, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_118 :
    top_0_boxOk 4 ⟨443, 445, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_119 :
    top_0_boxOk 4 ⟨445, 447, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_120 :
    top_0_boxOk 4 ⟨447, 449, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_121 :
    top_0_boxOk 4 ⟨449, 451, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_122 :
    top_0_boxOk 4 ⟨451, 453, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_123 :
    top_0_boxOk 4 ⟨453, 455, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_124 :
    top_0_boxOk 4 ⟨455, 457, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_125 :
    top_0_boxOk 4 ⟨457, 459, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_126 :
    top_0_boxOk 4 ⟨459, 461, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_127 :
    top_0_boxOk 4 ⟨461, 462, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_128 :
    top_0_boxOk 4 ⟨462, 463, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_129 :
    top_0_boxOk 4 ⟨463, 464, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_130 :
    top_0_boxOk 4 ⟨464, 465, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_131 :
    top_0_boxOk 4 ⟨465, 466, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_132 :
    top_0_boxOk 4 ⟨466, 467, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_133 :
    top_0_boxOk 4 ⟨467, 468, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_134 :
    top_0_boxOk 4 ⟨468, 469, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_135 :
    top_0_boxOk 4 ⟨469, 470, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_136 :
    top_0_boxOk 4 ⟨470, 471, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_137 :
    top_0_boxOk 4 ⟨471, 472, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_138 :
    top_0_boxOk 4 ⟨472, 473, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_139 :
    top_0_boxOk 4 ⟨473, 474, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_140 :
    top_0_boxOk 4 ⟨474, 475, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_141 :
    top_0_boxOk 4 ⟨475, 476, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_142 :
    top_0_boxOk 4 ⟨476, 477, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_143 :
    top_0_boxOk 4 ⟨477, 478, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_144 :
    top_0_boxOk 4 ⟨478, 479, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_145 :
    top_0_boxOk 4 ⟨479, 480, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_146 :
    top_0_boxOk 4 ⟨480, 481, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_147 :
    top_0_boxOk 4 ⟨481, 482, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_148 :
    top_0_boxOk 4 ⟨482, 483, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_149 :
    top_0_boxOk 4 ⟨483, 484, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_150 :
    top_0_boxOk 4 ⟨484, 485, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_151 :
    top_0_boxOk 4 ⟨485, 486, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_152 :
    top_0_boxOk 4 ⟨486, 487, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_153 :
    top_0_boxOk 4 ⟨487, 488, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_154 :
    top_0_boxOk 4 ⟨488, 489, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_155 :
    top_0_boxOk 4 ⟨489, 490, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_156 :
    top_0_boxOk 4 ⟨490, 491, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_157 :
    top_0_boxOk 4 ⟨491, 492, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_158 :
    top_0_boxOk 4 ⟨492, 493, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_159 :
    top_0_boxOk 4 ⟨493, 494, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_160 :
    top_0_boxOk 4 ⟨494, 495, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_161 :
    top_0_boxOk 4 ⟨495, 496, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_162 :
    top_0_boxOk 4 ⟨496, 497, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_163 :
    top_0_boxOk 4 ⟨497, 498, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_164 :
    top_0_boxOk 4 ⟨498, 499, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_165 :
    top_0_boxOk 4 ⟨499, 500, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_166 :
    top_0_boxOk 4 ⟨500, 501, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_167 :
    top_0_boxOk 4 ⟨501, 502, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_168 :
    top_0_boxOk 4 ⟨502, 503, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_169 :
    top_0_boxOk 4 ⟨503, 504, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_170 :
    top_0_boxOk 4 ⟨504, 505, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_171 :
    top_0_boxOk 4 ⟨505, 506, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_172 :
    top_0_boxOk 4 ⟨506, 507, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_173 :
    top_0_boxOk 4 ⟨507, 509, 64, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_174 :
    top_0_boxOk 4 ⟨509, 511, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_175 :
    top_0_boxOk 4 ⟨511, 513, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_176 :
    top_0_boxOk 4 ⟨513, 515, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_177 :
    top_0_boxOk 4 ⟨515, 517, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_178 :
    top_0_boxOk 4 ⟨517, 519, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_179 :
    top_0_boxOk 4 ⟨519, 521, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_180 :
    top_0_boxOk 4 ⟨521, 523, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_181 :
    top_0_boxOk 4 ⟨523, 525, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_182 :
    top_0_boxOk 4 ⟨525, 527, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_183 :
    top_0_boxOk 4 ⟨527, 529, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_184 :
    top_0_boxOk 4 ⟨529, 531, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_185 :
    top_0_boxOk 4 ⟨531, 533, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_186 :
    top_0_boxOk 4 ⟨533, 535, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_187 :
    top_0_boxOk 4 ⟨535, 537, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_188 :
    top_0_boxOk 4 ⟨537, 539, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_189 :
    top_0_boxOk 4 ⟨539, 541, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_190 :
    top_0_boxOk 4 ⟨541, 545, 64, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_191 :
    top_0_boxOk 4 ⟨545, 549, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_192 :
    top_0_boxOk 4 ⟨549, 553, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_193 :
    top_0_boxOk 4 ⟨553, 557, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_194 :
    top_0_boxOk 4 ⟨557, 561, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_195 :
    top_0_boxOk 4 ⟨561, 565, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_196 :
    top_0_boxOk 4 ⟨565, 569, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_197 :
    top_0_boxOk 4 ⟨569, 573, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_198 :
    top_0_boxOk 4 ⟨573, 577, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_199 :
    top_0_boxOk 4 ⟨577, 581, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_200 :
    top_0_boxOk 4 ⟨581, 585, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_201 :
    top_0_boxOk 4 ⟨585, 589, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_202 :
    top_0_boxOk 4 ⟨589, 593, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_203 :
    top_0_boxOk 4 ⟨593, 597, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_204 :
    top_0_boxOk 4 ⟨597, 601, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_205 :
    top_0_boxOk 4 ⟨601, 605, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_206 :
    top_0_boxOk 4 ⟨605, 609, 64, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_207 :
    top_0_boxOk 4 ⟨609, 617, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_208 :
    top_0_boxOk 4 ⟨617, 625, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_209 :
    top_0_boxOk 4 ⟨625, 633, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_210 :
    top_0_boxOk 4 ⟨633, 641, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_211 :
    top_0_boxOk 4 ⟨641, 649, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_212 :
    top_0_boxOk 4 ⟨649, 657, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_213 :
    top_0_boxOk 4 ⟨657, 665, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_214 :
    top_0_boxOk 4 ⟨665, 673, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_215 :
    top_0_boxOk 4 ⟨673, 681, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_216 :
    top_0_boxOk 4 ⟨681, 689, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_217 :
    top_0_boxOk 4 ⟨689, 697, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_218 :
    top_0_boxOk 4 ⟨697, 705, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_219 :
    top_0_boxOk 4 ⟨705, 713, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_220 :
    top_0_boxOk 4 ⟨713, 721, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_221 :
    top_0_boxOk 4 ⟨721, 729, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_222 :
    top_0_boxOk 4 ⟨729, 737, 64, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_223 :
    top_0_boxOk 4 ⟨737, 745, 64, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_224 :
    top_0_boxOk 4 ⟨745, 761, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_225 :
    top_0_boxOk 4 ⟨761, 777, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_226 :
    top_0_boxOk 4 ⟨777, 793, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_227 :
    top_0_boxOk 4 ⟨793, 809, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_228 :
    top_0_boxOk 4 ⟨809, 825, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_229 :
    top_0_boxOk 4 ⟨825, 841, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_230 :
    top_0_boxOk 4 ⟨841, 857, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_231 :
    top_0_boxOk 4 ⟨857, 873, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_232 :
    top_0_boxOk 4 ⟨873, 889, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_233 :
    top_0_boxOk 4 ⟨889, 905, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_234 :
    top_0_boxOk 4 ⟨905, 921, 64, 23, 6, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_235 :
    top_0_boxOk 4 ⟨921, 937, 64, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_236 :
    top_0_boxOk 4 ⟨937, 953, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_237 :
    top_0_boxOk 4 ⟨953, 969, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_238 :
    top_0_boxOk 4 ⟨969, 985, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_239 :
    top_0_boxOk 4 ⟨985, 1001, 64, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_240 :
    top_0_boxOk 4 ⟨1001, 1033, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_241 :
    top_0_boxOk 4 ⟨1033, 1065, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0_sp4_242 :
    top_0_boxOk 4 ⟨1065, 1097, 64, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_243 :
    top_0_boxOk 4 ⟨1097, 1129, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_244 :
    top_0_boxOk 4 ⟨1129, 1161, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_245 :
    top_0_boxOk 4 ⟨1161, 1193, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_246 :
    top_0_boxOk 4 ⟨1193, 1225, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_247 :
    top_0_boxOk 4 ⟨1225, 1257, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_248 :
    top_0_boxOk 4 ⟨1257, 1289, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_249 :
    top_0_boxOk 4 ⟨1289, 1321, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_250 :
    top_0_boxOk 4 ⟨1321, 1353, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_251 :
    top_0_boxOk 4 ⟨1353, 1385, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_252 :
    top_0_boxOk 4 ⟨1385, 1417, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_253 :
    top_0_boxOk 4 ⟨1417, 1449, 64, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_254 :
    top_0_boxOk 4 ⟨1449, 1513, 64, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_255 :
    top_0_boxOk 4 ⟨1513, 1577, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_256 :
    top_0_boxOk 4 ⟨1577, 1641, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_257 :
    top_0_boxOk 4 ⟨1641, 1705, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_258 :
    top_0_boxOk 4 ⟨1705, 1769, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_259 :
    top_0_boxOk 4 ⟨1769, 1833, 64, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_260 :
    top_0_boxOk 4 ⟨1833, 1897, 64, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_261 :
    top_0_boxOk 4 ⟨1897, 1961, 64, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_262 :
    top_0_boxOk 4 ⟨1961, 2025, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_263 :
    top_0_boxOk 4 ⟨2025, 2089, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_264 :
    top_0_boxOk 4 ⟨2089, 2153, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_265 :
    top_0_boxOk 4 ⟨2153, 2217, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_266 :
    top_0_boxOk 4 ⟨2217, 2281, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_267 :
    top_0_boxOk 4 ⟨2281, 2409, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_268 :
    top_0_boxOk 4 ⟨2409, 2537, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_269 :
    top_0_boxOk 4 ⟨2537, 2665, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_270 :
    top_0_boxOk 4 ⟨2665, 2793, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_271 :
    top_0_boxOk 4 ⟨2793, 2921, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_272 :
    top_0_boxOk 4 ⟨2921, 3049, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_273 :
    top_0_boxOk 4 ⟨3049, 3177, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_274 :
    top_0_boxOk 4 ⟨3177, 3305, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_275 :
    top_0_boxOk 4 ⟨3305, 3433, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_276 :
    top_0_boxOk 4 ⟨3433, 3561, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_277 :
    top_0_boxOk 4 ⟨3561, 3689, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_278 :
    top_0_boxOk 4 ⟨3689, 3840, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0_m11 top_0_m11Col top_0_hsI
      4 60 1
      350 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0_m11 top_0_m11Col top_0_hsI
      4 60 1
      5 1 (top_0_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_59 <|
  hr
private theorem top_0_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0_m11 top_0_m11Col top_0_hsI
      4 60 1
      447 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0_m11 top_0_m11Col top_0_hsI
      4 60 1
      350 64 (top_0_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_119 <|
  hr
private theorem top_0_sp4_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0_m11 top_0_m11Col top_0_hsI
      4 60 1
      521 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0_m11 top_0_m11Col top_0_hsI
      4 60 1
      447 64 (top_0_sp4_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_179 <|
  hr
private theorem top_0_sp4_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0_m11 top_0_m11Col top_0_hsI
      4 60 1
      1001 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0_m11 top_0_m11Col top_0_hsI
      4 60 1
      521 64 (top_0_sp4_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_239 <|
  hr
private theorem top_0_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0_m11 top_0_m11Col top_0_hsI
      4 60 1
      1001 64 top_0_sp4_boxes_c4 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0_sp4_278 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem top_0_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0_m11 top_0_m11Col top_0_hsI
      4 60 1
      5 1 top_0_sp4_boxes = true :=
  top_0_sp4_ok_s0 <|
  top_0_sp4_ok_s1 <|
  top_0_sp4_ok_s2 <|
  top_0_sp4_ok_s3 <|
  top_0_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
