/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab0bCore

/-!
# Single Spin Chunk 3 for `[0.51735, 0.51770] x [1.4250, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `top_0b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_0b_sp8_0 :
    top_0b_boxOk 8 ⟨2304, 2305, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_1 :
    top_0b_boxOk 8 ⟨2305, 2306, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_2 :
    top_0b_boxOk 8 ⟨1153, 1154, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_3 :
    top_0b_boxOk 8 ⟨1154, 1155, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_4 :
    top_0b_boxOk 8 ⟨1155, 1156, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_5 :
    top_0b_boxOk 8 ⟨1156, 1157, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_6 :
    top_0b_boxOk 8 ⟨1157, 1158, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_7 :
    top_0b_boxOk 8 ⟨579, 580, 64, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_8 :
    top_0b_boxOk 8 ⟨580, 581, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_9 :
    top_0b_boxOk 8 ⟨581, 582, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_10 :
    top_0b_boxOk 8 ⟨582, 583, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_11 :
    top_0b_boxOk 8 ⟨583, 584, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_12 :
    top_0b_boxOk 8 ⟨584, 585, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_13 :
    top_0b_boxOk 8 ⟨585, 586, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_14 :
    top_0b_boxOk 8 ⟨586, 587, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_15 :
    top_0b_boxOk 8 ⟨587, 588, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_16 :
    top_0b_boxOk 8 ⟨588, 589, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_17 :
    top_0b_boxOk 8 ⟨589, 590, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_18 :
    top_0b_boxOk 8 ⟨295, 296, 32, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_19 :
    top_0b_boxOk 8 ⟨296, 297, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_20 :
    top_0b_boxOk 8 ⟨297, 298, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_21 :
    top_0b_boxOk 8 ⟨298, 299, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_22 :
    top_0b_boxOk 8 ⟨299, 300, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_23 :
    top_0b_boxOk 8 ⟨300, 301, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_24 :
    top_0b_boxOk 8 ⟨301, 302, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_25 :
    top_0b_boxOk 8 ⟨302, 303, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_26 :
    top_0b_boxOk 8 ⟨303, 304, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_27 :
    top_0b_boxOk 8 ⟨304, 305, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_28 :
    top_0b_boxOk 8 ⟨305, 306, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_29 :
    top_0b_boxOk 8 ⟨306, 307, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_30 :
    top_0b_boxOk 8 ⟨307, 308, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_31 :
    top_0b_boxOk 8 ⟨308, 309, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_32 :
    top_0b_boxOk 8 ⟨309, 310, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_33 :
    top_0b_boxOk 8 ⟨310, 311, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_34 :
    top_0b_boxOk 8 ⟨311, 312, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_35 :
    top_0b_boxOk 8 ⟨312, 313, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_36 :
    top_0b_boxOk 8 ⟨313, 314, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_37 :
    top_0b_boxOk 8 ⟨314, 315, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_38 :
    top_0b_boxOk 8 ⟨315, 316, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_39 :
    top_0b_boxOk 8 ⟨316, 317, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_40 :
    top_0b_boxOk 8 ⟨317, 318, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_41 :
    top_0b_boxOk 8 ⟨318, 319, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_42 :
    top_0b_boxOk 8 ⟨319, 320, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_43 :
    top_0b_boxOk 8 ⟨320, 321, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_44 :
    top_0b_boxOk 8 ⟨321, 322, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_45 :
    top_0b_boxOk 8 ⟨322, 323, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_46 :
    top_0b_boxOk 8 ⟨323, 324, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_47 :
    top_0b_boxOk 8 ⟨324, 325, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_48 :
    top_0b_boxOk 8 ⟨325, 326, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_49 :
    top_0b_boxOk 8 ⟨326, 327, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_50 :
    top_0b_boxOk 8 ⟨327, 328, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_51 :
    top_0b_boxOk 8 ⟨328, 329, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_52 :
    top_0b_boxOk 8 ⟨329, 330, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_53 :
    top_0b_boxOk 8 ⟨330, 331, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_54 :
    top_0b_boxOk 8 ⟨331, 332, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_55 :
    top_0b_boxOk 8 ⟨332, 333, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_56 :
    top_0b_boxOk 8 ⟨333, 334, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_57 :
    top_0b_boxOk 8 ⟨334, 335, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_58 :
    top_0b_boxOk 8 ⟨335, 336, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_59 :
    top_0b_boxOk 8 ⟨336, 337, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_60 :
    top_0b_boxOk 8 ⟨337, 338, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_61 :
    top_0b_boxOk 8 ⟨338, 339, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_62 :
    top_0b_boxOk 8 ⟨339, 340, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_63 :
    top_0b_boxOk 8 ⟨340, 341, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_64 :
    top_0b_boxOk 8 ⟨341, 342, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_65 :
    top_0b_boxOk 8 ⟨342, 343, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_66 :
    top_0b_boxOk 8 ⟨343, 344, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_67 :
    top_0b_boxOk 8 ⟨344, 345, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_68 :
    top_0b_boxOk 8 ⟨345, 346, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_69 :
    top_0b_boxOk 8 ⟨346, 347, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_70 :
    top_0b_boxOk 8 ⟨347, 348, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_71 :
    top_0b_boxOk 8 ⟨348, 349, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_72 :
    top_0b_boxOk 8 ⟨349, 350, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_73 :
    top_0b_boxOk 8 ⟨350, 351, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_74 :
    top_0b_boxOk 8 ⟨351, 352, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_75 :
    top_0b_boxOk 8 ⟨352, 353, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_76 :
    top_0b_boxOk 8 ⟨353, 354, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_77 :
    top_0b_boxOk 8 ⟨354, 355, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_78 :
    top_0b_boxOk 8 ⟨355, 356, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_79 :
    top_0b_boxOk 8 ⟨356, 357, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_80 :
    top_0b_boxOk 8 ⟨357, 358, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_81 :
    top_0b_boxOk 8 ⟨358, 359, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_82 :
    top_0b_boxOk 8 ⟨359, 360, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_83 :
    top_0b_boxOk 8 ⟨360, 361, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_84 :
    top_0b_boxOk 8 ⟨361, 362, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_85 :
    top_0b_boxOk 8 ⟨362, 363, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_86 :
    top_0b_boxOk 8 ⟨363, 364, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_87 :
    top_0b_boxOk 8 ⟨364, 365, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_88 :
    top_0b_boxOk 8 ⟨365, 366, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_89 :
    top_0b_boxOk 8 ⟨366, 367, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_90 :
    top_0b_boxOk 8 ⟨367, 368, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_91 :
    top_0b_boxOk 8 ⟨368, 369, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_92 :
    top_0b_boxOk 8 ⟨369, 370, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_93 :
    top_0b_boxOk 8 ⟨370, 371, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_94 :
    top_0b_boxOk 8 ⟨371, 372, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_95 :
    top_0b_boxOk 8 ⟨372, 373, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_96 :
    top_0b_boxOk 8 ⟨373, 375, 32, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_97 :
    top_0b_boxOk 8 ⟨375, 377, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_98 :
    top_0b_boxOk 8 ⟨377, 379, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_99 :
    top_0b_boxOk 8 ⟨379, 381, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_100 :
    top_0b_boxOk 8 ⟨381, 383, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_101 :
    top_0b_boxOk 8 ⟨383, 385, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_102 :
    top_0b_boxOk 8 ⟨385, 387, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_103 :
    top_0b_boxOk 8 ⟨387, 389, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_104 :
    top_0b_boxOk 8 ⟨389, 391, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_105 :
    top_0b_boxOk 8 ⟨391, 393, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_106 :
    top_0b_boxOk 8 ⟨393, 395, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_107 :
    top_0b_boxOk 8 ⟨395, 397, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_108 :
    top_0b_boxOk 8 ⟨397, 399, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_109 :
    top_0b_boxOk 8 ⟨399, 401, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_110 :
    top_0b_boxOk 8 ⟨401, 403, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_111 :
    top_0b_boxOk 8 ⟨403, 407, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_112 :
    top_0b_boxOk 8 ⟨407, 411, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_113 :
    top_0b_boxOk 8 ⟨411, 415, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_114 :
    top_0b_boxOk 8 ⟨415, 419, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_115 :
    top_0b_boxOk 8 ⟨419, 423, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_116 :
    top_0b_boxOk 8 ⟨423, 427, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_117 :
    top_0b_boxOk 8 ⟨427, 431, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_118 :
    top_0b_boxOk 8 ⟨431, 435, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_119 :
    top_0b_boxOk 8 ⟨435, 439, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_120 :
    top_0b_boxOk 8 ⟨439, 443, 32, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_121 :
    top_0b_boxOk 8 ⟨443, 447, 32, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_122 :
    top_0b_boxOk 8 ⟨447, 451, 32, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_123 :
    top_0b_boxOk 8 ⟨451, 455, 32, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_124 :
    top_0b_boxOk 8 ⟨455, 459, 32, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_125 :
    top_0b_boxOk 8 ⟨459, 467, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_126 :
    top_0b_boxOk 8 ⟨467, 475, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_127 :
    top_0b_boxOk 8 ⟨475, 483, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_128 :
    top_0b_boxOk 8 ⟨483, 491, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_129 :
    top_0b_boxOk 8 ⟨491, 499, 32, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_130 :
    top_0b_boxOk 8 ⟨499, 507, 32, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_131 :
    top_0b_boxOk 8 ⟨507, 515, 32, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_132 :
    top_0b_boxOk 8 ⟨515, 523, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_133 :
    top_0b_boxOk 8 ⟨523, 531, 32, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_134 :
    top_0b_boxOk 8 ⟨531, 539, 32, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_135 :
    top_0b_boxOk 8 ⟨539, 547, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_136 :
    top_0b_boxOk 8 ⟨547, 555, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_137 :
    top_0b_boxOk 8 ⟨555, 563, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_138 :
    top_0b_boxOk 8 ⟨563, 571, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_139 :
    top_0b_boxOk 8 ⟨571, 587, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_140 :
    top_0b_boxOk 8 ⟨587, 603, 32, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_141 :
    top_0b_boxOk 8 ⟨603, 619, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_142 :
    top_0b_boxOk 8 ⟨619, 635, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_143 :
    top_0b_boxOk 8 ⟨635, 651, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_144 :
    top_0b_boxOk 8 ⟨651, 667, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_145 :
    top_0b_boxOk 8 ⟨667, 683, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_146 :
    top_0b_boxOk 8 ⟨683, 699, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_147 :
    top_0b_boxOk 8 ⟨699, 715, 32, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_148 :
    top_0b_boxOk 8 ⟨715, 731, 32, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_149 :
    top_0b_boxOk 8 ⟨731, 747, 32, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_150 :
    top_0b_boxOk 8 ⟨747, 763, 32, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_151 :
    top_0b_boxOk 8 ⟨763, 779, 32, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_152 :
    top_0b_boxOk 8 ⟨779, 811, 32, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_153 :
    top_0b_boxOk 8 ⟨811, 843, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_154 :
    top_0b_boxOk 8 ⟨843, 875, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_155 :
    top_0b_boxOk 8 ⟨875, 907, 32, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_156 :
    top_0b_boxOk 8 ⟨907, 939, 32, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_157 :
    top_0b_boxOk 8 ⟨939, 971, 32, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_158 :
    top_0b_boxOk 8 ⟨971, 1003, 32, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_159 :
    top_0b_boxOk 8 ⟨1003, 1035, 32, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_160 :
    top_0b_boxOk 8 ⟨1035, 1067, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_161 :
    top_0b_boxOk 8 ⟨1067, 1099, 32, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_162 :
    top_0b_boxOk 8 ⟨1099, 1131, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_163 :
    top_0b_boxOk 8 ⟨1131, 1163, 32, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_164 :
    top_0b_boxOk 8 ⟨1163, 1227, 32, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_165 :
    top_0b_boxOk 8 ⟨1227, 1291, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_166 :
    top_0b_boxOk 8 ⟨1291, 1355, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_167 :
    top_0b_boxOk 8 ⟨1355, 1419, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_168 :
    top_0b_boxOk 8 ⟨1419, 1483, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_169 :
    top_0b_boxOk 8 ⟨1483, 1547, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_170 :
    top_0b_boxOk 8 ⟨1547, 1611, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_171 :
    top_0b_boxOk 8 ⟨1611, 1675, 32, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_172 :
    top_0b_boxOk 8 ⟨1675, 1739, 32, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_173 :
    top_0b_boxOk 8 ⟨1739, 1803, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_174 :
    top_0b_boxOk 8 ⟨1803, 1920, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_0b_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      8 60 1
      337 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      8 60 1
      9 1 (top_0b_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_59 <|
  hr
private theorem top_0b_sp8_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      8 60 1
      439 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      8 60 1
      337 32 (top_0b_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_119 <|
  hr
private theorem top_0b_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      8 60 1
      439 32 top_0b_sp8_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_0b_sp8_174 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem top_0b_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_0b_m11 top_0b_m11Col top_0b_hsI
      8 60 1
      9 1 top_0b_sp8_boxes = true :=
  top_0b_sp8_ok_s0 <|
  top_0b_sp8_ok_s1 <|
  top_0b_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
