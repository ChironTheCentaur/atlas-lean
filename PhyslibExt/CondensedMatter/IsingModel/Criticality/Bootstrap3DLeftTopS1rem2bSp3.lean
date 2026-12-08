/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem2bCore

/-!
# Single Spin Chunk 3 for `[0.5028125, 0.5030] x [1.15, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS1rem2b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1rem2b_sp8_0 :
    ltS1rem2b_boxOk 8 ⟨4608, 4609, 512, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_1 :
    ltS1rem2b_boxOk 8 ⟨4609, 4610, 512, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_2 :
    ltS1rem2b_boxOk 8 ⟨2305, 2306, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_3 :
    ltS1rem2b_boxOk 8 ⟨2306, 2307, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_4 :
    ltS1rem2b_boxOk 8 ⟨2307, 2308, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_5 :
    ltS1rem2b_boxOk 8 ⟨2308, 2309, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_6 :
    ltS1rem2b_boxOk 8 ⟨2309, 2310, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_7 :
    ltS1rem2b_boxOk 8 ⟨1155, 1156, 128, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_8 :
    ltS1rem2b_boxOk 8 ⟨1156, 1157, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_9 :
    ltS1rem2b_boxOk 8 ⟨1157, 1158, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_10 :
    ltS1rem2b_boxOk 8 ⟨1158, 1159, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_11 :
    ltS1rem2b_boxOk 8 ⟨1159, 1160, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_12 :
    ltS1rem2b_boxOk 8 ⟨1160, 1161, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_13 :
    ltS1rem2b_boxOk 8 ⟨1161, 1162, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_14 :
    ltS1rem2b_boxOk 8 ⟨1162, 1163, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_15 :
    ltS1rem2b_boxOk 8 ⟨1163, 1164, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_16 :
    ltS1rem2b_boxOk 8 ⟨1164, 1165, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_17 :
    ltS1rem2b_boxOk 8 ⟨1165, 1166, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_18 :
    ltS1rem2b_boxOk 8 ⟨583, 584, 64, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_19 :
    ltS1rem2b_boxOk 8 ⟨584, 585, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_20 :
    ltS1rem2b_boxOk 8 ⟨585, 586, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_21 :
    ltS1rem2b_boxOk 8 ⟨586, 587, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_22 :
    ltS1rem2b_boxOk 8 ⟨587, 588, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_23 :
    ltS1rem2b_boxOk 8 ⟨588, 589, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_24 :
    ltS1rem2b_boxOk 8 ⟨589, 590, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_25 :
    ltS1rem2b_boxOk 8 ⟨590, 591, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_26 :
    ltS1rem2b_boxOk 8 ⟨591, 592, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_27 :
    ltS1rem2b_boxOk 8 ⟨592, 593, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_28 :
    ltS1rem2b_boxOk 8 ⟨593, 594, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_29 :
    ltS1rem2b_boxOk 8 ⟨594, 595, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_30 :
    ltS1rem2b_boxOk 8 ⟨595, 596, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_31 :
    ltS1rem2b_boxOk 8 ⟨298, 299, 32, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_32 :
    ltS1rem2b_boxOk 8 ⟨299, 300, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_33 :
    ltS1rem2b_boxOk 8 ⟨300, 301, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_34 :
    ltS1rem2b_boxOk 8 ⟨301, 302, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_35 :
    ltS1rem2b_boxOk 8 ⟨302, 303, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_36 :
    ltS1rem2b_boxOk 8 ⟨303, 304, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_37 :
    ltS1rem2b_boxOk 8 ⟨304, 305, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_38 :
    ltS1rem2b_boxOk 8 ⟨305, 306, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_39 :
    ltS1rem2b_boxOk 8 ⟨306, 307, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_40 :
    ltS1rem2b_boxOk 8 ⟨307, 308, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_41 :
    ltS1rem2b_boxOk 8 ⟨308, 309, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_42 :
    ltS1rem2b_boxOk 8 ⟨309, 310, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_43 :
    ltS1rem2b_boxOk 8 ⟨310, 311, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_44 :
    ltS1rem2b_boxOk 8 ⟨311, 312, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_45 :
    ltS1rem2b_boxOk 8 ⟨312, 313, 32, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_46 :
    ltS1rem2b_boxOk 8 ⟨313, 315, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_47 :
    ltS1rem2b_boxOk 8 ⟨315, 317, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_48 :
    ltS1rem2b_boxOk 8 ⟨317, 319, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_49 :
    ltS1rem2b_boxOk 8 ⟨319, 321, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_50 :
    ltS1rem2b_boxOk 8 ⟨321, 323, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_51 :
    ltS1rem2b_boxOk 8 ⟨323, 325, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_52 :
    ltS1rem2b_boxOk 8 ⟨325, 327, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_53 :
    ltS1rem2b_boxOk 8 ⟨327, 329, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_54 :
    ltS1rem2b_boxOk 8 ⟨329, 331, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_55 :
    ltS1rem2b_boxOk 8 ⟨331, 333, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_56 :
    ltS1rem2b_boxOk 8 ⟨333, 335, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_57 :
    ltS1rem2b_boxOk 8 ⟨335, 337, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_58 :
    ltS1rem2b_boxOk 8 ⟨337, 339, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_59 :
    ltS1rem2b_boxOk 8 ⟨339, 341, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_60 :
    ltS1rem2b_boxOk 8 ⟨341, 343, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_61 :
    ltS1rem2b_boxOk 8 ⟨343, 345, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_62 :
    ltS1rem2b_boxOk 8 ⟨345, 349, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_63 :
    ltS1rem2b_boxOk 8 ⟨349, 353, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_64 :
    ltS1rem2b_boxOk 8 ⟨353, 357, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_65 :
    ltS1rem2b_boxOk 8 ⟨357, 361, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_66 :
    ltS1rem2b_boxOk 8 ⟨361, 365, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_67 :
    ltS1rem2b_boxOk 8 ⟨365, 369, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_68 :
    ltS1rem2b_boxOk 8 ⟨369, 373, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_69 :
    ltS1rem2b_boxOk 8 ⟨373, 377, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_70 :
    ltS1rem2b_boxOk 8 ⟨377, 381, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_71 :
    ltS1rem2b_boxOk 8 ⟨381, 385, 32, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_72 :
    ltS1rem2b_boxOk 8 ⟨385, 389, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_73 :
    ltS1rem2b_boxOk 8 ⟨389, 393, 32, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_74 :
    ltS1rem2b_boxOk 8 ⟨393, 397, 32, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_75 :
    ltS1rem2b_boxOk 8 ⟨397, 401, 32, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_76 :
    ltS1rem2b_boxOk 8 ⟨401, 405, 32, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_77 :
    ltS1rem2b_boxOk 8 ⟨405, 409, 32, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_78 :
    ltS1rem2b_boxOk 8 ⟨409, 417, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_79 :
    ltS1rem2b_boxOk 8 ⟨417, 425, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_80 :
    ltS1rem2b_boxOk 8 ⟨425, 433, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_81 :
    ltS1rem2b_boxOk 8 ⟨433, 441, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_82 :
    ltS1rem2b_boxOk 8 ⟨441, 449, 32, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_83 :
    ltS1rem2b_boxOk 8 ⟨449, 457, 32, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_84 :
    ltS1rem2b_boxOk 8 ⟨457, 465, 32, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_85 :
    ltS1rem2b_boxOk 8 ⟨465, 473, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_86 :
    ltS1rem2b_boxOk 8 ⟨473, 481, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_87 :
    ltS1rem2b_boxOk 8 ⟨481, 489, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_88 :
    ltS1rem2b_boxOk 8 ⟨489, 497, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_89 :
    ltS1rem2b_boxOk 8 ⟨497, 505, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_90 :
    ltS1rem2b_boxOk 8 ⟨505, 513, 32, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_91 :
    ltS1rem2b_boxOk 8 ⟨513, 529, 32, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_92 :
    ltS1rem2b_boxOk 8 ⟨529, 545, 32, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_93 :
    ltS1rem2b_boxOk 8 ⟨545, 561, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_94 :
    ltS1rem2b_boxOk 8 ⟨561, 577, 32, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_95 :
    ltS1rem2b_boxOk 8 ⟨577, 593, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_96 :
    ltS1rem2b_boxOk 8 ⟨593, 609, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_97 :
    ltS1rem2b_boxOk 8 ⟨609, 625, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_98 :
    ltS1rem2b_boxOk 8 ⟨625, 641, 32, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_99 :
    ltS1rem2b_boxOk 8 ⟨641, 657, 32, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_100 :
    ltS1rem2b_boxOk 8 ⟨657, 673, 32, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_101 :
    ltS1rem2b_boxOk 8 ⟨673, 689, 32, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_102 :
    ltS1rem2b_boxOk 8 ⟨689, 721, 32, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_103 :
    ltS1rem2b_boxOk 8 ⟨721, 753, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_104 :
    ltS1rem2b_boxOk 8 ⟨753, 785, 32, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_105 :
    ltS1rem2b_boxOk 8 ⟨785, 817, 32, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_106 :
    ltS1rem2b_boxOk 8 ⟨817, 849, 32, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_107 :
    ltS1rem2b_boxOk 8 ⟨849, 881, 32, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_108 :
    ltS1rem2b_boxOk 8 ⟨881, 913, 32, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_109 :
    ltS1rem2b_boxOk 8 ⟨913, 945, 32, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_110 :
    ltS1rem2b_boxOk 8 ⟨945, 977, 32, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_111 :
    ltS1rem2b_boxOk 8 ⟨977, 1009, 32, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_112 :
    ltS1rem2b_boxOk 8 ⟨1009, 1073, 32, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_113 :
    ltS1rem2b_boxOk 8 ⟨1073, 1137, 32, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_114 :
    ltS1rem2b_boxOk 8 ⟨1137, 1201, 32, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_115 :
    ltS1rem2b_boxOk 8 ⟨1201, 1265, 32, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_116 :
    ltS1rem2b_boxOk 8 ⟨1265, 1329, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_117 :
    ltS1rem2b_boxOk 8 ⟨1329, 1393, 32, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_118 :
    ltS1rem2b_boxOk 8 ⟨1393, 1457, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_119 :
    ltS1rem2b_boxOk 8 ⟨1457, 1521, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_120 :
    ltS1rem2b_boxOk 8 ⟨1521, 1585, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_121 :
    ltS1rem2b_boxOk 8 ⟨1585, 1713, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_122 :
    ltS1rem2b_boxOk 8 ⟨3426, 3633, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_123 :
    ltS1rem2b_boxOk 8 ⟨3633, 3840, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2b_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      8 60 1
      341 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      8 60 1
      9 1 (ltS1rem2b_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_59 <|
  hr
private theorem ltS1rem2b_sp8_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      8 60 1
      1521 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      8 60 1
      341 32 (ltS1rem2b_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_119 <|
  hr
private theorem ltS1rem2b_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      8 60 1
      1521 32 ltS1rem2b_sp8_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2b_sp8_123 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1rem2b_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2b_m11 ltS1rem2b_m11Col ltS1rem2b_hsI
      8 60 1
      9 1 ltS1rem2b_sp8_boxes = true :=
  ltS1rem2b_sp8_ok_s0 <|
  ltS1rem2b_sp8_ok_s1 <|
  ltS1rem2b_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
