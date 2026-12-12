/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS41Core

/-!
# Single Spin Chunk 5 for `[0.50975, 0.51050] x [1.33, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `ltS41` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS41_sp12_0 :
    ltS41_boxOk 12 ⟨1664, 1665, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_1 :
    ltS41_boxOk 12 ⟨1665, 1666, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_2 :
    ltS41_boxOk 12 ⟨1666, 1667, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_3 :
    ltS41_boxOk 12 ⟨1667, 1668, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_4 :
    ltS41_boxOk 12 ⟨834, 835, 64, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_5 :
    ltS41_boxOk 12 ⟨835, 836, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_6 :
    ltS41_boxOk 12 ⟨836, 837, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_7 :
    ltS41_boxOk 12 ⟨837, 838, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_8 :
    ltS41_boxOk 12 ⟨838, 839, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_9 :
    ltS41_boxOk 12 ⟨839, 840, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_10 :
    ltS41_boxOk 12 ⟨840, 841, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_11 :
    ltS41_boxOk 12 ⟨841, 842, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_12 :
    ltS41_boxOk 12 ⟨842, 843, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_13 :
    ltS41_boxOk 12 ⟨843, 844, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_14 :
    ltS41_boxOk 12 ⟨844, 845, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_15 :
    ltS41_boxOk 12 ⟨845, 846, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_16 :
    ltS41_boxOk 12 ⟨846, 847, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_17 :
    ltS41_boxOk 12 ⟨847, 848, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_18 :
    ltS41_boxOk 12 ⟨848, 849, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_19 :
    ltS41_boxOk 12 ⟨849, 850, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_20 :
    ltS41_boxOk 12 ⟨850, 851, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_21 :
    ltS41_boxOk 12 ⟨851, 852, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_22 :
    ltS41_boxOk 12 ⟨852, 853, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_23 :
    ltS41_boxOk 12 ⟨853, 854, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_24 :
    ltS41_boxOk 12 ⟨854, 855, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_25 :
    ltS41_boxOk 12 ⟨855, 856, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_26 :
    ltS41_boxOk 12 ⟨856, 857, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_27 :
    ltS41_boxOk 12 ⟨857, 858, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_28 :
    ltS41_boxOk 12 ⟨858, 859, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_29 :
    ltS41_boxOk 12 ⟨859, 860, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_30 :
    ltS41_boxOk 12 ⟨860, 861, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_31 :
    ltS41_boxOk 12 ⟨861, 862, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_32 :
    ltS41_boxOk 12 ⟨862, 863, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_33 :
    ltS41_boxOk 12 ⟨863, 864, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_34 :
    ltS41_boxOk 12 ⟨432, 433, 32, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_35 :
    ltS41_boxOk 12 ⟨433, 434, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_36 :
    ltS41_boxOk 12 ⟨434, 435, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_37 :
    ltS41_boxOk 12 ⟨435, 436, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_38 :
    ltS41_boxOk 12 ⟨436, 437, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_39 :
    ltS41_boxOk 12 ⟨437, 438, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_40 :
    ltS41_boxOk 12 ⟨438, 439, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_41 :
    ltS41_boxOk 12 ⟨439, 440, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_42 :
    ltS41_boxOk 12 ⟨440, 441, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_43 :
    ltS41_boxOk 12 ⟨441, 442, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_44 :
    ltS41_boxOk 12 ⟨442, 443, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_45 :
    ltS41_boxOk 12 ⟨443, 444, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_46 :
    ltS41_boxOk 12 ⟨444, 445, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_47 :
    ltS41_boxOk 12 ⟨445, 446, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_48 :
    ltS41_boxOk 12 ⟨446, 447, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_49 :
    ltS41_boxOk 12 ⟨447, 448, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_50 :
    ltS41_boxOk 12 ⟨224, 225, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_51 :
    ltS41_boxOk 12 ⟨225, 226, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_52 :
    ltS41_boxOk 12 ⟨226, 227, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_53 :
    ltS41_boxOk 12 ⟨227, 228, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_54 :
    ltS41_boxOk 12 ⟨228, 229, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_55 :
    ltS41_boxOk 12 ⟨229, 230, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_56 :
    ltS41_boxOk 12 ⟨230, 231, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_57 :
    ltS41_boxOk 12 ⟨231, 232, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_58 :
    ltS41_boxOk 12 ⟨232, 233, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_59 :
    ltS41_boxOk 12 ⟨233, 234, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_60 :
    ltS41_boxOk 12 ⟨234, 235, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_61 :
    ltS41_boxOk 12 ⟨235, 236, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_62 :
    ltS41_boxOk 12 ⟨236, 237, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_63 :
    ltS41_boxOk 12 ⟨237, 238, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_64 :
    ltS41_boxOk 12 ⟨238, 239, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_65 :
    ltS41_boxOk 12 ⟨239, 241, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_66 :
    ltS41_boxOk 12 ⟨241, 243, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_67 :
    ltS41_boxOk 12 ⟨243, 245, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_68 :
    ltS41_boxOk 12 ⟨245, 247, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_69 :
    ltS41_boxOk 12 ⟨247, 249, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_70 :
    ltS41_boxOk 12 ⟨249, 251, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_71 :
    ltS41_boxOk 12 ⟨251, 253, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_72 :
    ltS41_boxOk 12 ⟨253, 255, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_73 :
    ltS41_boxOk 12 ⟨255, 257, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_74 :
    ltS41_boxOk 12 ⟨257, 259, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_75 :
    ltS41_boxOk 12 ⟨259, 261, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_76 :
    ltS41_boxOk 12 ⟨261, 263, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_77 :
    ltS41_boxOk 12 ⟨263, 265, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_78 :
    ltS41_boxOk 12 ⟨265, 267, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_79 :
    ltS41_boxOk 12 ⟨267, 269, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_80 :
    ltS41_boxOk 12 ⟨269, 273, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_81 :
    ltS41_boxOk 12 ⟨273, 277, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_82 :
    ltS41_boxOk 12 ⟨277, 281, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_83 :
    ltS41_boxOk 12 ⟨281, 285, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_84 :
    ltS41_boxOk 12 ⟨285, 289, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_85 :
    ltS41_boxOk 12 ⟨289, 293, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_86 :
    ltS41_boxOk 12 ⟨293, 297, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_87 :
    ltS41_boxOk 12 ⟨297, 301, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_88 :
    ltS41_boxOk 12 ⟨301, 305, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_89 :
    ltS41_boxOk 12 ⟨305, 309, 16, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_90 :
    ltS41_boxOk 12 ⟨309, 313, 16, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_91 :
    ltS41_boxOk 12 ⟨313, 317, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_92 :
    ltS41_boxOk 12 ⟨317, 321, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_93 :
    ltS41_boxOk 12 ⟨321, 329, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_94 :
    ltS41_boxOk 12 ⟨329, 337, 16, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_95 :
    ltS41_boxOk 12 ⟨337, 345, 16, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_96 :
    ltS41_boxOk 12 ⟨345, 353, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_97 :
    ltS41_boxOk 12 ⟨353, 361, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_98 :
    ltS41_boxOk 12 ⟨361, 369, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_99 :
    ltS41_boxOk 12 ⟨369, 377, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_100 :
    ltS41_boxOk 12 ⟨377, 385, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_101 :
    ltS41_boxOk 12 ⟨385, 393, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_102 :
    ltS41_boxOk 12 ⟨393, 401, 16, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_103 :
    ltS41_boxOk 12 ⟨401, 409, 16, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_104 :
    ltS41_boxOk 12 ⟨409, 417, 16, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_105 :
    ltS41_boxOk 12 ⟨417, 433, 16, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_106 :
    ltS41_boxOk 12 ⟨433, 449, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_107 :
    ltS41_boxOk 12 ⟨449, 465, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_108 :
    ltS41_boxOk 12 ⟨465, 481, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_109 :
    ltS41_boxOk 12 ⟨481, 497, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_110 :
    ltS41_boxOk 12 ⟨497, 513, 16, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_111 :
    ltS41_boxOk 12 ⟨513, 529, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_112 :
    ltS41_boxOk 12 ⟨529, 545, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_113 :
    ltS41_boxOk 12 ⟨545, 561, 16, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_114 :
    ltS41_boxOk 12 ⟨561, 577, 16, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_115 :
    ltS41_boxOk 12 ⟨577, 593, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_116 :
    ltS41_boxOk 12 ⟨593, 625, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_117 :
    ltS41_boxOk 12 ⟨625, 657, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_118 :
    ltS41_boxOk 12 ⟨657, 689, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_119 :
    ltS41_boxOk 12 ⟨689, 721, 16, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_120 :
    ltS41_boxOk 12 ⟨721, 753, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_121 :
    ltS41_boxOk 12 ⟨753, 785, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_122 :
    ltS41_boxOk 12 ⟨785, 817, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_123 :
    ltS41_boxOk 12 ⟨817, 849, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_124 :
    ltS41_boxOk 12 ⟨849, 881, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_125 :
    ltS41_boxOk 12 ⟨881, 913, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_126 :
    ltS41_boxOk 12 ⟨913, 960, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp12_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      12 60 1
      234 16 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      12 60 1
      13 1 (ltS41_sp12_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_59 <|
  hr
private theorem ltS41_sp12_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      12 60 1
      721 16 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      12 60 1
      234 16 (ltS41_sp12_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_119 <|
  hr
private theorem ltS41_sp12_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      12 60 1
      721 16 ltS41_sp12_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp12_126 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS41_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      12 60 1
      13 1 ltS41_sp12_boxes = true :=
  ltS41_sp12_ok_s0 <|
  ltS41_sp12_ok_s1 <|
  ltS41_sp12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
