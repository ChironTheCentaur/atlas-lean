/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS63Core

/-!
# Single Spin Chunk 5 for `[0.51590, 0.51620] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `ltS63` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS63_sp12_0 :
    ltS63_boxOk 12 ⟨1664, 1665, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_1 :
    ltS63_boxOk 12 ⟨1665, 1666, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_2 :
    ltS63_boxOk 12 ⟨1666, 1667, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_3 :
    ltS63_boxOk 12 ⟨1667, 1668, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_4 :
    ltS63_boxOk 12 ⟨1668, 1669, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_5 :
    ltS63_boxOk 12 ⟨1669, 1670, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_6 :
    ltS63_boxOk 12 ⟨1670, 1671, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_7 :
    ltS63_boxOk 12 ⟨1671, 1672, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_8 :
    ltS63_boxOk 12 ⟨836, 837, 64, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_9 :
    ltS63_boxOk 12 ⟨837, 838, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_10 :
    ltS63_boxOk 12 ⟨838, 839, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_11 :
    ltS63_boxOk 12 ⟨839, 840, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_12 :
    ltS63_boxOk 12 ⟨840, 841, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_13 :
    ltS63_boxOk 12 ⟨841, 842, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_14 :
    ltS63_boxOk 12 ⟨842, 843, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_15 :
    ltS63_boxOk 12 ⟨843, 844, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_16 :
    ltS63_boxOk 12 ⟨844, 845, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_17 :
    ltS63_boxOk 12 ⟨845, 846, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_18 :
    ltS63_boxOk 12 ⟨846, 847, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_19 :
    ltS63_boxOk 12 ⟨847, 848, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_20 :
    ltS63_boxOk 12 ⟨848, 849, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_21 :
    ltS63_boxOk 12 ⟨849, 850, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_22 :
    ltS63_boxOk 12 ⟨850, 851, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_23 :
    ltS63_boxOk 12 ⟨851, 852, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_24 :
    ltS63_boxOk 12 ⟨852, 853, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_25 :
    ltS63_boxOk 12 ⟨853, 854, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_26 :
    ltS63_boxOk 12 ⟨854, 855, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_27 :
    ltS63_boxOk 12 ⟨855, 856, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_28 :
    ltS63_boxOk 12 ⟨428, 429, 32, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_29 :
    ltS63_boxOk 12 ⟨429, 430, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_30 :
    ltS63_boxOk 12 ⟨430, 431, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_31 :
    ltS63_boxOk 12 ⟨431, 432, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_32 :
    ltS63_boxOk 12 ⟨432, 433, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_33 :
    ltS63_boxOk 12 ⟨433, 434, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_34 :
    ltS63_boxOk 12 ⟨434, 435, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_35 :
    ltS63_boxOk 12 ⟨435, 436, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_36 :
    ltS63_boxOk 12 ⟨436, 437, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_37 :
    ltS63_boxOk 12 ⟨437, 438, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_38 :
    ltS63_boxOk 12 ⟨438, 439, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_39 :
    ltS63_boxOk 12 ⟨439, 440, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_40 :
    ltS63_boxOk 12 ⟨440, 441, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_41 :
    ltS63_boxOk 12 ⟨441, 442, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_42 :
    ltS63_boxOk 12 ⟨442, 443, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_43 :
    ltS63_boxOk 12 ⟨443, 444, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_44 :
    ltS63_boxOk 12 ⟨444, 445, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_45 :
    ltS63_boxOk 12 ⟨445, 446, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_46 :
    ltS63_boxOk 12 ⟨446, 447, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_47 :
    ltS63_boxOk 12 ⟨447, 448, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_48 :
    ltS63_boxOk 12 ⟨448, 449, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_49 :
    ltS63_boxOk 12 ⟨449, 450, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_50 :
    ltS63_boxOk 12 ⟨450, 451, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_51 :
    ltS63_boxOk 12 ⟨451, 452, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_52 :
    ltS63_boxOk 12 ⟨452, 453, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_53 :
    ltS63_boxOk 12 ⟨453, 454, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_54 :
    ltS63_boxOk 12 ⟨227, 228, 16, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_55 :
    ltS63_boxOk 12 ⟨228, 229, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_56 :
    ltS63_boxOk 12 ⟨229, 230, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_57 :
    ltS63_boxOk 12 ⟨230, 231, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_58 :
    ltS63_boxOk 12 ⟨231, 232, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_59 :
    ltS63_boxOk 12 ⟨232, 233, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_60 :
    ltS63_boxOk 12 ⟨233, 234, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_61 :
    ltS63_boxOk 12 ⟨234, 235, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_62 :
    ltS63_boxOk 12 ⟨235, 236, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_63 :
    ltS63_boxOk 12 ⟨236, 237, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_64 :
    ltS63_boxOk 12 ⟨237, 238, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_65 :
    ltS63_boxOk 12 ⟨238, 239, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_66 :
    ltS63_boxOk 12 ⟨239, 240, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_67 :
    ltS63_boxOk 12 ⟨240, 241, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_68 :
    ltS63_boxOk 12 ⟨241, 242, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_69 :
    ltS63_boxOk 12 ⟨242, 243, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_70 :
    ltS63_boxOk 12 ⟨243, 244, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_71 :
    ltS63_boxOk 12 ⟨244, 245, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_72 :
    ltS63_boxOk 12 ⟨245, 246, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_73 :
    ltS63_boxOk 12 ⟨246, 247, 16, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_74 :
    ltS63_boxOk 12 ⟨247, 249, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_75 :
    ltS63_boxOk 12 ⟨249, 251, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_76 :
    ltS63_boxOk 12 ⟨251, 253, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_77 :
    ltS63_boxOk 12 ⟨253, 255, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_78 :
    ltS63_boxOk 12 ⟨255, 257, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_79 :
    ltS63_boxOk 12 ⟨257, 259, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_80 :
    ltS63_boxOk 12 ⟨259, 261, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_81 :
    ltS63_boxOk 12 ⟨261, 263, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_82 :
    ltS63_boxOk 12 ⟨263, 265, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_83 :
    ltS63_boxOk 12 ⟨265, 267, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_84 :
    ltS63_boxOk 12 ⟨267, 269, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_85 :
    ltS63_boxOk 12 ⟨269, 271, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_86 :
    ltS63_boxOk 12 ⟨271, 273, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_87 :
    ltS63_boxOk 12 ⟨273, 275, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_88 :
    ltS63_boxOk 12 ⟨275, 277, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_89 :
    ltS63_boxOk 12 ⟨277, 279, 16, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_90 :
    ltS63_boxOk 12 ⟨279, 283, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_91 :
    ltS63_boxOk 12 ⟨283, 287, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_92 :
    ltS63_boxOk 12 ⟨287, 291, 16, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_93 :
    ltS63_boxOk 12 ⟨291, 295, 16, 21, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_94 :
    ltS63_boxOk 12 ⟨295, 299, 16, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_95 :
    ltS63_boxOk 12 ⟨299, 303, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_96 :
    ltS63_boxOk 12 ⟨303, 307, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_97 :
    ltS63_boxOk 12 ⟨307, 311, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_98 :
    ltS63_boxOk 12 ⟨311, 315, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_99 :
    ltS63_boxOk 12 ⟨315, 319, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_100 :
    ltS63_boxOk 12 ⟨319, 323, 16, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_101 :
    ltS63_boxOk 12 ⟨323, 327, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_102 :
    ltS63_boxOk 12 ⟨327, 331, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_103 :
    ltS63_boxOk 12 ⟨331, 335, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_104 :
    ltS63_boxOk 12 ⟨335, 343, 16, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_105 :
    ltS63_boxOk 12 ⟨343, 351, 16, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_106 :
    ltS63_boxOk 12 ⟨351, 359, 16, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_107 :
    ltS63_boxOk 12 ⟨359, 367, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_108 :
    ltS63_boxOk 12 ⟨367, 375, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_109 :
    ltS63_boxOk 12 ⟨375, 383, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_110 :
    ltS63_boxOk 12 ⟨383, 391, 16, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_111 :
    ltS63_boxOk 12 ⟨391, 399, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_112 :
    ltS63_boxOk 12 ⟨399, 407, 16, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_113 :
    ltS63_boxOk 12 ⟨407, 415, 16, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_114 :
    ltS63_boxOk 12 ⟨415, 423, 16, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_115 :
    ltS63_boxOk 12 ⟨423, 431, 16, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_116 :
    ltS63_boxOk 12 ⟨431, 439, 16, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_117 :
    ltS63_boxOk 12 ⟨439, 447, 16, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_118 :
    ltS63_boxOk 12 ⟨447, 463, 16, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_119 :
    ltS63_boxOk 12 ⟨463, 479, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_120 :
    ltS63_boxOk 12 ⟨479, 495, 16, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_121 :
    ltS63_boxOk 12 ⟨495, 511, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_122 :
    ltS63_boxOk 12 ⟨511, 527, 16, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_123 :
    ltS63_boxOk 12 ⟨527, 543, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_124 :
    ltS63_boxOk 12 ⟨543, 559, 16, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_125 :
    ltS63_boxOk 12 ⟨559, 575, 16, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_126 :
    ltS63_boxOk 12 ⟨575, 591, 16, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_127 :
    ltS63_boxOk 12 ⟨591, 607, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_128 :
    ltS63_boxOk 12 ⟨607, 623, 16, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_129 :
    ltS63_boxOk 12 ⟨623, 639, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_130 :
    ltS63_boxOk 12 ⟨639, 655, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_131 :
    ltS63_boxOk 12 ⟨655, 687, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_132 :
    ltS63_boxOk 12 ⟨687, 719, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_133 :
    ltS63_boxOk 12 ⟨719, 751, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_134 :
    ltS63_boxOk 12 ⟨751, 783, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_135 :
    ltS63_boxOk 12 ⟨783, 815, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_136 :
    ltS63_boxOk 12 ⟨815, 847, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_137 :
    ltS63_boxOk 12 ⟨847, 879, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_138 :
    ltS63_boxOk 12 ⟨879, 911, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_139 :
    ltS63_boxOk 12 ⟨911, 960, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS63_sp12_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      12 60 1
      233 16 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      12 60 1
      13 1 (ltS63_sp12_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_59 <|
  hr
private theorem ltS63_sp12_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      12 60 1
      479 16 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      12 60 1
      233 16 (ltS63_sp12_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_119 <|
  hr
private theorem ltS63_sp12_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      12 60 1
      479 16 ltS63_sp12_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS63_sp12_139 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS63_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS63_m11 ltS63_m11Col ltS63_hsI
      12 60 1
      13 1 ltS63_sp12_boxes = true :=
  ltS63_sp12_ok_s0 <|
  ltS63_sp12_ok_s1 <|
  ltS63_sp12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
