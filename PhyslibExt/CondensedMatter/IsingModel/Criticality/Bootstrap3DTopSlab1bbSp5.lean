/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1bbCore

/-!
# Single-Correlator Spinning Continuum Chunk 5 for `[0.518225, 0.5184] × [1.4250, ∞)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `top_1bb` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_1bb_sp12_0 :
    top_1bb_boxOk 12 ⟨1664, 1665, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_1 :
    top_1bb_boxOk 12 ⟨1665, 1666, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_2 :
    top_1bb_boxOk 12 ⟨1666, 1667, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_3 :
    top_1bb_boxOk 12 ⟨1667, 1668, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_4 :
    top_1bb_boxOk 12 ⟨1668, 1669, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_5 :
    top_1bb_boxOk 12 ⟨1669, 1670, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_6 :
    top_1bb_boxOk 12 ⟨1670, 1671, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_7 :
    top_1bb_boxOk 12 ⟨1671, 1672, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_8 :
    top_1bb_boxOk 12 ⟨1672, 1673, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_9 :
    top_1bb_boxOk 12 ⟨1673, 1674, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_10 :
    top_1bb_boxOk 12 ⟨837, 838, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_11 :
    top_1bb_boxOk 12 ⟨838, 839, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_12 :
    top_1bb_boxOk 12 ⟨839, 840, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_13 :
    top_1bb_boxOk 12 ⟨840, 841, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_14 :
    top_1bb_boxOk 12 ⟨841, 842, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_15 :
    top_1bb_boxOk 12 ⟨842, 843, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_16 :
    top_1bb_boxOk 12 ⟨843, 844, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_17 :
    top_1bb_boxOk 12 ⟨844, 845, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_18 :
    top_1bb_boxOk 12 ⟨845, 846, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_19 :
    top_1bb_boxOk 12 ⟨846, 847, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_20 :
    top_1bb_boxOk 12 ⟨847, 848, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_21 :
    top_1bb_boxOk 12 ⟨848, 849, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_22 :
    top_1bb_boxOk 12 ⟨849, 850, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_23 :
    top_1bb_boxOk 12 ⟨850, 851, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_24 :
    top_1bb_boxOk 12 ⟨851, 852, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_25 :
    top_1bb_boxOk 12 ⟨852, 853, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_26 :
    top_1bb_boxOk 12 ⟨853, 854, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_27 :
    top_1bb_boxOk 12 ⟨854, 855, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_28 :
    top_1bb_boxOk 12 ⟨855, 856, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_29 :
    top_1bb_boxOk 12 ⟨856, 857, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_30 :
    top_1bb_boxOk 12 ⟨857, 858, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_31 :
    top_1bb_boxOk 12 ⟨429, 430, 32, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_32 :
    top_1bb_boxOk 12 ⟨430, 431, 32, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_33 :
    top_1bb_boxOk 12 ⟨431, 432, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_34 :
    top_1bb_boxOk 12 ⟨432, 433, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_35 :
    top_1bb_boxOk 12 ⟨433, 434, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_36 :
    top_1bb_boxOk 12 ⟨434, 435, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_37 :
    top_1bb_boxOk 12 ⟨435, 436, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_38 :
    top_1bb_boxOk 12 ⟨436, 437, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_39 :
    top_1bb_boxOk 12 ⟨437, 438, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_40 :
    top_1bb_boxOk 12 ⟨438, 439, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_41 :
    top_1bb_boxOk 12 ⟨439, 440, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_42 :
    top_1bb_boxOk 12 ⟨440, 441, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_43 :
    top_1bb_boxOk 12 ⟨441, 442, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_44 :
    top_1bb_boxOk 12 ⟨442, 443, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_45 :
    top_1bb_boxOk 12 ⟨443, 444, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_46 :
    top_1bb_boxOk 12 ⟨444, 445, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_47 :
    top_1bb_boxOk 12 ⟨445, 446, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_48 :
    top_1bb_boxOk 12 ⟨446, 447, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_49 :
    top_1bb_boxOk 12 ⟨447, 448, 32, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_50 :
    top_1bb_boxOk 12 ⟨448, 449, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_51 :
    top_1bb_boxOk 12 ⟨449, 450, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_52 :
    top_1bb_boxOk 12 ⟨450, 451, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_53 :
    top_1bb_boxOk 12 ⟨451, 452, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_54 :
    top_1bb_boxOk 12 ⟨452, 453, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_55 :
    top_1bb_boxOk 12 ⟨453, 454, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_56 :
    top_1bb_boxOk 12 ⟨454, 455, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_57 :
    top_1bb_boxOk 12 ⟨455, 456, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_58 :
    top_1bb_boxOk 12 ⟨456, 457, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_59 :
    top_1bb_boxOk 12 ⟨457, 458, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_60 :
    top_1bb_boxOk 12 ⟨229, 230, 16, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_61 :
    top_1bb_boxOk 12 ⟨230, 231, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_62 :
    top_1bb_boxOk 12 ⟨231, 232, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_63 :
    top_1bb_boxOk 12 ⟨232, 233, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_64 :
    top_1bb_boxOk 12 ⟨233, 234, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_65 :
    top_1bb_boxOk 12 ⟨234, 235, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_66 :
    top_1bb_boxOk 12 ⟨235, 236, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_67 :
    top_1bb_boxOk 12 ⟨236, 237, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_68 :
    top_1bb_boxOk 12 ⟨237, 238, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_69 :
    top_1bb_boxOk 12 ⟨238, 239, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_70 :
    top_1bb_boxOk 12 ⟨239, 240, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_71 :
    top_1bb_boxOk 12 ⟨240, 241, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_72 :
    top_1bb_boxOk 12 ⟨241, 242, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_73 :
    top_1bb_boxOk 12 ⟨242, 243, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_74 :
    top_1bb_boxOk 12 ⟨243, 244, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_75 :
    top_1bb_boxOk 12 ⟨244, 245, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_76 :
    top_1bb_boxOk 12 ⟨245, 246, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_77 :
    top_1bb_boxOk 12 ⟨246, 247, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_78 :
    top_1bb_boxOk 12 ⟨247, 248, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_79 :
    top_1bb_boxOk 12 ⟨124, 125, 8, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_80 :
    top_1bb_boxOk 12 ⟨125, 126, 8, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_81 :
    top_1bb_boxOk 12 ⟨126, 127, 8, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_82 :
    top_1bb_boxOk 12 ⟨127, 128, 8, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_83 :
    top_1bb_boxOk 12 ⟨128, 129, 8, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_84 :
    top_1bb_boxOk 12 ⟨129, 130, 8, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_85 :
    top_1bb_boxOk 12 ⟨130, 131, 8, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_86 :
    top_1bb_boxOk 12 ⟨131, 132, 8, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_87 :
    top_1bb_boxOk 12 ⟨132, 133, 8, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_88 :
    top_1bb_boxOk 12 ⟨133, 134, 8, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_89 :
    top_1bb_boxOk 12 ⟨134, 135, 8, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_90 :
    top_1bb_boxOk 12 ⟨135, 136, 8, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_91 :
    top_1bb_boxOk 12 ⟨136, 137, 8, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_92 :
    top_1bb_boxOk 12 ⟨137, 138, 8, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_93 :
    top_1bb_boxOk 12 ⟨69, 70, 4, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_94 :
    top_1bb_boxOk 12 ⟨70, 71, 4, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_95 :
    top_1bb_boxOk 12 ⟨71, 72, 4, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_96 :
    top_1bb_boxOk 12 ⟨72, 73, 4, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_97 :
    top_1bb_boxOk 12 ⟨73, 74, 4, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_98 :
    top_1bb_boxOk 12 ⟨74, 75, 4, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_99 :
    top_1bb_boxOk 12 ⟨75, 76, 4, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_100 :
    top_1bb_boxOk 12 ⟨76, 77, 4, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_101 :
    top_1bb_boxOk 12 ⟨77, 78, 4, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_102 :
    top_1bb_boxOk 12 ⟨78, 79, 4, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_103 :
    top_1bb_boxOk 12 ⟨79, 80, 4, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_104 :
    top_1bb_boxOk 12 ⟨80, 81, 4, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_105 :
    top_1bb_boxOk 12 ⟨81, 82, 4, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_106 :
    top_1bb_boxOk 12 ⟨41, 42, 2, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_107 :
    top_1bb_boxOk 12 ⟨42, 43, 2, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_108 :
    top_1bb_boxOk 12 ⟨43, 44, 2, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_109 :
    top_1bb_boxOk 12 ⟨44, 45, 2, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_110 :
    top_1bb_boxOk 12 ⟨45, 46, 2, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_111 :
    top_1bb_boxOk 12 ⟨46, 47, 2, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_112 :
    top_1bb_boxOk 12 ⟨47, 48, 2, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_113 :
    top_1bb_boxOk 12 ⟨48, 49, 2, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_114 :
    top_1bb_boxOk 12 ⟨49, 50, 2, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_115 :
    top_1bb_boxOk 12 ⟨50, 51, 2, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_116 :
    top_1bb_boxOk 12 ⟨51, 52, 2, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_117 :
    top_1bb_boxOk 12 ⟨52, 53, 2, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_118 :
    top_1bb_boxOk 12 ⟨53, 55, 2, 17, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_119 :
    top_1bb_boxOk 12 ⟨55, 57, 2, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_120 :
    top_1bb_boxOk 12 ⟨57, 59, 2, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_121 :
    top_1bb_boxOk 12 ⟨59, 61, 2, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_122 :
    top_1bb_boxOk 12 ⟨61, 63, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_123 :
    top_1bb_boxOk 12 ⟨63, 65, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_124 :
    top_1bb_boxOk 12 ⟨65, 67, 2, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_125 :
    top_1bb_boxOk 12 ⟨67, 69, 2, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_126 :
    top_1bb_boxOk 12 ⟨69, 71, 2, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_127 :
    top_1bb_boxOk 12 ⟨71, 73, 2, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_128 :
    top_1bb_boxOk 12 ⟨73, 75, 2, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_129 :
    top_1bb_boxOk 12 ⟨75, 77, 2, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_130 :
    top_1bb_boxOk 12 ⟨77, 81, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_131 :
    top_1bb_boxOk 12 ⟨81, 85, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_132 :
    top_1bb_boxOk 12 ⟨85, 89, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_133 :
    top_1bb_boxOk 12 ⟨89, 93, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_134 :
    top_1bb_boxOk 12 ⟨93, 97, 2, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_135 :
    top_1bb_boxOk 12 ⟨97, 101, 2, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_136 :
    top_1bb_boxOk 12 ⟨101, 105, 2, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_137 :
    top_1bb_boxOk 12 ⟨105, 109, 2, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_138 :
    top_1bb_boxOk 12 ⟨109, 113, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_139 :
    top_1bb_boxOk 12 ⟨113, 120, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp12_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      12 60 1
      458 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      12 60 1
      13 1 (top_1bb_sp12_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_59 <|
  hr
private theorem top_1bb_sp12_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      12 60 1
      57 2 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      12 60 1
      458 32 (top_1bb_sp12_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_119 <|
  hr
private theorem top_1bb_sp12_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      12 60 1
      57 2 top_1bb_sp12_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp12_139 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem top_1bb_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      12 60 1
      13 1 top_1bb_sp12_boxes = true :=
  top_1bb_sp12_ok_s0 <|
  top_1bb_sp12_ok_s1 <|
  top_1bb_sp12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
