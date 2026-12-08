/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS23Core

/-!
# Single Spin Chunk 5 for `[0.5044, 0.5048] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `ltS23` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS23_sp12_0 :
    ltS23_boxOk 12 ⟨3328, 3329, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_1 :
    ltS23_boxOk 12 ⟨3329, 3330, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_2 :
    ltS23_boxOk 12 ⟨1665, 1666, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_3 :
    ltS23_boxOk 12 ⟨1666, 1667, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_4 :
    ltS23_boxOk 12 ⟨1667, 1668, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_5 :
    ltS23_boxOk 12 ⟨1668, 1669, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_6 :
    ltS23_boxOk 12 ⟨1669, 1670, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_7 :
    ltS23_boxOk 12 ⟨1670, 1671, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_8 :
    ltS23_boxOk 12 ⟨1671, 1672, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_9 :
    ltS23_boxOk 12 ⟨1672, 1673, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_10 :
    ltS23_boxOk 12 ⟨1673, 1674, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_11 :
    ltS23_boxOk 12 ⟨837, 838, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_12 :
    ltS23_boxOk 12 ⟨838, 839, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_13 :
    ltS23_boxOk 12 ⟨839, 840, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_14 :
    ltS23_boxOk 12 ⟨840, 841, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_15 :
    ltS23_boxOk 12 ⟨841, 842, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_16 :
    ltS23_boxOk 12 ⟨842, 843, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_17 :
    ltS23_boxOk 12 ⟨843, 844, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_18 :
    ltS23_boxOk 12 ⟨844, 845, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_19 :
    ltS23_boxOk 12 ⟨845, 846, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_20 :
    ltS23_boxOk 12 ⟨846, 847, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_21 :
    ltS23_boxOk 12 ⟨847, 848, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_22 :
    ltS23_boxOk 12 ⟨848, 849, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_23 :
    ltS23_boxOk 12 ⟨849, 850, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_24 :
    ltS23_boxOk 12 ⟨850, 851, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_25 :
    ltS23_boxOk 12 ⟨851, 852, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_26 :
    ltS23_boxOk 12 ⟨852, 853, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_27 :
    ltS23_boxOk 12 ⟨853, 854, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_28 :
    ltS23_boxOk 12 ⟨854, 855, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_29 :
    ltS23_boxOk 12 ⟨855, 856, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_30 :
    ltS23_boxOk 12 ⟨856, 857, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_31 :
    ltS23_boxOk 12 ⟨857, 858, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_32 :
    ltS23_boxOk 12 ⟨858, 859, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_33 :
    ltS23_boxOk 12 ⟨859, 860, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_34 :
    ltS23_boxOk 12 ⟨860, 861, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_35 :
    ltS23_boxOk 12 ⟨861, 862, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_36 :
    ltS23_boxOk 12 ⟨862, 863, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_37 :
    ltS23_boxOk 12 ⟨863, 864, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_38 :
    ltS23_boxOk 12 ⟨864, 865, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_39 :
    ltS23_boxOk 12 ⟨865, 866, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_40 :
    ltS23_boxOk 12 ⟨433, 434, 32, 24, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_41 :
    ltS23_boxOk 12 ⟨434, 435, 32, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_42 :
    ltS23_boxOk 12 ⟨435, 436, 32, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_43 :
    ltS23_boxOk 12 ⟨436, 437, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_44 :
    ltS23_boxOk 12 ⟨437, 438, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_45 :
    ltS23_boxOk 12 ⟨438, 439, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_46 :
    ltS23_boxOk 12 ⟨439, 440, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_47 :
    ltS23_boxOk 12 ⟨440, 441, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_48 :
    ltS23_boxOk 12 ⟨441, 442, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_49 :
    ltS23_boxOk 12 ⟨442, 443, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_50 :
    ltS23_boxOk 12 ⟨443, 444, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_51 :
    ltS23_boxOk 12 ⟨444, 445, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_52 :
    ltS23_boxOk 12 ⟨445, 446, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_53 :
    ltS23_boxOk 12 ⟨446, 447, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_54 :
    ltS23_boxOk 12 ⟨447, 448, 32, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_55 :
    ltS23_boxOk 12 ⟨448, 449, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_56 :
    ltS23_boxOk 12 ⟨449, 450, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_57 :
    ltS23_boxOk 12 ⟨450, 451, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_58 :
    ltS23_boxOk 12 ⟨451, 452, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_59 :
    ltS23_boxOk 12 ⟨452, 453, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_60 :
    ltS23_boxOk 12 ⟨453, 454, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_61 :
    ltS23_boxOk 12 ⟨454, 455, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_62 :
    ltS23_boxOk 12 ⟨455, 456, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_63 :
    ltS23_boxOk 12 ⟨456, 457, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_64 :
    ltS23_boxOk 12 ⟨457, 458, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_65 :
    ltS23_boxOk 12 ⟨458, 459, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_66 :
    ltS23_boxOk 12 ⟨459, 460, 32, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_67 :
    ltS23_boxOk 12 ⟨460, 461, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_68 :
    ltS23_boxOk 12 ⟨461, 462, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_69 :
    ltS23_boxOk 12 ⟨462, 463, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_70 :
    ltS23_boxOk 12 ⟨463, 464, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_71 :
    ltS23_boxOk 12 ⟨464, 465, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_72 :
    ltS23_boxOk 12 ⟨465, 466, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_73 :
    ltS23_boxOk 12 ⟨466, 467, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_74 :
    ltS23_boxOk 12 ⟨467, 468, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_75 :
    ltS23_boxOk 12 ⟨468, 469, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_76 :
    ltS23_boxOk 12 ⟨469, 470, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_77 :
    ltS23_boxOk 12 ⟨470, 471, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_78 :
    ltS23_boxOk 12 ⟨471, 472, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_79 :
    ltS23_boxOk 12 ⟨472, 473, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_80 :
    ltS23_boxOk 12 ⟨473, 474, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_81 :
    ltS23_boxOk 12 ⟨474, 475, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_82 :
    ltS23_boxOk 12 ⟨475, 476, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_83 :
    ltS23_boxOk 12 ⟨476, 477, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_84 :
    ltS23_boxOk 12 ⟨477, 478, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_85 :
    ltS23_boxOk 12 ⟨478, 479, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_86 :
    ltS23_boxOk 12 ⟨479, 480, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_87 :
    ltS23_boxOk 12 ⟨480, 481, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_88 :
    ltS23_boxOk 12 ⟨481, 482, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_89 :
    ltS23_boxOk 12 ⟨482, 483, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_90 :
    ltS23_boxOk 12 ⟨483, 484, 32, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_91 :
    ltS23_boxOk 12 ⟨242, 243, 16, 23, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_92 :
    ltS23_boxOk 12 ⟨243, 244, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_93 :
    ltS23_boxOk 12 ⟨244, 245, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_94 :
    ltS23_boxOk 12 ⟨245, 246, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_95 :
    ltS23_boxOk 12 ⟨246, 247, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_96 :
    ltS23_boxOk 12 ⟨247, 248, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_97 :
    ltS23_boxOk 12 ⟨248, 249, 16, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_98 :
    ltS23_boxOk 12 ⟨249, 250, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_99 :
    ltS23_boxOk 12 ⟨250, 251, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_100 :
    ltS23_boxOk 12 ⟨251, 252, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_101 :
    ltS23_boxOk 12 ⟨252, 253, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_102 :
    ltS23_boxOk 12 ⟨253, 254, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_103 :
    ltS23_boxOk 12 ⟨254, 255, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_104 :
    ltS23_boxOk 12 ⟨255, 256, 16, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_105 :
    ltS23_boxOk 12 ⟨256, 257, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_106 :
    ltS23_boxOk 12 ⟨257, 258, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_107 :
    ltS23_boxOk 12 ⟨258, 259, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_108 :
    ltS23_boxOk 12 ⟨259, 260, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_109 :
    ltS23_boxOk 12 ⟨260, 261, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_110 :
    ltS23_boxOk 12 ⟨261, 262, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_111 :
    ltS23_boxOk 12 ⟨262, 263, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_112 :
    ltS23_boxOk 12 ⟨263, 264, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_113 :
    ltS23_boxOk 12 ⟨264, 265, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_114 :
    ltS23_boxOk 12 ⟨265, 266, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_115 :
    ltS23_boxOk 12 ⟨266, 267, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_116 :
    ltS23_boxOk 12 ⟨267, 268, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_117 :
    ltS23_boxOk 12 ⟨268, 269, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_118 :
    ltS23_boxOk 12 ⟨269, 270, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_119 :
    ltS23_boxOk 12 ⟨270, 271, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_120 :
    ltS23_boxOk 12 ⟨271, 272, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_121 :
    ltS23_boxOk 12 ⟨272, 273, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_122 :
    ltS23_boxOk 12 ⟨273, 274, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_123 :
    ltS23_boxOk 12 ⟨274, 275, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_124 :
    ltS23_boxOk 12 ⟨275, 276, 16, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_125 :
    ltS23_boxOk 12 ⟨138, 139, 8, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_126 :
    ltS23_boxOk 12 ⟨139, 140, 8, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_127 :
    ltS23_boxOk 12 ⟨140, 141, 8, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_128 :
    ltS23_boxOk 12 ⟨141, 142, 8, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_129 :
    ltS23_boxOk 12 ⟨142, 143, 8, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_130 :
    ltS23_boxOk 12 ⟨143, 144, 8, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_131 :
    ltS23_boxOk 12 ⟨144, 145, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_132 :
    ltS23_boxOk 12 ⟨145, 146, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_133 :
    ltS23_boxOk 12 ⟨146, 147, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_134 :
    ltS23_boxOk 12 ⟨147, 148, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_135 :
    ltS23_boxOk 12 ⟨148, 149, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_136 :
    ltS23_boxOk 12 ⟨149, 150, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_137 :
    ltS23_boxOk 12 ⟨150, 151, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_138 :
    ltS23_boxOk 12 ⟨151, 152, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_139 :
    ltS23_boxOk 12 ⟨152, 153, 8, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_140 :
    ltS23_boxOk 12 ⟨153, 154, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_141 :
    ltS23_boxOk 12 ⟨154, 155, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_142 :
    ltS23_boxOk 12 ⟨155, 156, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_143 :
    ltS23_boxOk 12 ⟨156, 157, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_144 :
    ltS23_boxOk 12 ⟨157, 158, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_145 :
    ltS23_boxOk 12 ⟨158, 159, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_146 :
    ltS23_boxOk 12 ⟨159, 160, 8, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_147 :
    ltS23_boxOk 12 ⟨160, 161, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_148 :
    ltS23_boxOk 12 ⟨161, 162, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_149 :
    ltS23_boxOk 12 ⟨162, 163, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_150 :
    ltS23_boxOk 12 ⟨163, 164, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_151 :
    ltS23_boxOk 12 ⟨164, 165, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_152 :
    ltS23_boxOk 12 ⟨165, 166, 8, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_153 :
    ltS23_boxOk 12 ⟨83, 84, 4, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_154 :
    ltS23_boxOk 12 ⟨84, 85, 4, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_155 :
    ltS23_boxOk 12 ⟨85, 86, 4, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_156 :
    ltS23_boxOk 12 ⟨86, 87, 4, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_157 :
    ltS23_boxOk 12 ⟨87, 88, 4, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_158 :
    ltS23_boxOk 12 ⟨88, 89, 4, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_159 :
    ltS23_boxOk 12 ⟨89, 90, 4, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_160 :
    ltS23_boxOk 12 ⟨90, 91, 4, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_161 :
    ltS23_boxOk 12 ⟨91, 92, 4, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_162 :
    ltS23_boxOk 12 ⟨92, 93, 4, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_163 :
    ltS23_boxOk 12 ⟨93, 94, 4, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_164 :
    ltS23_boxOk 12 ⟨94, 95, 4, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_165 :
    ltS23_boxOk 12 ⟨95, 96, 4, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_166 :
    ltS23_boxOk 12 ⟨96, 97, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_167 :
    ltS23_boxOk 12 ⟨97, 98, 4, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_168 :
    ltS23_boxOk 12 ⟨98, 99, 4, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_169 :
    ltS23_boxOk 12 ⟨99, 100, 4, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_170 :
    ltS23_boxOk 12 ⟨100, 101, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_171 :
    ltS23_boxOk 12 ⟨101, 102, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_172 :
    ltS23_boxOk 12 ⟨102, 103, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_173 :
    ltS23_boxOk 12 ⟨103, 104, 4, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_174 :
    ltS23_boxOk 12 ⟨104, 105, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_175 :
    ltS23_boxOk 12 ⟨105, 106, 4, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_176 :
    ltS23_boxOk 12 ⟨53, 54, 2, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_177 :
    ltS23_boxOk 12 ⟨54, 55, 2, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_178 :
    ltS23_boxOk 12 ⟨55, 56, 2, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_179 :
    ltS23_boxOk 12 ⟨56, 57, 2, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_180 :
    ltS23_boxOk 12 ⟨57, 58, 2, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_181 :
    ltS23_boxOk 12 ⟨58, 59, 2, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_182 :
    ltS23_boxOk 12 ⟨59, 60, 2, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_183 :
    ltS23_boxOk 12 ⟨60, 61, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_184 :
    ltS23_boxOk 12 ⟨61, 62, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_185 :
    ltS23_boxOk 12 ⟨62, 63, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_186 :
    ltS23_boxOk 12 ⟨63, 64, 2, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_187 :
    ltS23_boxOk 12 ⟨64, 65, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_188 :
    ltS23_boxOk 12 ⟨65, 66, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_189 :
    ltS23_boxOk 12 ⟨66, 67, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_190 :
    ltS23_boxOk 12 ⟨67, 68, 2, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_191 :
    ltS23_boxOk 12 ⟨68, 69, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_192 :
    ltS23_boxOk 12 ⟨69, 70, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_193 :
    ltS23_boxOk 12 ⟨70, 71, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_194 :
    ltS23_boxOk 12 ⟨71, 72, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_195 :
    ltS23_boxOk 12 ⟨72, 73, 2, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_196 :
    ltS23_boxOk 12 ⟨73, 74, 2, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_197 :
    ltS23_boxOk 12 ⟨37, 38, 1, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_198 :
    ltS23_boxOk 12 ⟨38, 39, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_199 :
    ltS23_boxOk 12 ⟨39, 40, 1, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_200 :
    ltS23_boxOk 12 ⟨40, 41, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_201 :
    ltS23_boxOk 12 ⟨41, 42, 1, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_202 :
    ltS23_boxOk 12 ⟨42, 43, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_203 :
    ltS23_boxOk 12 ⟨43, 44, 1, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_204 :
    ltS23_boxOk 12 ⟨44, 45, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_205 :
    ltS23_boxOk 12 ⟨45, 46, 1, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_206 :
    ltS23_boxOk 12 ⟨46, 47, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_207 :
    ltS23_boxOk 12 ⟨47, 48, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_208 :
    ltS23_boxOk 12 ⟨48, 49, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_209 :
    ltS23_boxOk 12 ⟨49, 50, 1, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_210 :
    ltS23_boxOk 12 ⟨50, 51, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_211 :
    ltS23_boxOk 12 ⟨51, 52, 1, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_212 :
    ltS23_boxOk 12 ⟨52, 53, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_213 :
    ltS23_boxOk 12 ⟨53, 54, 1, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_214 :
    ltS23_boxOk 12 ⟨54, 55, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_215 :
    ltS23_boxOk 12 ⟨55, 56, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_216 :
    ltS23_boxOk 12 ⟨56, 57, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_217 :
    ltS23_boxOk 12 ⟨57, 59, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_218 :
    ltS23_boxOk 12 ⟨59, 60, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp12_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      12 60 1
      453 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      12 60 1
      13 1 (ltS23_sp12_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_59 <|
  hr
private theorem ltS23_sp12_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      12 60 1
      271 16 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      12 60 1
      453 32 (ltS23_sp12_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_119 <|
  hr
private theorem ltS23_sp12_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      12 60 1
      57 2 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      12 60 1
      271 16 (ltS23_sp12_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_179 <|
  hr
private theorem ltS23_sp12_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      12 60 1
      57 2 ltS23_sp12_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp12_218 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS23_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      12 60 1
      13 1 ltS23_sp12_boxes = true :=
  ltS23_sp12_ok_s0 <|
  ltS23_sp12_ok_s1 <|
  ltS23_sp12_ok_s2 <|
  ltS23_sp12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
