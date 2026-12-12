/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1bbCore

/-!
# Single-Correlator Spinning Continuum Chunk 2 for `[0.518225, 0.5184] × [1.4250, ∞)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `top_1bb` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_1bb_sp6_0 :
    top_1bb_boxOk 6 ⟨896, 897, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_1 :
    top_1bb_boxOk 6 ⟨897, 898, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_2 :
    top_1bb_boxOk 6 ⟨1796, 1797, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_3 :
    top_1bb_boxOk 6 ⟨1797, 1798, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_4 :
    top_1bb_boxOk 6 ⟨1798, 1799, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_5 :
    top_1bb_boxOk 6 ⟨1799, 1800, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_6 :
    top_1bb_boxOk 6 ⟨1800, 1801, 256, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_7 :
    top_1bb_boxOk 6 ⟨3602, 3603, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_8 :
    top_1bb_boxOk 6 ⟨3603, 3604, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_9 :
    top_1bb_boxOk 6 ⟨3604, 3605, 512, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_10 :
    top_1bb_boxOk 6 ⟨3605, 3606, 512, 27, 10, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_11 :
    top_1bb_boxOk 6 ⟨7212, 7213, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_12 :
    top_1bb_boxOk 6 ⟨7213, 7214, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_13 :
    top_1bb_boxOk 6 ⟨7214, 7215, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_14 :
    top_1bb_boxOk 6 ⟨7215, 7216, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_15 :
    top_1bb_boxOk 6 ⟨3608, 3609, 512, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_16 :
    top_1bb_boxOk 6 ⟨3609, 3610, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_17 :
    top_1bb_boxOk 6 ⟨3610, 3611, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_18 :
    top_1bb_boxOk 6 ⟨3611, 3612, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_19 :
    top_1bb_boxOk 6 ⟨1806, 1807, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_20 :
    top_1bb_boxOk 6 ⟨1807, 1808, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_21 :
    top_1bb_boxOk 6 ⟨1808, 1809, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_22 :
    top_1bb_boxOk 6 ⟨1809, 1810, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_23 :
    top_1bb_boxOk 6 ⟨905, 906, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_24 :
    top_1bb_boxOk 6 ⟨906, 907, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_25 :
    top_1bb_boxOk 6 ⟨907, 908, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_26 :
    top_1bb_boxOk 6 ⟨908, 909, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_27 :
    top_1bb_boxOk 6 ⟨909, 910, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_28 :
    top_1bb_boxOk 6 ⟨910, 911, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_29 :
    top_1bb_boxOk 6 ⟨911, 912, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_30 :
    top_1bb_boxOk 6 ⟨456, 457, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_31 :
    top_1bb_boxOk 6 ⟨457, 458, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_32 :
    top_1bb_boxOk 6 ⟨458, 459, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_33 :
    top_1bb_boxOk 6 ⟨459, 460, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_34 :
    top_1bb_boxOk 6 ⟨460, 461, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_35 :
    top_1bb_boxOk 6 ⟨461, 462, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_36 :
    top_1bb_boxOk 6 ⟨462, 463, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_37 :
    top_1bb_boxOk 6 ⟨463, 464, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_38 :
    top_1bb_boxOk 6 ⟨464, 465, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_39 :
    top_1bb_boxOk 6 ⟨465, 466, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_40 :
    top_1bb_boxOk 6 ⟨233, 234, 32, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_41 :
    top_1bb_boxOk 6 ⟨234, 235, 32, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_42 :
    top_1bb_boxOk 6 ⟨235, 236, 32, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_43 :
    top_1bb_boxOk 6 ⟨236, 237, 32, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_44 :
    top_1bb_boxOk 6 ⟨237, 238, 32, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_45 :
    top_1bb_boxOk 6 ⟨238, 239, 32, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_46 :
    top_1bb_boxOk 6 ⟨239, 240, 32, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_47 :
    top_1bb_boxOk 6 ⟨240, 241, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_48 :
    top_1bb_boxOk 6 ⟨241, 242, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_49 :
    top_1bb_boxOk 6 ⟨242, 243, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_50 :
    top_1bb_boxOk 6 ⟨243, 244, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_51 :
    top_1bb_boxOk 6 ⟨244, 245, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_52 :
    top_1bb_boxOk 6 ⟨245, 246, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_53 :
    top_1bb_boxOk 6 ⟨246, 247, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_54 :
    top_1bb_boxOk 6 ⟨247, 248, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_55 :
    top_1bb_boxOk 6 ⟨248, 249, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_56 :
    top_1bb_boxOk 6 ⟨249, 250, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_57 :
    top_1bb_boxOk 6 ⟨250, 251, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_58 :
    top_1bb_boxOk 6 ⟨251, 252, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_59 :
    top_1bb_boxOk 6 ⟨252, 253, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_60 :
    top_1bb_boxOk 6 ⟨253, 254, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_61 :
    top_1bb_boxOk 6 ⟨254, 255, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_62 :
    top_1bb_boxOk 6 ⟨255, 256, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_63 :
    top_1bb_boxOk 6 ⟨256, 257, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_64 :
    top_1bb_boxOk 6 ⟨257, 258, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_65 :
    top_1bb_boxOk 6 ⟨258, 259, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_66 :
    top_1bb_boxOk 6 ⟨259, 260, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_67 :
    top_1bb_boxOk 6 ⟨260, 261, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_68 :
    top_1bb_boxOk 6 ⟨261, 262, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_69 :
    top_1bb_boxOk 6 ⟨262, 263, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_70 :
    top_1bb_boxOk 6 ⟨263, 264, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_71 :
    top_1bb_boxOk 6 ⟨264, 265, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_72 :
    top_1bb_boxOk 6 ⟨265, 266, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_73 :
    top_1bb_boxOk 6 ⟨266, 267, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_74 :
    top_1bb_boxOk 6 ⟨267, 268, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_75 :
    top_1bb_boxOk 6 ⟨268, 269, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_76 :
    top_1bb_boxOk 6 ⟨269, 270, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_77 :
    top_1bb_boxOk 6 ⟨270, 271, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_78 :
    top_1bb_boxOk 6 ⟨271, 272, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_79 :
    top_1bb_boxOk 6 ⟨272, 273, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_80 :
    top_1bb_boxOk 6 ⟨273, 274, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_81 :
    top_1bb_boxOk 6 ⟨274, 275, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_82 :
    top_1bb_boxOk 6 ⟨275, 276, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_83 :
    top_1bb_boxOk 6 ⟨276, 277, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_84 :
    top_1bb_boxOk 6 ⟨277, 278, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_85 :
    top_1bb_boxOk 6 ⟨278, 279, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_86 :
    top_1bb_boxOk 6 ⟨279, 280, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_87 :
    top_1bb_boxOk 6 ⟨280, 281, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_88 :
    top_1bb_boxOk 6 ⟨281, 282, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_89 :
    top_1bb_boxOk 6 ⟨282, 283, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_90 :
    top_1bb_boxOk 6 ⟨283, 284, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_91 :
    top_1bb_boxOk 6 ⟨284, 285, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_92 :
    top_1bb_boxOk 6 ⟨285, 286, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_93 :
    top_1bb_boxOk 6 ⟨286, 287, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_94 :
    top_1bb_boxOk 6 ⟨287, 288, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_95 :
    top_1bb_boxOk 6 ⟨288, 289, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_96 :
    top_1bb_boxOk 6 ⟨289, 290, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_97 :
    top_1bb_boxOk 6 ⟨290, 291, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_98 :
    top_1bb_boxOk 6 ⟨291, 292, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_99 :
    top_1bb_boxOk 6 ⟨292, 293, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_100 :
    top_1bb_boxOk 6 ⟨293, 294, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_101 :
    top_1bb_boxOk 6 ⟨294, 295, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_102 :
    top_1bb_boxOk 6 ⟨295, 296, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_103 :
    top_1bb_boxOk 6 ⟨592, 593, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_104 :
    top_1bb_boxOk 6 ⟨593, 594, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_105 :
    top_1bb_boxOk 6 ⟨594, 595, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_106 :
    top_1bb_boxOk 6 ⟨595, 596, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_107 :
    top_1bb_boxOk 6 ⟨596, 597, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_108 :
    top_1bb_boxOk 6 ⟨597, 598, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_109 :
    top_1bb_boxOk 6 ⟨598, 599, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_110 :
    top_1bb_boxOk 6 ⟨599, 600, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_111 :
    top_1bb_boxOk 6 ⟨600, 601, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_112 :
    top_1bb_boxOk 6 ⟨601, 602, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_113 :
    top_1bb_boxOk 6 ⟨602, 603, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_114 :
    top_1bb_boxOk 6 ⟨603, 604, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_115 :
    top_1bb_boxOk 6 ⟨604, 605, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_116 :
    top_1bb_boxOk 6 ⟨605, 606, 64, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_117 :
    top_1bb_boxOk 6 ⟨606, 607, 64, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_118 :
    top_1bb_boxOk 6 ⟨607, 608, 64, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_119 :
    top_1bb_boxOk 6 ⟨1216, 1217, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_120 :
    top_1bb_boxOk 6 ⟨1217, 1218, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_121 :
    top_1bb_boxOk 6 ⟨1218, 1219, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_122 :
    top_1bb_boxOk 6 ⟨1219, 1220, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_123 :
    top_1bb_boxOk 6 ⟨1220, 1221, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_124 :
    top_1bb_boxOk 6 ⟨1221, 1222, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_125 :
    top_1bb_boxOk 6 ⟨1222, 1223, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_126 :
    top_1bb_boxOk 6 ⟨1223, 1224, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_127 :
    top_1bb_boxOk 6 ⟨1224, 1225, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_128 :
    top_1bb_boxOk 6 ⟨1225, 1226, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_129 :
    top_1bb_boxOk 6 ⟨1226, 1227, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_130 :
    top_1bb_boxOk 6 ⟨1227, 1228, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_131 :
    top_1bb_boxOk 6 ⟨1228, 1229, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_132 :
    top_1bb_boxOk 6 ⟨1229, 1231, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_133 :
    top_1bb_boxOk 6 ⟨1231, 1233, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_134 :
    top_1bb_boxOk 6 ⟨1233, 1235, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_135 :
    top_1bb_boxOk 6 ⟨1235, 1237, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_136 :
    top_1bb_boxOk 6 ⟨1237, 1239, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_137 :
    top_1bb_boxOk 6 ⟨1239, 1241, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_138 :
    top_1bb_boxOk 6 ⟨1241, 1243, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_139 :
    top_1bb_boxOk 6 ⟨1243, 1245, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_140 :
    top_1bb_boxOk 6 ⟨1245, 1247, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_141 :
    top_1bb_boxOk 6 ⟨1247, 1249, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_142 :
    top_1bb_boxOk 6 ⟨1249, 1251, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_143 :
    top_1bb_boxOk 6 ⟨1251, 1253, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_144 :
    top_1bb_boxOk 6 ⟨1253, 1257, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_145 :
    top_1bb_boxOk 6 ⟨1257, 1261, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_146 :
    top_1bb_boxOk 6 ⟨1261, 1265, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_147 :
    top_1bb_boxOk 6 ⟨1265, 1269, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_148 :
    top_1bb_boxOk 6 ⟨1269, 1273, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_149 :
    top_1bb_boxOk 6 ⟨1273, 1277, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_150 :
    top_1bb_boxOk 6 ⟨1277, 1281, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_151 :
    top_1bb_boxOk 6 ⟨1281, 1285, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_152 :
    top_1bb_boxOk 6 ⟨1285, 1289, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_153 :
    top_1bb_boxOk 6 ⟨1289, 1293, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_154 :
    top_1bb_boxOk 6 ⟨1293, 1297, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_155 :
    top_1bb_boxOk 6 ⟨1297, 1301, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_156 :
    top_1bb_boxOk 6 ⟨1301, 1305, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_157 :
    top_1bb_boxOk 6 ⟨1305, 1313, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_158 :
    top_1bb_boxOk 6 ⟨1313, 1321, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_159 :
    top_1bb_boxOk 6 ⟨1321, 1329, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_160 :
    top_1bb_boxOk 6 ⟨1329, 1337, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_161 :
    top_1bb_boxOk 6 ⟨1337, 1345, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_162 :
    top_1bb_boxOk 6 ⟨1345, 1353, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_163 :
    top_1bb_boxOk 6 ⟨1353, 1361, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_164 :
    top_1bb_boxOk 6 ⟨1361, 1369, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_165 :
    top_1bb_boxOk 6 ⟨1369, 1377, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_166 :
    top_1bb_boxOk 6 ⟨1377, 1385, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_167 :
    top_1bb_boxOk 6 ⟨1385, 1393, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_168 :
    top_1bb_boxOk 6 ⟨1393, 1401, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_169 :
    top_1bb_boxOk 6 ⟨1401, 1409, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_170 :
    top_1bb_boxOk 6 ⟨1409, 1417, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_171 :
    top_1bb_boxOk 6 ⟨1417, 1425, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_172 :
    top_1bb_boxOk 6 ⟨1425, 1441, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_173 :
    top_1bb_boxOk 6 ⟨1441, 1457, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_174 :
    top_1bb_boxOk 6 ⟨1457, 1473, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_175 :
    top_1bb_boxOk 6 ⟨1473, 1489, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_176 :
    top_1bb_boxOk 6 ⟨1489, 1505, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_177 :
    top_1bb_boxOk 6 ⟨1505, 1521, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_178 :
    top_1bb_boxOk 6 ⟨1521, 1537, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_179 :
    top_1bb_boxOk 6 ⟨1537, 1553, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_180 :
    top_1bb_boxOk 6 ⟨1553, 1569, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_181 :
    top_1bb_boxOk 6 ⟨1569, 1585, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_182 :
    top_1bb_boxOk 6 ⟨1585, 1601, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_183 :
    top_1bb_boxOk 6 ⟨1601, 1617, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_184 :
    top_1bb_boxOk 6 ⟨1617, 1633, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_185 :
    top_1bb_boxOk 6 ⟨1633, 1649, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_186 :
    top_1bb_boxOk 6 ⟨1649, 1665, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_187 :
    top_1bb_boxOk 6 ⟨1665, 1697, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_188 :
    top_1bb_boxOk 6 ⟨1697, 1729, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_189 :
    top_1bb_boxOk 6 ⟨1729, 1761, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_190 :
    top_1bb_boxOk 6 ⟨1761, 1793, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_191 :
    top_1bb_boxOk 6 ⟨1793, 1825, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_192 :
    top_1bb_boxOk 6 ⟨1825, 1857, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_193 :
    top_1bb_boxOk 6 ⟨1857, 1889, 128, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_194 :
    top_1bb_boxOk 6 ⟨1889, 1921, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_195 :
    top_1bb_boxOk 6 ⟨1921, 1953, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_196 :
    top_1bb_boxOk 6 ⟨1953, 1985, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_197 :
    top_1bb_boxOk 6 ⟨1985, 2017, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_198 :
    top_1bb_boxOk 6 ⟨2017, 2049, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_199 :
    top_1bb_boxOk 6 ⟨2049, 2081, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_200 :
    top_1bb_boxOk 6 ⟨2081, 2113, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_201 :
    top_1bb_boxOk 6 ⟨2113, 2177, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_202 :
    top_1bb_boxOk 6 ⟨2177, 2241, 128, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_203 :
    top_1bb_boxOk 6 ⟨2241, 2305, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_204 :
    top_1bb_boxOk 6 ⟨2305, 2369, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_205 :
    top_1bb_boxOk 6 ⟨2369, 2433, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_206 :
    top_1bb_boxOk 6 ⟨2433, 2497, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_207 :
    top_1bb_boxOk 6 ⟨2497, 2561, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_208 :
    top_1bb_boxOk 6 ⟨2561, 2625, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_209 :
    top_1bb_boxOk 6 ⟨2625, 2689, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_210 :
    top_1bb_boxOk 6 ⟨2689, 2753, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_211 :
    top_1bb_boxOk 6 ⟨2753, 2817, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_212 :
    top_1bb_boxOk 6 ⟨2817, 2881, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_213 :
    top_1bb_boxOk 6 ⟨2881, 2945, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_214 :
    top_1bb_boxOk 6 ⟨2945, 3009, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_215 :
    top_1bb_boxOk 6 ⟨3009, 3137, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_216 :
    top_1bb_boxOk 6 ⟨3137, 3265, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_217 :
    top_1bb_boxOk 6 ⟨3265, 3393, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_218 :
    top_1bb_boxOk 6 ⟨3393, 3521, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_219 :
    top_1bb_boxOk 6 ⟨3521, 3649, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_220 :
    top_1bb_boxOk 6 ⟨3649, 3777, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_221 :
    top_1bb_boxOk 6 ⟨3777, 3905, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_222 :
    top_1bb_boxOk 6 ⟨3905, 4033, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_223 :
    top_1bb_boxOk 6 ⟨4033, 4161, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_224 :
    top_1bb_boxOk 6 ⟨4161, 4289, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_225 :
    top_1bb_boxOk 6 ⟨4289, 4417, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_226 :
    top_1bb_boxOk 6 ⟨4417, 4545, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_227 :
    top_1bb_boxOk 6 ⟨4545, 4801, 128, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_228 :
    top_1bb_boxOk 6 ⟨4801, 5057, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_229 :
    top_1bb_boxOk 6 ⟨5057, 5313, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_230 :
    top_1bb_boxOk 6 ⟨5313, 5569, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_231 :
    top_1bb_boxOk 6 ⟨5569, 5825, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_232 :
    top_1bb_boxOk 6 ⟨5825, 6081, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_233 :
    top_1bb_boxOk 6 ⟨6081, 6337, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_234 :
    top_1bb_boxOk 6 ⟨6337, 6593, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_235 :
    top_1bb_boxOk 6 ⟨6593, 6849, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_236 :
    top_1bb_boxOk 6 ⟨6849, 7105, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_237 :
    top_1bb_boxOk 6 ⟨7105, 7361, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_238 :
    top_1bb_boxOk 6 ⟨7361, 7680, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1bb_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      6 60 1
      253 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      6 60 1
      7 1 (top_1bb_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_59 <|
  hr
private theorem top_1bb_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      6 60 1
      1217 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      6 60 1
      253 32 (top_1bb_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_119 <|
  hr
private theorem top_1bb_sp6_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      6 60 1
      1553 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      6 60 1
      1217 128 (top_1bb_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_179 <|
  hr
private theorem top_1bb_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      6 60 1
      1553 128 top_1bb_sp6_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1bb_sp6_238 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem top_1bb_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1bb_m11 top_1bb_m11Col top_1bb_hsI
      6 60 1
      7 1 top_1bb_sp6_boxes = true :=
  top_1bb_sp6_ok_s0 <|
  top_1bb_sp6_ok_s1 <|
  top_1bb_sp6_ok_s2 <|
  top_1bb_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
