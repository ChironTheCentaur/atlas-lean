/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS42Core

/-!
# Single Spin Chunk 2 for `[0.51050, 0.51125] x [1.33, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS42` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS42_sp6_0 :
    ltS42_boxOk 6 ⟨1792, 1793, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_1 :
    ltS42_boxOk 6 ⟨1793, 1794, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_2 :
    ltS42_boxOk 6 ⟨1794, 1795, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_3 :
    ltS42_boxOk 6 ⟨1795, 1796, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_4 :
    ltS42_boxOk 6 ⟨1796, 1797, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_5 :
    ltS42_boxOk 6 ⟨1797, 1798, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_6 :
    ltS42_boxOk 6 ⟨1798, 1799, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_7 :
    ltS42_boxOk 6 ⟨1799, 1800, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_8 :
    ltS42_boxOk 6 ⟨1800, 1801, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_9 :
    ltS42_boxOk 6 ⟨1801, 1802, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_10 :
    ltS42_boxOk 6 ⟨1802, 1803, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_11 :
    ltS42_boxOk 6 ⟨1803, 1804, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_12 :
    ltS42_boxOk 6 ⟨1804, 1805, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_13 :
    ltS42_boxOk 6 ⟨1805, 1806, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_14 :
    ltS42_boxOk 6 ⟨1806, 1807, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_15 :
    ltS42_boxOk 6 ⟨1807, 1808, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_16 :
    ltS42_boxOk 6 ⟨904, 905, 128, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_17 :
    ltS42_boxOk 6 ⟨905, 906, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_18 :
    ltS42_boxOk 6 ⟨906, 907, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_19 :
    ltS42_boxOk 6 ⟨907, 908, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_20 :
    ltS42_boxOk 6 ⟨908, 909, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_21 :
    ltS42_boxOk 6 ⟨909, 910, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_22 :
    ltS42_boxOk 6 ⟨910, 911, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_23 :
    ltS42_boxOk 6 ⟨911, 912, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_24 :
    ltS42_boxOk 6 ⟨912, 913, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_25 :
    ltS42_boxOk 6 ⟨913, 914, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_26 :
    ltS42_boxOk 6 ⟨457, 458, 64, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_27 :
    ltS42_boxOk 6 ⟨458, 459, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_28 :
    ltS42_boxOk 6 ⟨459, 460, 64, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_29 :
    ltS42_boxOk 6 ⟨460, 461, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_30 :
    ltS42_boxOk 6 ⟨461, 462, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_31 :
    ltS42_boxOk 6 ⟨462, 463, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_32 :
    ltS42_boxOk 6 ⟨463, 464, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_33 :
    ltS42_boxOk 6 ⟨464, 465, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_34 :
    ltS42_boxOk 6 ⟨465, 466, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_35 :
    ltS42_boxOk 6 ⟨466, 467, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_36 :
    ltS42_boxOk 6 ⟨467, 468, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_37 :
    ltS42_boxOk 6 ⟨468, 469, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_38 :
    ltS42_boxOk 6 ⟨469, 470, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_39 :
    ltS42_boxOk 6 ⟨470, 471, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_40 :
    ltS42_boxOk 6 ⟨471, 472, 64, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_41 :
    ltS42_boxOk 6 ⟨472, 473, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_42 :
    ltS42_boxOk 6 ⟨473, 474, 64, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_43 :
    ltS42_boxOk 6 ⟨237, 238, 32, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_44 :
    ltS42_boxOk 6 ⟨238, 239, 32, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_45 :
    ltS42_boxOk 6 ⟨239, 240, 32, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_46 :
    ltS42_boxOk 6 ⟨240, 241, 32, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_47 :
    ltS42_boxOk 6 ⟨241, 242, 32, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_48 :
    ltS42_boxOk 6 ⟨242, 243, 32, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_49 :
    ltS42_boxOk 6 ⟨243, 244, 32, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_50 :
    ltS42_boxOk 6 ⟨244, 245, 32, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_51 :
    ltS42_boxOk 6 ⟨245, 246, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_52 :
    ltS42_boxOk 6 ⟨246, 247, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_53 :
    ltS42_boxOk 6 ⟨247, 248, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_54 :
    ltS42_boxOk 6 ⟨248, 249, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_55 :
    ltS42_boxOk 6 ⟨249, 250, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_56 :
    ltS42_boxOk 6 ⟨250, 251, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_57 :
    ltS42_boxOk 6 ⟨251, 252, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_58 :
    ltS42_boxOk 6 ⟨252, 253, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_59 :
    ltS42_boxOk 6 ⟨253, 254, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_60 :
    ltS42_boxOk 6 ⟨254, 255, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_61 :
    ltS42_boxOk 6 ⟨255, 256, 32, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_62 :
    ltS42_boxOk 6 ⟨256, 257, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_63 :
    ltS42_boxOk 6 ⟨257, 258, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_64 :
    ltS42_boxOk 6 ⟨258, 259, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_65 :
    ltS42_boxOk 6 ⟨259, 260, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_66 :
    ltS42_boxOk 6 ⟨260, 261, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_67 :
    ltS42_boxOk 6 ⟨261, 262, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_68 :
    ltS42_boxOk 6 ⟨262, 263, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_69 :
    ltS42_boxOk 6 ⟨263, 264, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_70 :
    ltS42_boxOk 6 ⟨264, 265, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_71 :
    ltS42_boxOk 6 ⟨265, 266, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_72 :
    ltS42_boxOk 6 ⟨266, 267, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_73 :
    ltS42_boxOk 6 ⟨267, 268, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_74 :
    ltS42_boxOk 6 ⟨268, 269, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_75 :
    ltS42_boxOk 6 ⟨269, 270, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_76 :
    ltS42_boxOk 6 ⟨270, 271, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_77 :
    ltS42_boxOk 6 ⟨271, 272, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_78 :
    ltS42_boxOk 6 ⟨272, 273, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_79 :
    ltS42_boxOk 6 ⟨273, 274, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_80 :
    ltS42_boxOk 6 ⟨274, 275, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_81 :
    ltS42_boxOk 6 ⟨275, 276, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_82 :
    ltS42_boxOk 6 ⟨276, 277, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_83 :
    ltS42_boxOk 6 ⟨277, 278, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_84 :
    ltS42_boxOk 6 ⟨278, 279, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_85 :
    ltS42_boxOk 6 ⟨279, 280, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_86 :
    ltS42_boxOk 6 ⟨280, 281, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_87 :
    ltS42_boxOk 6 ⟨281, 282, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_88 :
    ltS42_boxOk 6 ⟨282, 283, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_89 :
    ltS42_boxOk 6 ⟨283, 284, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_90 :
    ltS42_boxOk 6 ⟨284, 285, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_91 :
    ltS42_boxOk 6 ⟨285, 286, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_92 :
    ltS42_boxOk 6 ⟨286, 287, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_93 :
    ltS42_boxOk 6 ⟨287, 288, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_94 :
    ltS42_boxOk 6 ⟨288, 289, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_95 :
    ltS42_boxOk 6 ⟨289, 290, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_96 :
    ltS42_boxOk 6 ⟨290, 291, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_97 :
    ltS42_boxOk 6 ⟨291, 292, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_98 :
    ltS42_boxOk 6 ⟨292, 293, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_99 :
    ltS42_boxOk 6 ⟨293, 294, 32, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_100 :
    ltS42_boxOk 6 ⟨294, 295, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_101 :
    ltS42_boxOk 6 ⟨295, 296, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_102 :
    ltS42_boxOk 6 ⟨296, 297, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_103 :
    ltS42_boxOk 6 ⟨297, 298, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_104 :
    ltS42_boxOk 6 ⟨298, 299, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_105 :
    ltS42_boxOk 6 ⟨299, 300, 32, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_106 :
    ltS42_boxOk 6 ⟨300, 301, 32, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_107 :
    ltS42_boxOk 6 ⟨602, 603, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_108 :
    ltS42_boxOk 6 ⟨603, 604, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_109 :
    ltS42_boxOk 6 ⟨604, 605, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_110 :
    ltS42_boxOk 6 ⟨605, 606, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_111 :
    ltS42_boxOk 6 ⟨606, 607, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_112 :
    ltS42_boxOk 6 ⟨607, 608, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_113 :
    ltS42_boxOk 6 ⟨608, 609, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_114 :
    ltS42_boxOk 6 ⟨609, 610, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_115 :
    ltS42_boxOk 6 ⟨610, 611, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_116 :
    ltS42_boxOk 6 ⟨611, 612, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_117 :
    ltS42_boxOk 6 ⟨612, 613, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_118 :
    ltS42_boxOk 6 ⟨613, 614, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_119 :
    ltS42_boxOk 6 ⟨614, 615, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_120 :
    ltS42_boxOk 6 ⟨615, 616, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_121 :
    ltS42_boxOk 6 ⟨616, 617, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_122 :
    ltS42_boxOk 6 ⟨617, 618, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_123 :
    ltS42_boxOk 6 ⟨618, 619, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_124 :
    ltS42_boxOk 6 ⟨619, 620, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_125 :
    ltS42_boxOk 6 ⟨620, 621, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_126 :
    ltS42_boxOk 6 ⟨621, 622, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_127 :
    ltS42_boxOk 6 ⟨622, 623, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_128 :
    ltS42_boxOk 6 ⟨623, 624, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_129 :
    ltS42_boxOk 6 ⟨624, 625, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_130 :
    ltS42_boxOk 6 ⟨625, 626, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_131 :
    ltS42_boxOk 6 ⟨626, 627, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_132 :
    ltS42_boxOk 6 ⟨627, 628, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_133 :
    ltS42_boxOk 6 ⟨628, 629, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_134 :
    ltS42_boxOk 6 ⟨629, 630, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_135 :
    ltS42_boxOk 6 ⟨630, 631, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_136 :
    ltS42_boxOk 6 ⟨631, 632, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_137 :
    ltS42_boxOk 6 ⟨632, 633, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_138 :
    ltS42_boxOk 6 ⟨633, 634, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_139 :
    ltS42_boxOk 6 ⟨634, 635, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_140 :
    ltS42_boxOk 6 ⟨635, 636, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_141 :
    ltS42_boxOk 6 ⟨636, 637, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_142 :
    ltS42_boxOk 6 ⟨637, 638, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_143 :
    ltS42_boxOk 6 ⟨638, 639, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_144 :
    ltS42_boxOk 6 ⟨639, 640, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_145 :
    ltS42_boxOk 6 ⟨640, 641, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_146 :
    ltS42_boxOk 6 ⟨641, 642, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_147 :
    ltS42_boxOk 6 ⟨321, 322, 32, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_148 :
    ltS42_boxOk 6 ⟨322, 323, 32, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_149 :
    ltS42_boxOk 6 ⟨323, 324, 32, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_150 :
    ltS42_boxOk 6 ⟨324, 325, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_151 :
    ltS42_boxOk 6 ⟨325, 326, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_152 :
    ltS42_boxOk 6 ⟨326, 327, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_153 :
    ltS42_boxOk 6 ⟨327, 328, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_154 :
    ltS42_boxOk 6 ⟨328, 329, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_155 :
    ltS42_boxOk 6 ⟨329, 330, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_156 :
    ltS42_boxOk 6 ⟨330, 331, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_157 :
    ltS42_boxOk 6 ⟨331, 332, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_158 :
    ltS42_boxOk 6 ⟨332, 333, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_159 :
    ltS42_boxOk 6 ⟨333, 334, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_160 :
    ltS42_boxOk 6 ⟨334, 335, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_161 :
    ltS42_boxOk 6 ⟨335, 336, 32, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_162 :
    ltS42_boxOk 6 ⟨168, 169, 16, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_163 :
    ltS42_boxOk 6 ⟨169, 170, 16, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_164 :
    ltS42_boxOk 6 ⟨170, 171, 16, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_165 :
    ltS42_boxOk 6 ⟨171, 172, 16, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_166 :
    ltS42_boxOk 6 ⟨172, 173, 16, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_167 :
    ltS42_boxOk 6 ⟨173, 174, 16, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_168 :
    ltS42_boxOk 6 ⟨174, 175, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_169 :
    ltS42_boxOk 6 ⟨175, 176, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_170 :
    ltS42_boxOk 6 ⟨176, 177, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_171 :
    ltS42_boxOk 6 ⟨177, 178, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_172 :
    ltS42_boxOk 6 ⟨178, 179, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_173 :
    ltS42_boxOk 6 ⟨179, 180, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_174 :
    ltS42_boxOk 6 ⟨180, 181, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_175 :
    ltS42_boxOk 6 ⟨181, 182, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_176 :
    ltS42_boxOk 6 ⟨182, 183, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_177 :
    ltS42_boxOk 6 ⟨183, 184, 16, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_178 :
    ltS42_boxOk 6 ⟨92, 93, 8, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_179 :
    ltS42_boxOk 6 ⟨93, 94, 8, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_180 :
    ltS42_boxOk 6 ⟨94, 95, 8, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_181 :
    ltS42_boxOk 6 ⟨95, 96, 8, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_182 :
    ltS42_boxOk 6 ⟨96, 97, 8, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_183 :
    ltS42_boxOk 6 ⟨97, 98, 8, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_184 :
    ltS42_boxOk 6 ⟨98, 99, 8, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_185 :
    ltS42_boxOk 6 ⟨99, 100, 8, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_186 :
    ltS42_boxOk 6 ⟨100, 101, 8, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_187 :
    ltS42_boxOk 6 ⟨101, 102, 8, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_188 :
    ltS42_boxOk 6 ⟨102, 103, 8, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_189 :
    ltS42_boxOk 6 ⟨103, 104, 8, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_190 :
    ltS42_boxOk 6 ⟨104, 105, 8, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_191 :
    ltS42_boxOk 6 ⟨105, 106, 8, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_192 :
    ltS42_boxOk 6 ⟨106, 107, 8, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_193 :
    ltS42_boxOk 6 ⟨107, 109, 8, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_194 :
    ltS42_boxOk 6 ⟨109, 111, 8, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_195 :
    ltS42_boxOk 6 ⟨111, 113, 8, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_196 :
    ltS42_boxOk 6 ⟨113, 115, 8, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_197 :
    ltS42_boxOk 6 ⟨115, 117, 8, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_198 :
    ltS42_boxOk 6 ⟨117, 119, 8, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_199 :
    ltS42_boxOk 6 ⟨119, 121, 8, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_200 :
    ltS42_boxOk 6 ⟨121, 123, 8, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_201 :
    ltS42_boxOk 6 ⟨123, 125, 8, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_202 :
    ltS42_boxOk 6 ⟨125, 127, 8, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_203 :
    ltS42_boxOk 6 ⟨127, 129, 8, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_204 :
    ltS42_boxOk 6 ⟨129, 131, 8, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_205 :
    ltS42_boxOk 6 ⟨131, 133, 8, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_206 :
    ltS42_boxOk 6 ⟨133, 135, 8, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_207 :
    ltS42_boxOk 6 ⟨135, 139, 8, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_208 :
    ltS42_boxOk 6 ⟨139, 143, 8, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_209 :
    ltS42_boxOk 6 ⟨143, 147, 8, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_210 :
    ltS42_boxOk 6 ⟨147, 151, 8, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_211 :
    ltS42_boxOk 6 ⟨151, 155, 8, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_212 :
    ltS42_boxOk 6 ⟨155, 159, 8, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_213 :
    ltS42_boxOk 6 ⟨159, 163, 8, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_214 :
    ltS42_boxOk 6 ⟨163, 167, 8, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_215 :
    ltS42_boxOk 6 ⟨167, 171, 8, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_216 :
    ltS42_boxOk 6 ⟨171, 175, 8, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_217 :
    ltS42_boxOk 6 ⟨175, 179, 8, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_218 :
    ltS42_boxOk 6 ⟨179, 183, 8, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_219 :
    ltS42_boxOk 6 ⟨183, 191, 8, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_220 :
    ltS42_boxOk 6 ⟨191, 199, 8, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_221 :
    ltS42_boxOk 6 ⟨199, 207, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_222 :
    ltS42_boxOk 6 ⟨207, 215, 8, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_223 :
    ltS42_boxOk 6 ⟨215, 223, 8, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_224 :
    ltS42_boxOk 6 ⟨223, 231, 8, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_225 :
    ltS42_boxOk 6 ⟨231, 239, 8, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_226 :
    ltS42_boxOk 6 ⟨239, 247, 8, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_227 :
    ltS42_boxOk 6 ⟨247, 255, 8, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_228 :
    ltS42_boxOk 6 ⟨255, 263, 8, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_229 :
    ltS42_boxOk 6 ⟨263, 271, 8, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_230 :
    ltS42_boxOk 6 ⟨271, 279, 8, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_231 :
    ltS42_boxOk 6 ⟨279, 295, 8, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_232 :
    ltS42_boxOk 6 ⟨295, 311, 8, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_233 :
    ltS42_boxOk 6 ⟨311, 327, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_234 :
    ltS42_boxOk 6 ⟨327, 343, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_235 :
    ltS42_boxOk 6 ⟨343, 359, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_236 :
    ltS42_boxOk 6 ⟨359, 375, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_237 :
    ltS42_boxOk 6 ⟨375, 391, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_238 :
    ltS42_boxOk 6 ⟨391, 407, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_239 :
    ltS42_boxOk 6 ⟨407, 423, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_240 :
    ltS42_boxOk 6 ⟨423, 439, 8, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_241 :
    ltS42_boxOk 6 ⟨439, 455, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_242 :
    ltS42_boxOk 6 ⟨455, 480, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      6 60 1
      254 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      6 60 1
      7 1 (ltS42_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_59 <|
  hr
private theorem ltS42_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      6 60 1
      615 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      6 60 1
      254 32 (ltS42_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_119 <|
  hr
private theorem ltS42_sp6_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      6 60 1
      94 8 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      6 60 1
      615 64 (ltS42_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_179 <|
  hr
private theorem ltS42_sp6_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      6 60 1
      423 8 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      6 60 1
      94 8 (ltS42_sp6_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_239 <|
  hr
private theorem ltS42_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      6 60 1
      423 8 ltS42_sp6_boxes_c4 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp6_242 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS42_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      6 60 1
      7 1 ltS42_sp6_boxes = true :=
  ltS42_sp6_ok_s0 <|
  ltS42_sp6_ok_s1 <|
  ltS42_sp6_ok_s2 <|
  ltS42_sp6_ok_s3 <|
  ltS42_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
