/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1abbaCore

/-!
# Single Spin Chunk 3 for `[0.501125, 0.5013125] (Δ_ε ≥ 1.0899)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS1abba` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1abba_sp8_0 :
    ltS1abba_boxOk 8 ⟨2304, 2305, 256, 16, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_1 :
    ltS1abba_boxOk 8 ⟨2305, 2306, 256, 16, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_2 :
    ltS1abba_boxOk 8 ⟨2306, 2307, 256, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_3 :
    ltS1abba_boxOk 8 ⟨2307, 2308, 256, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_4 :
    ltS1abba_boxOk 8 ⟨1154, 1155, 128, 16, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_5 :
    ltS1abba_boxOk 8 ⟨1155, 1156, 128, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_6 :
    ltS1abba_boxOk 8 ⟨1156, 1157, 128, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_7 :
    ltS1abba_boxOk 8 ⟨1157, 1158, 128, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_8 :
    ltS1abba_boxOk 8 ⟨1158, 1159, 128, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_9 :
    ltS1abba_boxOk 8 ⟨1159, 1160, 128, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_10 :
    ltS1abba_boxOk 8 ⟨580, 581, 64, 16, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_11 :
    ltS1abba_boxOk 8 ⟨581, 582, 64, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_12 :
    ltS1abba_boxOk 8 ⟨582, 583, 64, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_13 :
    ltS1abba_boxOk 8 ⟨583, 584, 64, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_14 :
    ltS1abba_boxOk 8 ⟨584, 585, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_15 :
    ltS1abba_boxOk 8 ⟨585, 586, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_16 :
    ltS1abba_boxOk 8 ⟨586, 587, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_17 :
    ltS1abba_boxOk 8 ⟨587, 588, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_18 :
    ltS1abba_boxOk 8 ⟨588, 589, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_19 :
    ltS1abba_boxOk 8 ⟨589, 590, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_20 :
    ltS1abba_boxOk 8 ⟨295, 296, 32, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_21 :
    ltS1abba_boxOk 8 ⟨296, 297, 32, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_22 :
    ltS1abba_boxOk 8 ⟨297, 298, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_23 :
    ltS1abba_boxOk 8 ⟨298, 299, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_24 :
    ltS1abba_boxOk 8 ⟨299, 300, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_25 :
    ltS1abba_boxOk 8 ⟨300, 301, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_26 :
    ltS1abba_boxOk 8 ⟨301, 302, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_27 :
    ltS1abba_boxOk 8 ⟨302, 303, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_28 :
    ltS1abba_boxOk 8 ⟨303, 304, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_29 :
    ltS1abba_boxOk 8 ⟨304, 305, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_30 :
    ltS1abba_boxOk 8 ⟨305, 306, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_31 :
    ltS1abba_boxOk 8 ⟨306, 307, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_32 :
    ltS1abba_boxOk 8 ⟨307, 308, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_33 :
    ltS1abba_boxOk 8 ⟨308, 309, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_34 :
    ltS1abba_boxOk 8 ⟨309, 310, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_35 :
    ltS1abba_boxOk 8 ⟨310, 311, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_36 :
    ltS1abba_boxOk 8 ⟨311, 312, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_37 :
    ltS1abba_boxOk 8 ⟨312, 313, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_38 :
    ltS1abba_boxOk 8 ⟨313, 314, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_39 :
    ltS1abba_boxOk 8 ⟨157, 158, 16, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_40 :
    ltS1abba_boxOk 8 ⟨158, 159, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_41 :
    ltS1abba_boxOk 8 ⟨159, 160, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_42 :
    ltS1abba_boxOk 8 ⟨160, 161, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_43 :
    ltS1abba_boxOk 8 ⟨161, 162, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_44 :
    ltS1abba_boxOk 8 ⟨162, 163, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_45 :
    ltS1abba_boxOk 8 ⟨163, 164, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_46 :
    ltS1abba_boxOk 8 ⟨164, 165, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_47 :
    ltS1abba_boxOk 8 ⟨165, 166, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_48 :
    ltS1abba_boxOk 8 ⟨166, 167, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_49 :
    ltS1abba_boxOk 8 ⟨167, 168, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_50 :
    ltS1abba_boxOk 8 ⟨168, 169, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_51 :
    ltS1abba_boxOk 8 ⟨169, 170, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_52 :
    ltS1abba_boxOk 8 ⟨170, 171, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_53 :
    ltS1abba_boxOk 8 ⟨171, 172, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_54 :
    ltS1abba_boxOk 8 ⟨172, 173, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_55 :
    ltS1abba_boxOk 8 ⟨173, 174, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_56 :
    ltS1abba_boxOk 8 ⟨174, 175, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_57 :
    ltS1abba_boxOk 8 ⟨175, 176, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_58 :
    ltS1abba_boxOk 8 ⟨176, 177, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_59 :
    ltS1abba_boxOk 8 ⟨177, 178, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_60 :
    ltS1abba_boxOk 8 ⟨178, 179, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_61 :
    ltS1abba_boxOk 8 ⟨179, 180, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_62 :
    ltS1abba_boxOk 8 ⟨180, 181, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_63 :
    ltS1abba_boxOk 8 ⟨181, 182, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_64 :
    ltS1abba_boxOk 8 ⟨182, 183, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_65 :
    ltS1abba_boxOk 8 ⟨183, 184, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_66 :
    ltS1abba_boxOk 8 ⟨184, 185, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_67 :
    ltS1abba_boxOk 8 ⟨185, 186, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_68 :
    ltS1abba_boxOk 8 ⟨186, 187, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_69 :
    ltS1abba_boxOk 8 ⟨187, 188, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_70 :
    ltS1abba_boxOk 8 ⟨188, 189, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_71 :
    ltS1abba_boxOk 8 ⟨189, 190, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_72 :
    ltS1abba_boxOk 8 ⟨190, 191, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_73 :
    ltS1abba_boxOk 8 ⟨191, 192, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_74 :
    ltS1abba_boxOk 8 ⟨192, 193, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_75 :
    ltS1abba_boxOk 8 ⟨193, 194, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_76 :
    ltS1abba_boxOk 8 ⟨194, 195, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_77 :
    ltS1abba_boxOk 8 ⟨195, 196, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_78 :
    ltS1abba_boxOk 8 ⟨196, 197, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_79 :
    ltS1abba_boxOk 8 ⟨197, 199, 16, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_80 :
    ltS1abba_boxOk 8 ⟨199, 201, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_81 :
    ltS1abba_boxOk 8 ⟨201, 203, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_82 :
    ltS1abba_boxOk 8 ⟨203, 205, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_83 :
    ltS1abba_boxOk 8 ⟨205, 207, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_84 :
    ltS1abba_boxOk 8 ⟨207, 209, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_85 :
    ltS1abba_boxOk 8 ⟨209, 211, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_86 :
    ltS1abba_boxOk 8 ⟨211, 213, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_87 :
    ltS1abba_boxOk 8 ⟨213, 215, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_88 :
    ltS1abba_boxOk 8 ⟨215, 217, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_89 :
    ltS1abba_boxOk 8 ⟨217, 219, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_90 :
    ltS1abba_boxOk 8 ⟨219, 221, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_91 :
    ltS1abba_boxOk 8 ⟨221, 223, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_92 :
    ltS1abba_boxOk 8 ⟨223, 225, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_93 :
    ltS1abba_boxOk 8 ⟨225, 227, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_94 :
    ltS1abba_boxOk 8 ⟨227, 231, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_95 :
    ltS1abba_boxOk 8 ⟨231, 235, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_96 :
    ltS1abba_boxOk 8 ⟨235, 239, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_97 :
    ltS1abba_boxOk 8 ⟨239, 243, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_98 :
    ltS1abba_boxOk 8 ⟨243, 247, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_99 :
    ltS1abba_boxOk 8 ⟨247, 251, 16, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_100 :
    ltS1abba_boxOk 8 ⟨251, 255, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_101 :
    ltS1abba_boxOk 8 ⟨255, 259, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_102 :
    ltS1abba_boxOk 8 ⟨259, 263, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_103 :
    ltS1abba_boxOk 8 ⟨263, 267, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_104 :
    ltS1abba_boxOk 8 ⟨267, 271, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_105 :
    ltS1abba_boxOk 8 ⟨271, 275, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_106 :
    ltS1abba_boxOk 8 ⟨275, 283, 16, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_107 :
    ltS1abba_boxOk 8 ⟨283, 291, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_108 :
    ltS1abba_boxOk 8 ⟨291, 299, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_109 :
    ltS1abba_boxOk 8 ⟨299, 307, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_110 :
    ltS1abba_boxOk 8 ⟨307, 315, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_111 :
    ltS1abba_boxOk 8 ⟨315, 323, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_112 :
    ltS1abba_boxOk 8 ⟨323, 331, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_113 :
    ltS1abba_boxOk 8 ⟨331, 339, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_114 :
    ltS1abba_boxOk 8 ⟨339, 347, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_115 :
    ltS1abba_boxOk 8 ⟨347, 355, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_116 :
    ltS1abba_boxOk 8 ⟨355, 371, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_117 :
    ltS1abba_boxOk 8 ⟨371, 387, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_118 :
    ltS1abba_boxOk 8 ⟨387, 403, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_119 :
    ltS1abba_boxOk 8 ⟨403, 419, 16, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_120 :
    ltS1abba_boxOk 8 ⟨419, 435, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_121 :
    ltS1abba_boxOk 8 ⟨435, 451, 16, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_122 :
    ltS1abba_boxOk 8 ⟨451, 467, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_123 :
    ltS1abba_boxOk 8 ⟨467, 483, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_124 :
    ltS1abba_boxOk 8 ⟨483, 499, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_125 :
    ltS1abba_boxOk 8 ⟨499, 515, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_126 :
    ltS1abba_boxOk 8 ⟨515, 547, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_127 :
    ltS1abba_boxOk 8 ⟨547, 579, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_128 :
    ltS1abba_boxOk 8 ⟨1158, 1219, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_129 :
    ltS1abba_boxOk 8 ⟨1219, 1280, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      8 40 1
      178 16 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      8 40 1
      9 1 (ltS1abba_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_59 <|
  hr
private theorem ltS1abba_sp8_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      8 40 1
      419 16 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      8 40 1
      178 16 (ltS1abba_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_119 <|
  hr
private theorem ltS1abba_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      8 40 1
      419 16 ltS1abba_sp8_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp8_129 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1abba_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      8 40 1
      9 1 ltS1abba_sp8_boxes = true :=
  ltS1abba_sp8_ok_s0 <|
  ltS1abba_sp8_ok_s1 <|
  ltS1abba_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
