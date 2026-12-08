/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1aaCore

/-!
# Single-Correlator Spinning Continuum Chunk 3 for `[0.500000, 0.500750], e >= 1.0900` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS1aa` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1aa_sp8_0 :
    ltS1aa_boxOk 8 ⟨1152, 1153, 128, 16, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_1 :
    ltS1aa_boxOk 8 ⟨1153, 1154, 128, 16, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_2 :
    ltS1aa_boxOk 8 ⟨1154, 1155, 128, 16, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_3 :
    ltS1aa_boxOk 8 ⟨1155, 1156, 128, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_4 :
    ltS1aa_boxOk 8 ⟨1156, 1157, 128, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_5 :
    ltS1aa_boxOk 8 ⟨1157, 1158, 128, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_6 :
    ltS1aa_boxOk 8 ⟨1158, 1159, 128, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_7 :
    ltS1aa_boxOk 8 ⟨1159, 1160, 128, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_8 :
    ltS1aa_boxOk 8 ⟨580, 581, 64, 16, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_9 :
    ltS1aa_boxOk 8 ⟨581, 582, 64, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_10 :
    ltS1aa_boxOk 8 ⟨582, 583, 64, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_11 :
    ltS1aa_boxOk 8 ⟨583, 584, 64, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_12 :
    ltS1aa_boxOk 8 ⟨584, 585, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_13 :
    ltS1aa_boxOk 8 ⟨585, 586, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_14 :
    ltS1aa_boxOk 8 ⟨586, 587, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_15 :
    ltS1aa_boxOk 8 ⟨587, 588, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_16 :
    ltS1aa_boxOk 8 ⟨588, 589, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_17 :
    ltS1aa_boxOk 8 ⟨589, 590, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_18 :
    ltS1aa_boxOk 8 ⟨295, 296, 32, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_19 :
    ltS1aa_boxOk 8 ⟨296, 297, 32, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_20 :
    ltS1aa_boxOk 8 ⟨297, 298, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_21 :
    ltS1aa_boxOk 8 ⟨298, 299, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_22 :
    ltS1aa_boxOk 8 ⟨299, 300, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_23 :
    ltS1aa_boxOk 8 ⟨300, 301, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_24 :
    ltS1aa_boxOk 8 ⟨301, 302, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_25 :
    ltS1aa_boxOk 8 ⟨302, 303, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_26 :
    ltS1aa_boxOk 8 ⟨303, 304, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_27 :
    ltS1aa_boxOk 8 ⟨304, 305, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_28 :
    ltS1aa_boxOk 8 ⟨305, 306, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_29 :
    ltS1aa_boxOk 8 ⟨306, 307, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_30 :
    ltS1aa_boxOk 8 ⟨307, 308, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_31 :
    ltS1aa_boxOk 8 ⟨308, 309, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_32 :
    ltS1aa_boxOk 8 ⟨309, 310, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_33 :
    ltS1aa_boxOk 8 ⟨310, 311, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_34 :
    ltS1aa_boxOk 8 ⟨311, 312, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_35 :
    ltS1aa_boxOk 8 ⟨312, 313, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_36 :
    ltS1aa_boxOk 8 ⟨313, 314, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_37 :
    ltS1aa_boxOk 8 ⟨157, 158, 16, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_38 :
    ltS1aa_boxOk 8 ⟨158, 159, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_39 :
    ltS1aa_boxOk 8 ⟨159, 160, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_40 :
    ltS1aa_boxOk 8 ⟨160, 161, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_41 :
    ltS1aa_boxOk 8 ⟨161, 162, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_42 :
    ltS1aa_boxOk 8 ⟨162, 163, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_43 :
    ltS1aa_boxOk 8 ⟨163, 164, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_44 :
    ltS1aa_boxOk 8 ⟨164, 165, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_45 :
    ltS1aa_boxOk 8 ⟨165, 166, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_46 :
    ltS1aa_boxOk 8 ⟨166, 167, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_47 :
    ltS1aa_boxOk 8 ⟨167, 168, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_48 :
    ltS1aa_boxOk 8 ⟨168, 169, 16, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_49 :
    ltS1aa_boxOk 8 ⟨169, 170, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_50 :
    ltS1aa_boxOk 8 ⟨170, 171, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_51 :
    ltS1aa_boxOk 8 ⟨171, 172, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_52 :
    ltS1aa_boxOk 8 ⟨172, 173, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_53 :
    ltS1aa_boxOk 8 ⟨173, 174, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_54 :
    ltS1aa_boxOk 8 ⟨174, 175, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_55 :
    ltS1aa_boxOk 8 ⟨175, 176, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_56 :
    ltS1aa_boxOk 8 ⟨176, 177, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_57 :
    ltS1aa_boxOk 8 ⟨177, 178, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_58 :
    ltS1aa_boxOk 8 ⟨178, 179, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_59 :
    ltS1aa_boxOk 8 ⟨179, 180, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_60 :
    ltS1aa_boxOk 8 ⟨180, 181, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_61 :
    ltS1aa_boxOk 8 ⟨181, 182, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_62 :
    ltS1aa_boxOk 8 ⟨182, 183, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_63 :
    ltS1aa_boxOk 8 ⟨183, 184, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_64 :
    ltS1aa_boxOk 8 ⟨184, 185, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_65 :
    ltS1aa_boxOk 8 ⟨185, 186, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_66 :
    ltS1aa_boxOk 8 ⟨186, 187, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_67 :
    ltS1aa_boxOk 8 ⟨187, 188, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_68 :
    ltS1aa_boxOk 8 ⟨188, 189, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_69 :
    ltS1aa_boxOk 8 ⟨189, 190, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_70 :
    ltS1aa_boxOk 8 ⟨190, 191, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_71 :
    ltS1aa_boxOk 8 ⟨191, 192, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_72 :
    ltS1aa_boxOk 8 ⟨192, 193, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_73 :
    ltS1aa_boxOk 8 ⟨193, 194, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_74 :
    ltS1aa_boxOk 8 ⟨194, 195, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_75 :
    ltS1aa_boxOk 8 ⟨195, 196, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_76 :
    ltS1aa_boxOk 8 ⟨98, 99, 8, 14, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_77 :
    ltS1aa_boxOk 8 ⟨99, 100, 8, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_78 :
    ltS1aa_boxOk 8 ⟨100, 101, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_79 :
    ltS1aa_boxOk 8 ⟨101, 102, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_80 :
    ltS1aa_boxOk 8 ⟨102, 103, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_81 :
    ltS1aa_boxOk 8 ⟨103, 104, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_82 :
    ltS1aa_boxOk 8 ⟨104, 105, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_83 :
    ltS1aa_boxOk 8 ⟨105, 106, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_84 :
    ltS1aa_boxOk 8 ⟨106, 107, 8, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_85 :
    ltS1aa_boxOk 8 ⟨107, 108, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_86 :
    ltS1aa_boxOk 8 ⟨108, 109, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_87 :
    ltS1aa_boxOk 8 ⟨109, 110, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_88 :
    ltS1aa_boxOk 8 ⟨110, 111, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_89 :
    ltS1aa_boxOk 8 ⟨111, 112, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_90 :
    ltS1aa_boxOk 8 ⟨112, 113, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_91 :
    ltS1aa_boxOk 8 ⟨113, 115, 8, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_92 :
    ltS1aa_boxOk 8 ⟨115, 117, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_93 :
    ltS1aa_boxOk 8 ⟨117, 119, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_94 :
    ltS1aa_boxOk 8 ⟨119, 121, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_95 :
    ltS1aa_boxOk 8 ⟨121, 123, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_96 :
    ltS1aa_boxOk 8 ⟨123, 125, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_97 :
    ltS1aa_boxOk 8 ⟨125, 127, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_98 :
    ltS1aa_boxOk 8 ⟨127, 129, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_99 :
    ltS1aa_boxOk 8 ⟨129, 131, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_100 :
    ltS1aa_boxOk 8 ⟨131, 133, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_101 :
    ltS1aa_boxOk 8 ⟨133, 135, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_102 :
    ltS1aa_boxOk 8 ⟨135, 137, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_103 :
    ltS1aa_boxOk 8 ⟨137, 141, 8, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_104 :
    ltS1aa_boxOk 8 ⟨141, 145, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_105 :
    ltS1aa_boxOk 8 ⟨145, 149, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_106 :
    ltS1aa_boxOk 8 ⟨149, 153, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_107 :
    ltS1aa_boxOk 8 ⟨153, 157, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_108 :
    ltS1aa_boxOk 8 ⟨157, 161, 8, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_109 :
    ltS1aa_boxOk 8 ⟨161, 165, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_110 :
    ltS1aa_boxOk 8 ⟨165, 169, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_111 :
    ltS1aa_boxOk 8 ⟨169, 173, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_112 :
    ltS1aa_boxOk 8 ⟨173, 177, 8, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_113 :
    ltS1aa_boxOk 8 ⟨177, 181, 8, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_114 :
    ltS1aa_boxOk 8 ⟨181, 189, 8, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_115 :
    ltS1aa_boxOk 8 ⟨189, 197, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_116 :
    ltS1aa_boxOk 8 ⟨197, 205, 8, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_117 :
    ltS1aa_boxOk 8 ⟨205, 213, 8, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_118 :
    ltS1aa_boxOk 8 ⟨213, 221, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_119 :
    ltS1aa_boxOk 8 ⟨221, 229, 8, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_120 :
    ltS1aa_boxOk 8 ⟨229, 237, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_121 :
    ltS1aa_boxOk 8 ⟨237, 245, 8, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_122 :
    ltS1aa_boxOk 8 ⟨245, 253, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_123 :
    ltS1aa_boxOk 8 ⟨253, 261, 8, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_124 :
    ltS1aa_boxOk 8 ⟨261, 277, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_125 :
    ltS1aa_boxOk 8 ⟨277, 293, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_126 :
    ltS1aa_boxOk 8 ⟨586, 613, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_127 :
    ltS1aa_boxOk 8 ⟨613, 640, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      8 40 1
      180 16 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      8 40 1
      9 1 (ltS1aa_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_59 <|
  hr
private theorem ltS1aa_sp8_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      8 40 1
      229 8 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      8 40 1
      180 16 (ltS1aa_sp8_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_119 <|
  hr
private theorem ltS1aa_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      8 40 1
      229 8 ltS1aa_sp8_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp8_127 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1aa_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      8 40 1
      9 1 ltS1aa_sp8_boxes = true :=
  ltS1aa_sp8_ok_s0 <|
  ltS1aa_sp8_ok_s1 <|
  ltS1aa_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
