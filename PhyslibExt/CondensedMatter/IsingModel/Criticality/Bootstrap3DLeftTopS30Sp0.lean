/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS30Core

/-!
# Single Spin Chunk 0 for `[0.5060, 0.5075] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS30` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS30_sp2_0 :
    ltS30_boxOk 2 ⟨192, 193, 64, 35, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_1 :
    ltS30_boxOk 2 ⟨193, 195, 64, 35, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_2 :
    ltS30_boxOk 2 ⟨195, 197, 64, 35, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_3 :
    ltS30_boxOk 2 ⟨197, 199, 64, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_4 :
    ltS30_boxOk 2 ⟨199, 203, 64, 35, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_5 :
    ltS30_boxOk 2 ⟨203, 207, 64, 35, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_6 :
    ltS30_boxOk 2 ⟨207, 211, 64, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_7 :
    ltS30_boxOk 2 ⟨211, 215, 64, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_8 :
    ltS30_boxOk 2 ⟨215, 219, 64, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_9 :
    ltS30_boxOk 2 ⟨219, 223, 64, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_10 :
    ltS30_boxOk 2 ⟨223, 227, 64, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_11 :
    ltS30_boxOk 2 ⟨227, 231, 64, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_12 :
    ltS30_boxOk 2 ⟨231, 235, 64, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_13 :
    ltS30_boxOk 2 ⟨235, 239, 64, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_14 :
    ltS30_boxOk 2 ⟨239, 243, 64, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_15 :
    ltS30_boxOk 2 ⟨243, 247, 64, 35, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_16 :
    ltS30_boxOk 2 ⟨247, 251, 64, 35, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_17 :
    ltS30_boxOk 2 ⟨251, 255, 64, 35, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_18 :
    ltS30_boxOk 2 ⟨255, 259, 64, 35, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_19 :
    ltS30_boxOk 2 ⟨259, 263, 64, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_20 :
    ltS30_boxOk 2 ⟨263, 267, 64, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_21 :
    ltS30_boxOk 2 ⟨267, 271, 64, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_22 :
    ltS30_boxOk 2 ⟨271, 275, 64, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_23 :
    ltS30_boxOk 2 ⟨275, 279, 64, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_24 :
    ltS30_boxOk 2 ⟨279, 283, 64, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_25 :
    ltS30_boxOk 2 ⟨283, 287, 64, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_26 :
    ltS30_boxOk 2 ⟨287, 291, 64, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_27 :
    ltS30_boxOk 2 ⟨291, 295, 64, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_28 :
    ltS30_boxOk 2 ⟨295, 299, 64, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_29 :
    ltS30_boxOk 2 ⟨299, 303, 64, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_30 :
    ltS30_boxOk 2 ⟨303, 307, 64, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_31 :
    ltS30_boxOk 2 ⟨307, 311, 64, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_32 :
    ltS30_boxOk 2 ⟨311, 315, 64, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_33 :
    ltS30_boxOk 2 ⟨315, 319, 64, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_34 :
    ltS30_boxOk 2 ⟨319, 323, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_35 :
    ltS30_boxOk 2 ⟨323, 327, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_36 :
    ltS30_boxOk 2 ⟨327, 331, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_37 :
    ltS30_boxOk 2 ⟨331, 335, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_38 :
    ltS30_boxOk 2 ⟨335, 339, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_39 :
    ltS30_boxOk 2 ⟨339, 343, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_40 :
    ltS30_boxOk 2 ⟨343, 347, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_41 :
    ltS30_boxOk 2 ⟨347, 351, 64, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_42 :
    ltS30_boxOk 2 ⟨351, 353, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_43 :
    ltS30_boxOk 2 ⟨353, 355, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_44 :
    ltS30_boxOk 2 ⟨355, 357, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_45 :
    ltS30_boxOk 2 ⟨357, 359, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_46 :
    ltS30_boxOk 2 ⟨359, 361, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_47 :
    ltS30_boxOk 2 ⟨361, 363, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_48 :
    ltS30_boxOk 2 ⟨363, 365, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_49 :
    ltS30_boxOk 2 ⟨365, 367, 64, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_50 :
    ltS30_boxOk 2 ⟨367, 369, 64, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_51 :
    ltS30_boxOk 2 ⟨369, 371, 64, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_52 :
    ltS30_boxOk 2 ⟨371, 373, 64, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_53 :
    ltS30_boxOk 2 ⟨373, 375, 64, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_54 :
    ltS30_boxOk 2 ⟨375, 377, 64, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_55 :
    ltS30_boxOk 2 ⟨377, 379, 64, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_56 :
    ltS30_boxOk 2 ⟨379, 381, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_57 :
    ltS30_boxOk 2 ⟨381, 383, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_58 :
    ltS30_boxOk 2 ⟨383, 385, 64, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_59 :
    ltS30_boxOk 2 ⟨385, 387, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_60 :
    ltS30_boxOk 2 ⟨387, 389, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_61 :
    ltS30_boxOk 2 ⟨389, 391, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_62 :
    ltS30_boxOk 2 ⟨391, 395, 64, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_63 :
    ltS30_boxOk 2 ⟨395, 399, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_64 :
    ltS30_boxOk 2 ⟨399, 403, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_65 :
    ltS30_boxOk 2 ⟨403, 407, 64, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_66 :
    ltS30_boxOk 2 ⟨407, 411, 64, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_67 :
    ltS30_boxOk 2 ⟨411, 415, 64, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_68 :
    ltS30_boxOk 2 ⟨415, 419, 64, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_69 :
    ltS30_boxOk 2 ⟨419, 423, 64, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_70 :
    ltS30_boxOk 2 ⟨423, 431, 64, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_71 :
    ltS30_boxOk 2 ⟨431, 439, 64, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_72 :
    ltS30_boxOk 2 ⟨439, 447, 64, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_73 :
    ltS30_boxOk 2 ⟨447, 455, 64, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_74 :
    ltS30_boxOk 2 ⟨455, 463, 64, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_75 :
    ltS30_boxOk 2 ⟨463, 471, 64, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_76 :
    ltS30_boxOk 2 ⟨471, 479, 64, 33, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_77 :
    ltS30_boxOk 2 ⟨479, 487, 64, 33, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_78 :
    ltS30_boxOk 2 ⟨487, 495, 64, 33, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_79 :
    ltS30_boxOk 2 ⟨495, 511, 64, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_80 :
    ltS30_boxOk 2 ⟨511, 527, 64, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_81 :
    ltS30_boxOk 2 ⟨527, 543, 64, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_82 :
    ltS30_boxOk 2 ⟨543, 559, 64, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_83 :
    ltS30_boxOk 2 ⟨559, 575, 64, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_84 :
    ltS30_boxOk 2 ⟨575, 591, 64, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_85 :
    ltS30_boxOk 2 ⟨591, 607, 64, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_86 :
    ltS30_boxOk 2 ⟨607, 623, 64, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_87 :
    ltS30_boxOk 2 ⟨623, 639, 64, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_88 :
    ltS30_boxOk 2 ⟨639, 655, 64, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_89 :
    ltS30_boxOk 2 ⟨655, 687, 64, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_90 :
    ltS30_boxOk 2 ⟨687, 719, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_91 :
    ltS30_boxOk 2 ⟨719, 751, 64, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_92 :
    ltS30_boxOk 2 ⟨751, 783, 64, 31, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_93 :
    ltS30_boxOk 2 ⟨783, 815, 64, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_94 :
    ltS30_boxOk 2 ⟨815, 847, 64, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_95 :
    ltS30_boxOk 2 ⟨847, 879, 64, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_96 :
    ltS30_boxOk 2 ⟨879, 911, 64, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_97 :
    ltS30_boxOk 2 ⟨911, 943, 64, 29, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_98 :
    ltS30_boxOk 2 ⟨943, 975, 64, 29, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_99 :
    ltS30_boxOk 2 ⟨975, 1007, 64, 29, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_100 :
    ltS30_boxOk 2 ⟨1007, 1039, 64, 29, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_101 :
    ltS30_boxOk 2 ⟨1039, 1071, 64, 28, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_102 :
    ltS30_boxOk 2 ⟨1071, 1135, 64, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_103 :
    ltS30_boxOk 2 ⟨1135, 1199, 64, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_104 :
    ltS30_boxOk 2 ⟨1199, 1263, 64, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_105 :
    ltS30_boxOk 2 ⟨1263, 1327, 64, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_106 :
    ltS30_boxOk 2 ⟨1327, 1391, 64, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_107 :
    ltS30_boxOk 2 ⟨1391, 1455, 64, 26, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_108 :
    ltS30_boxOk 2 ⟨1455, 1519, 64, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_109 :
    ltS30_boxOk 2 ⟨1519, 1583, 64, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_110 :
    ltS30_boxOk 2 ⟨1583, 1647, 64, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_111 :
    ltS30_boxOk 2 ⟨1647, 1711, 64, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_112 :
    ltS30_boxOk 2 ⟨1711, 1775, 64, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_113 :
    ltS30_boxOk 2 ⟨1775, 1839, 64, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_114 :
    ltS30_boxOk 2 ⟨1839, 1903, 64, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_115 :
    ltS30_boxOk 2 ⟨1903, 2031, 64, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_116 :
    ltS30_boxOk 2 ⟨2031, 2159, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_117 :
    ltS30_boxOk 2 ⟨2159, 2287, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_118 :
    ltS30_boxOk 2 ⟨2287, 2415, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_119 :
    ltS30_boxOk 2 ⟨2415, 2543, 64, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_120 :
    ltS30_boxOk 2 ⟨2543, 2671, 64, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_121 :
    ltS30_boxOk 2 ⟨2671, 2799, 64, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_122 :
    ltS30_boxOk 2 ⟨2799, 2927, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_123 :
    ltS30_boxOk 2 ⟨2927, 3055, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_124 :
    ltS30_boxOk 2 ⟨3055, 3183, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_125 :
    ltS30_boxOk 2 ⟨3183, 3311, 64, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_126 :
    ltS30_boxOk 2 ⟨3311, 3439, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_127 :
    ltS30_boxOk 2 ⟨3439, 3567, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_128 :
    ltS30_boxOk 2 ⟨3567, 3823, 64, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_129 :
    ltS30_boxOk 2 ⟨3823, 4079, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_130 :
    ltS30_boxOk 2 ⟨4079, 4335, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_131 :
    ltS30_boxOk 2 ⟨4335, 4608, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      2 72 1
      387 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      2 72 1
      3 1 (ltS30_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_59 <|
  hr
private theorem ltS30_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      2 72 1
      2543 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      2 72 1
      387 64 (ltS30_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_119 <|
  hr
private theorem ltS30_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      2 72 1
      2543 64 ltS30_sp2_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp2_131 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS30_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      2 72 1
      3 1 ltS30_sp2_boxes = true :=
  ltS30_sp2_ok_s0 <|
  ltS30_sp2_ok_s1 <|
  ltS30_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
