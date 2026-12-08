/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM210aCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5045, 0.5060] x [1.0900, 1.09625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm210a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm210a_ev2_0 :
    lm210a_evBoxOk 2 ⟨192, 193, 64, 19, 8, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_1 :
    lm210a_evBoxOk 2 ⟨193, 195, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_2 :
    lm210a_evBoxOk 2 ⟨195, 199, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_3 :
    lm210a_evBoxOk 2 ⟨199, 203, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_4 :
    lm210a_evBoxOk 2 ⟨203, 207, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_5 :
    lm210a_evBoxOk 2 ⟨207, 211, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_6 :
    lm210a_evBoxOk 2 ⟨211, 215, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_7 :
    lm210a_evBoxOk 2 ⟨215, 219, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_8 :
    lm210a_evBoxOk 2 ⟨219, 223, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_9 :
    lm210a_evBoxOk 2 ⟨223, 227, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_10 :
    lm210a_evBoxOk 2 ⟨227, 231, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_11 :
    lm210a_evBoxOk 2 ⟨231, 235, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_12 :
    lm210a_evBoxOk 2 ⟨235, 239, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_13 :
    lm210a_evBoxOk 2 ⟨239, 243, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_14 :
    lm210a_evBoxOk 2 ⟨243, 247, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_15 :
    lm210a_evBoxOk 2 ⟨247, 251, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_16 :
    lm210a_evBoxOk 2 ⟨251, 255, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_17 :
    lm210a_evBoxOk 2 ⟨255, 259, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_18 :
    lm210a_evBoxOk 2 ⟨259, 263, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_19 :
    lm210a_evBoxOk 2 ⟨263, 267, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_20 :
    lm210a_evBoxOk 2 ⟨267, 271, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_21 :
    lm210a_evBoxOk 2 ⟨271, 275, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_22 :
    lm210a_evBoxOk 2 ⟨275, 279, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_23 :
    lm210a_evBoxOk 2 ⟨279, 283, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_24 :
    lm210a_evBoxOk 2 ⟨283, 287, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_25 :
    lm210a_evBoxOk 2 ⟨287, 291, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_26 :
    lm210a_evBoxOk 2 ⟨291, 295, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_27 :
    lm210a_evBoxOk 2 ⟨295, 299, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_28 :
    lm210a_evBoxOk 2 ⟨299, 303, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_29 :
    lm210a_evBoxOk 2 ⟨303, 307, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_30 :
    lm210a_evBoxOk 2 ⟨307, 311, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_31 :
    lm210a_evBoxOk 2 ⟨311, 315, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_32 :
    lm210a_evBoxOk 2 ⟨315, 319, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_33 :
    lm210a_evBoxOk 2 ⟨319, 323, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_34 :
    lm210a_evBoxOk 2 ⟨323, 327, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_35 :
    lm210a_evBoxOk 2 ⟨327, 331, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_36 :
    lm210a_evBoxOk 2 ⟨331, 335, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_37 :
    lm210a_evBoxOk 2 ⟨335, 339, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_38 :
    lm210a_evBoxOk 2 ⟨339, 343, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_39 :
    lm210a_evBoxOk 2 ⟨343, 347, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_40 :
    lm210a_evBoxOk 2 ⟨347, 351, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_41 :
    lm210a_evBoxOk 2 ⟨351, 355, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_42 :
    lm210a_evBoxOk 2 ⟨355, 359, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_43 :
    lm210a_evBoxOk 2 ⟨359, 363, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_44 :
    lm210a_evBoxOk 2 ⟨363, 367, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_45 :
    lm210a_evBoxOk 2 ⟨367, 371, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_46 :
    lm210a_evBoxOk 2 ⟨371, 375, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_47 :
    lm210a_evBoxOk 2 ⟨375, 379, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_48 :
    lm210a_evBoxOk 2 ⟨379, 383, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_49 :
    lm210a_evBoxOk 2 ⟨383, 387, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_50 :
    lm210a_evBoxOk 2 ⟨387, 391, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_51 :
    lm210a_evBoxOk 2 ⟨391, 395, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_52 :
    lm210a_evBoxOk 2 ⟨395, 399, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_53 :
    lm210a_evBoxOk 2 ⟨399, 403, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_54 :
    lm210a_evBoxOk 2 ⟨403, 407, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_55 :
    lm210a_evBoxOk 2 ⟨407, 411, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_56 :
    lm210a_evBoxOk 2 ⟨411, 415, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_57 :
    lm210a_evBoxOk 2 ⟨415, 419, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_58 :
    lm210a_evBoxOk 2 ⟨419, 423, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_59 :
    lm210a_evBoxOk 2 ⟨423, 427, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_60 :
    lm210a_evBoxOk 2 ⟨427, 431, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_61 :
    lm210a_evBoxOk 2 ⟨431, 435, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_62 :
    lm210a_evBoxOk 2 ⟨435, 439, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_63 :
    lm210a_evBoxOk 2 ⟨439, 443, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_64 :
    lm210a_evBoxOk 2 ⟨443, 447, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_65 :
    lm210a_evBoxOk 2 ⟨447, 451, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_66 :
    lm210a_evBoxOk 2 ⟨451, 455, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_67 :
    lm210a_evBoxOk 2 ⟨455, 459, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_68 :
    lm210a_evBoxOk 2 ⟨459, 463, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_69 :
    lm210a_evBoxOk 2 ⟨463, 467, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_70 :
    lm210a_evBoxOk 2 ⟨467, 471, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_71 :
    lm210a_evBoxOk 2 ⟨471, 475, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_72 :
    lm210a_evBoxOk 2 ⟨475, 479, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_73 :
    lm210a_evBoxOk 2 ⟨479, 483, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_74 :
    lm210a_evBoxOk 2 ⟨483, 487, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_75 :
    lm210a_evBoxOk 2 ⟨487, 491, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_76 :
    lm210a_evBoxOk 2 ⟨491, 495, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_77 :
    lm210a_evBoxOk 2 ⟨495, 499, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_78 :
    lm210a_evBoxOk 2 ⟨499, 503, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_79 :
    lm210a_evBoxOk 2 ⟨503, 511, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_80 :
    lm210a_evBoxOk 2 ⟨511, 519, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_81 :
    lm210a_evBoxOk 2 ⟨519, 527, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_82 :
    lm210a_evBoxOk 2 ⟨527, 535, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_83 :
    lm210a_evBoxOk 2 ⟨535, 543, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_84 :
    lm210a_evBoxOk 2 ⟨543, 551, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_85 :
    lm210a_evBoxOk 2 ⟨551, 559, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_86 :
    lm210a_evBoxOk 2 ⟨559, 567, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_87 :
    lm210a_evBoxOk 2 ⟨567, 575, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_88 :
    lm210a_evBoxOk 2 ⟨575, 583, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_89 :
    lm210a_evBoxOk 2 ⟨583, 591, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_90 :
    lm210a_evBoxOk 2 ⟨591, 599, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_91 :
    lm210a_evBoxOk 2 ⟨599, 607, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_92 :
    lm210a_evBoxOk 2 ⟨607, 615, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_93 :
    lm210a_evBoxOk 2 ⟨615, 623, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_94 :
    lm210a_evBoxOk 2 ⟨623, 631, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_95 :
    lm210a_evBoxOk 2 ⟨631, 639, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_96 :
    lm210a_evBoxOk 2 ⟨639, 647, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_97 :
    lm210a_evBoxOk 2 ⟨647, 655, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_98 :
    lm210a_evBoxOk 2 ⟨655, 671, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_99 :
    lm210a_evBoxOk 2 ⟨671, 687, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_100 :
    lm210a_evBoxOk 2 ⟨687, 703, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_101 :
    lm210a_evBoxOk 2 ⟨703, 719, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_102 :
    lm210a_evBoxOk 2 ⟨719, 735, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_103 :
    lm210a_evBoxOk 2 ⟨735, 751, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_104 :
    lm210a_evBoxOk 2 ⟨751, 767, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_105 :
    lm210a_evBoxOk 2 ⟨767, 783, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_106 :
    lm210a_evBoxOk 2 ⟨783, 799, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_107 :
    lm210a_evBoxOk 2 ⟨799, 815, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_108 :
    lm210a_evBoxOk 2 ⟨815, 831, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_109 :
    lm210a_evBoxOk 2 ⟨831, 847, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_110 :
    lm210a_evBoxOk 2 ⟨847, 863, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_111 :
    lm210a_evBoxOk 2 ⟨863, 879, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_112 :
    lm210a_evBoxOk 2 ⟨879, 895, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_113 :
    lm210a_evBoxOk 2 ⟨895, 911, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_114 :
    lm210a_evBoxOk 2 ⟨911, 927, 64, 13, 2, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_115 :
    lm210a_evBoxOk 2 ⟨927, 959, 64, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_116 :
    lm210a_evBoxOk 2 ⟨959, 991, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_117 :
    lm210a_evBoxOk 2 ⟨991, 1023, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_118 :
    lm210a_evBoxOk 2 ⟨1023, 1055, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_119 :
    lm210a_evBoxOk 2 ⟨1055, 1087, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_120 :
    lm210a_evBoxOk 2 ⟨1087, 1119, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_121 :
    lm210a_evBoxOk 2 ⟨1119, 1151, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_122 :
    lm210a_evBoxOk 2 ⟨1151, 1183, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_123 :
    lm210a_evBoxOk 2 ⟨1183, 1215, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_124 :
    lm210a_evBoxOk 2 ⟨1215, 1247, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_125 :
    lm210a_evBoxOk 2 ⟨1247, 1279, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_126 :
    lm210a_evBoxOk 2 ⟨1279, 1311, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_127 :
    lm210a_evBoxOk 2 ⟨1311, 1343, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_128 :
    lm210a_evBoxOk 2 ⟨1343, 1375, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_129 :
    lm210a_evBoxOk 2 ⟨1375, 1407, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_130 :
    lm210a_evBoxOk 2 ⟨1407, 1439, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_131 :
    lm210a_evBoxOk 2 ⟨1439, 1471, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_132 :
    lm210a_evBoxOk 2 ⟨1471, 1535, 64, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_133 :
    lm210a_evBoxOk 2 ⟨1535, 1599, 64, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_134 :
    lm210a_evBoxOk 2 ⟨1599, 1663, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_135 :
    lm210a_evBoxOk 2 ⟨1663, 1727, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_136 :
    lm210a_evBoxOk 2 ⟨1727, 1791, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_137 :
    lm210a_evBoxOk 2 ⟨1791, 1855, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_138 :
    lm210a_evBoxOk 2 ⟨1855, 1919, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_139 :
    lm210a_evBoxOk 2 ⟨1919, 1983, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_140 :
    lm210a_evBoxOk 2 ⟨1983, 2047, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_141 :
    lm210a_evBoxOk 2 ⟨2047, 2111, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_142 :
    lm210a_evBoxOk 2 ⟨2111, 2175, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_143 :
    lm210a_evBoxOk 2 ⟨2175, 2239, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_144 :
    lm210a_evBoxOk 2 ⟨2239, 2303, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_145 :
    lm210a_evBoxOk 2 ⟨2303, 2367, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_146 :
    lm210a_evBoxOk 2 ⟨2367, 2431, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_147 :
    lm210a_evBoxOk 2 ⟨2431, 2495, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_148 :
    lm210a_evBoxOk 2 ⟨2495, 2560, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm210a_ev2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_m11 lm210a_m12 lm210a_m22
      lm210a_m11Col lm210a_m12Col lm210a_m22Col
      lm210a_hsI lm210a_hσI lm210a_heI
      2 40 1
      427 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_m11 lm210a_m12 lm210a_m22
      lm210a_m11Col lm210a_m12Col lm210a_m22Col
      lm210a_hsI lm210a_hσI lm210a_heI
      2 40 1
      3 1 (lm210a_ev2_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_59 <|
  hr
private theorem lm210a_ev2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_m11 lm210a_m12 lm210a_m22
      lm210a_m11Col lm210a_m12Col lm210a_m22Col
      lm210a_hsI lm210a_hσI lm210a_heI
      2 40 1
      1087 64 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_m11 lm210a_m12 lm210a_m22
      lm210a_m11Col lm210a_m12Col lm210a_m22Col
      lm210a_hsI lm210a_hσI lm210a_heI
      2 40 1
      427 64 (lm210a_ev2_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_119 <|
  hr
private theorem lm210a_ev2_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_m11 lm210a_m12 lm210a_m22
      lm210a_m11Col lm210a_m12Col lm210a_m22Col
      lm210a_hsI lm210a_hσI lm210a_heI
      2 40 1
      1087 64 lm210a_ev2_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm210a_ev2_148 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm210a_ev2_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm210a_m11 lm210a_m12 lm210a_m22
      lm210a_m11Col lm210a_m12Col lm210a_m22Col
      lm210a_hsI lm210a_hσI lm210a_heI
      2 40 1
      3 1 lm210a_ev2_boxes = true :=
  lm210a_ev2_ok_s0 <|
  lm210a_ev2_ok_s1 <|
  lm210a_ev2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
