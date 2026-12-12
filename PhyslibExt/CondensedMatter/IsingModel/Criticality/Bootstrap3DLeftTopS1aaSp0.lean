/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1aaCore

/-!
# Single-Correlator Spinning Continuum Chunk 0 for `[0.500000, 0.500750], e >= 1.0900` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS1aa` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1aa_sp2_0 :
    ltS1aa_boxOk 2 ⟨192, 193, 64, 19, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_1 :
    ltS1aa_boxOk 2 ⟨193, 195, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_2 :
    ltS1aa_boxOk 2 ⟨195, 199, 64, 19, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_3 :
    ltS1aa_boxOk 2 ⟨199, 203, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_4 :
    ltS1aa_boxOk 2 ⟨203, 207, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_5 :
    ltS1aa_boxOk 2 ⟨207, 211, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_6 :
    ltS1aa_boxOk 2 ⟨211, 215, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_7 :
    ltS1aa_boxOk 2 ⟨215, 219, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_8 :
    ltS1aa_boxOk 2 ⟨219, 223, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_9 :
    ltS1aa_boxOk 2 ⟨223, 227, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_10 :
    ltS1aa_boxOk 2 ⟨227, 235, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_11 :
    ltS1aa_boxOk 2 ⟨235, 243, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_12 :
    ltS1aa_boxOk 2 ⟨243, 251, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_13 :
    ltS1aa_boxOk 2 ⟨251, 259, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_14 :
    ltS1aa_boxOk 2 ⟨259, 267, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_15 :
    ltS1aa_boxOk 2 ⟨267, 275, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_16 :
    ltS1aa_boxOk 2 ⟨275, 283, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_17 :
    ltS1aa_boxOk 2 ⟨283, 291, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_18 :
    ltS1aa_boxOk 2 ⟨291, 299, 64, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_19 :
    ltS1aa_boxOk 2 ⟨299, 303, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_20 :
    ltS1aa_boxOk 2 ⟨303, 307, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_21 :
    ltS1aa_boxOk 2 ⟨307, 311, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_22 :
    ltS1aa_boxOk 2 ⟨311, 315, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_23 :
    ltS1aa_boxOk 2 ⟨315, 319, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_24 :
    ltS1aa_boxOk 2 ⟨319, 323, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_25 :
    ltS1aa_boxOk 2 ⟨323, 327, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_26 :
    ltS1aa_boxOk 2 ⟨327, 331, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_27 :
    ltS1aa_boxOk 2 ⟨331, 335, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_28 :
    ltS1aa_boxOk 2 ⟨335, 339, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_29 :
    ltS1aa_boxOk 2 ⟨339, 343, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_30 :
    ltS1aa_boxOk 2 ⟨343, 347, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_31 :
    ltS1aa_boxOk 2 ⟨347, 351, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_32 :
    ltS1aa_boxOk 2 ⟨351, 355, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_33 :
    ltS1aa_boxOk 2 ⟨355, 359, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_34 :
    ltS1aa_boxOk 2 ⟨359, 363, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_35 :
    ltS1aa_boxOk 2 ⟨363, 367, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_36 :
    ltS1aa_boxOk 2 ⟨367, 371, 64, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_37 :
    ltS1aa_boxOk 2 ⟨371, 373, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_38 :
    ltS1aa_boxOk 2 ⟨373, 375, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_39 :
    ltS1aa_boxOk 2 ⟨375, 377, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_40 :
    ltS1aa_boxOk 2 ⟨377, 379, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_41 :
    ltS1aa_boxOk 2 ⟨379, 381, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_42 :
    ltS1aa_boxOk 2 ⟨381, 383, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_43 :
    ltS1aa_boxOk 2 ⟨383, 385, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_44 :
    ltS1aa_boxOk 2 ⟨385, 387, 64, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_45 :
    ltS1aa_boxOk 2 ⟨387, 389, 64, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_46 :
    ltS1aa_boxOk 2 ⟨389, 391, 64, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_47 :
    ltS1aa_boxOk 2 ⟨391, 392, 64, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_48 :
    ltS1aa_boxOk 2 ⟨392, 393, 64, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_49 :
    ltS1aa_boxOk 2 ⟨393, 394, 64, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_50 :
    ltS1aa_boxOk 2 ⟨394, 395, 64, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_51 :
    ltS1aa_boxOk 2 ⟨395, 396, 64, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_52 :
    ltS1aa_boxOk 2 ⟨396, 397, 64, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_53 :
    ltS1aa_boxOk 2 ⟨397, 398, 64, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_54 :
    ltS1aa_boxOk 2 ⟨398, 399, 64, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_55 :
    ltS1aa_boxOk 2 ⟨399, 400, 64, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_56 :
    ltS1aa_boxOk 2 ⟨400, 401, 64, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_57 :
    ltS1aa_boxOk 2 ⟨401, 402, 64, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_58 :
    ltS1aa_boxOk 2 ⟨402, 403, 64, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_59 :
    ltS1aa_boxOk 2 ⟨403, 404, 64, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_60 :
    ltS1aa_boxOk 2 ⟨404, 405, 64, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_61 :
    ltS1aa_boxOk 2 ⟨405, 406, 64, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_62 :
    ltS1aa_boxOk 2 ⟨203, 204, 32, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_63 :
    ltS1aa_boxOk 2 ⟨204, 205, 32, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_64 :
    ltS1aa_boxOk 2 ⟨205, 206, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_65 :
    ltS1aa_boxOk 2 ⟨206, 207, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_66 :
    ltS1aa_boxOk 2 ⟨207, 208, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_67 :
    ltS1aa_boxOk 2 ⟨208, 209, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_68 :
    ltS1aa_boxOk 2 ⟨209, 210, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_69 :
    ltS1aa_boxOk 2 ⟨210, 211, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_70 :
    ltS1aa_boxOk 2 ⟨211, 212, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_71 :
    ltS1aa_boxOk 2 ⟨212, 213, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_72 :
    ltS1aa_boxOk 2 ⟨213, 215, 32, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_73 :
    ltS1aa_boxOk 2 ⟨215, 217, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_74 :
    ltS1aa_boxOk 2 ⟨217, 219, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_75 :
    ltS1aa_boxOk 2 ⟨219, 221, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_76 :
    ltS1aa_boxOk 2 ⟨221, 223, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_77 :
    ltS1aa_boxOk 2 ⟨223, 225, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_78 :
    ltS1aa_boxOk 2 ⟨225, 227, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_79 :
    ltS1aa_boxOk 2 ⟨227, 229, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_80 :
    ltS1aa_boxOk 2 ⟨229, 231, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_81 :
    ltS1aa_boxOk 2 ⟨231, 233, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_82 :
    ltS1aa_boxOk 2 ⟨233, 235, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_83 :
    ltS1aa_boxOk 2 ⟨235, 237, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_84 :
    ltS1aa_boxOk 2 ⟨237, 241, 32, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_85 :
    ltS1aa_boxOk 2 ⟨241, 245, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_86 :
    ltS1aa_boxOk 2 ⟨245, 249, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_87 :
    ltS1aa_boxOk 2 ⟨249, 253, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_88 :
    ltS1aa_boxOk 2 ⟨253, 257, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_89 :
    ltS1aa_boxOk 2 ⟨257, 261, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_90 :
    ltS1aa_boxOk 2 ⟨261, 265, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_91 :
    ltS1aa_boxOk 2 ⟨265, 269, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_92 :
    ltS1aa_boxOk 2 ⟨269, 273, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_93 :
    ltS1aa_boxOk 2 ⟨273, 277, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_94 :
    ltS1aa_boxOk 2 ⟨277, 281, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_95 :
    ltS1aa_boxOk 2 ⟨281, 285, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_96 :
    ltS1aa_boxOk 2 ⟨285, 289, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_97 :
    ltS1aa_boxOk 2 ⟨289, 293, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_98 :
    ltS1aa_boxOk 2 ⟨293, 297, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_99 :
    ltS1aa_boxOk 2 ⟨297, 301, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_100 :
    ltS1aa_boxOk 2 ⟨301, 309, 32, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_101 :
    ltS1aa_boxOk 2 ⟨309, 317, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_102 :
    ltS1aa_boxOk 2 ⟨317, 325, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_103 :
    ltS1aa_boxOk 2 ⟨325, 333, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_104 :
    ltS1aa_boxOk 2 ⟨333, 341, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_105 :
    ltS1aa_boxOk 2 ⟨341, 349, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_106 :
    ltS1aa_boxOk 2 ⟨349, 357, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_107 :
    ltS1aa_boxOk 2 ⟨357, 365, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_108 :
    ltS1aa_boxOk 2 ⟨365, 373, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_109 :
    ltS1aa_boxOk 2 ⟨373, 381, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_110 :
    ltS1aa_boxOk 2 ⟨381, 389, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_111 :
    ltS1aa_boxOk 2 ⟨389, 397, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_112 :
    ltS1aa_boxOk 2 ⟨397, 405, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_113 :
    ltS1aa_boxOk 2 ⟨405, 413, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_114 :
    ltS1aa_boxOk 2 ⟨413, 421, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_115 :
    ltS1aa_boxOk 2 ⟨421, 429, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_116 :
    ltS1aa_boxOk 2 ⟨429, 437, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_117 :
    ltS1aa_boxOk 2 ⟨437, 453, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_118 :
    ltS1aa_boxOk 2 ⟨453, 469, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_119 :
    ltS1aa_boxOk 2 ⟨469, 485, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_120 :
    ltS1aa_boxOk 2 ⟨485, 501, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_121 :
    ltS1aa_boxOk 2 ⟨501, 517, 32, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_122 :
    ltS1aa_boxOk 2 ⟨517, 533, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_123 :
    ltS1aa_boxOk 2 ⟨533, 549, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_124 :
    ltS1aa_boxOk 2 ⟨549, 565, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_125 :
    ltS1aa_boxOk 2 ⟨565, 581, 32, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_126 :
    ltS1aa_boxOk 2 ⟨581, 597, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_127 :
    ltS1aa_boxOk 2 ⟨597, 613, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_128 :
    ltS1aa_boxOk 2 ⟨613, 629, 32, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_129 :
    ltS1aa_boxOk 2 ⟨629, 661, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_130 :
    ltS1aa_boxOk 2 ⟨661, 693, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_131 :
    ltS1aa_boxOk 2 ⟨693, 725, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_132 :
    ltS1aa_boxOk 2 ⟨725, 757, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_133 :
    ltS1aa_boxOk 2 ⟨757, 789, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_134 :
    ltS1aa_boxOk 2 ⟨789, 821, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_135 :
    ltS1aa_boxOk 2 ⟨821, 853, 32, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_136 :
    ltS1aa_boxOk 2 ⟨853, 885, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_137 :
    ltS1aa_boxOk 2 ⟨885, 917, 32, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_138 :
    ltS1aa_boxOk 2 ⟨917, 949, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_139 :
    ltS1aa_boxOk 2 ⟨949, 981, 32, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_140 :
    ltS1aa_boxOk 2 ⟨981, 1045, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_141 :
    ltS1aa_boxOk 2 ⟨1045, 1109, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_142 :
    ltS1aa_boxOk 2 ⟨1109, 1173, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_143 :
    ltS1aa_boxOk 2 ⟨2346, 2453, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_144 :
    ltS1aa_boxOk 2 ⟨2453, 2560, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      2 40 1
      404 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      2 40 1
      3 1 (ltS1aa_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_59 <|
  hr
private theorem ltS1aa_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      2 40 1
      485 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      2 40 1
      404 64 (ltS1aa_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_119 <|
  hr
private theorem ltS1aa_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      2 40 1
      485 32 ltS1aa_sp2_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp2_144 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1aa_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      2 40 1
      3 1 ltS1aa_sp2_boxes = true :=
  ltS1aa_sp2_ok_s0 <|
  ltS1aa_sp2_ok_s1 <|
  ltS1aa_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
