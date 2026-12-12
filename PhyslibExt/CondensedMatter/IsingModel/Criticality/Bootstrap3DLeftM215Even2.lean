/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM215Core

/-!
# Mixed Even Continuum Chunk 2 for `[0.5045, 0.5060] x [1.1525, 1.1650]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm215` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm215_ev4_0 :
    lm215_evBoxOk 4 ⟨160, 161, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_1 :
    lm215_evBoxOk 4 ⟨161, 163, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_2 :
    lm215_evBoxOk 4 ⟨163, 165, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_3 :
    lm215_evBoxOk 4 ⟨165, 167, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_4 :
    lm215_evBoxOk 4 ⟨167, 169, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_5 :
    lm215_evBoxOk 4 ⟨169, 171, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_6 :
    lm215_evBoxOk 4 ⟨171, 173, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_7 :
    lm215_evBoxOk 4 ⟨173, 175, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_8 :
    lm215_evBoxOk 4 ⟨175, 176, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_9 :
    lm215_evBoxOk 4 ⟨176, 177, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_10 :
    lm215_evBoxOk 4 ⟨177, 178, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_11 :
    lm215_evBoxOk 4 ⟨178, 179, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_12 :
    lm215_evBoxOk 4 ⟨179, 180, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_13 :
    lm215_evBoxOk 4 ⟨180, 181, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_14 :
    lm215_evBoxOk 4 ⟨181, 182, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_15 :
    lm215_evBoxOk 4 ⟨182, 183, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_16 :
    lm215_evBoxOk 4 ⟨183, 184, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_17 :
    lm215_evBoxOk 4 ⟨184, 185, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_18 :
    lm215_evBoxOk 4 ⟨185, 186, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_19 :
    lm215_evBoxOk 4 ⟨186, 187, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_20 :
    lm215_evBoxOk 4 ⟨187, 188, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_21 :
    lm215_evBoxOk 4 ⟨188, 189, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_22 :
    lm215_evBoxOk 4 ⟨189, 190, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_23 :
    lm215_evBoxOk 4 ⟨190, 191, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_24 :
    lm215_evBoxOk 4 ⟨191, 192, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_25 :
    lm215_evBoxOk 4 ⟨192, 193, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_26 :
    lm215_evBoxOk 4 ⟨193, 194, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_27 :
    lm215_evBoxOk 4 ⟨194, 195, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_28 :
    lm215_evBoxOk 4 ⟨195, 196, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_29 :
    lm215_evBoxOk 4 ⟨196, 197, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_30 :
    lm215_evBoxOk 4 ⟨197, 198, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_31 :
    lm215_evBoxOk 4 ⟨198, 199, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_32 :
    lm215_evBoxOk 4 ⟨199, 200, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_33 :
    lm215_evBoxOk 4 ⟨200, 201, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_34 :
    lm215_evBoxOk 4 ⟨201, 202, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_35 :
    lm215_evBoxOk 4 ⟨202, 203, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_36 :
    lm215_evBoxOk 4 ⟨203, 204, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_37 :
    lm215_evBoxOk 4 ⟨204, 205, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_38 :
    lm215_evBoxOk 4 ⟨205, 206, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_39 :
    lm215_evBoxOk 4 ⟨206, 207, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_40 :
    lm215_evBoxOk 4 ⟨207, 208, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_41 :
    lm215_evBoxOk 4 ⟨208, 209, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_42 :
    lm215_evBoxOk 4 ⟨209, 210, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_43 :
    lm215_evBoxOk 4 ⟨210, 211, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_44 :
    lm215_evBoxOk 4 ⟨211, 213, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_45 :
    lm215_evBoxOk 4 ⟨213, 215, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_46 :
    lm215_evBoxOk 4 ⟨215, 217, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_47 :
    lm215_evBoxOk 4 ⟨217, 219, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_48 :
    lm215_evBoxOk 4 ⟨219, 221, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_49 :
    lm215_evBoxOk 4 ⟨221, 223, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_50 :
    lm215_evBoxOk 4 ⟨223, 225, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_51 :
    lm215_evBoxOk 4 ⟨225, 227, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_52 :
    lm215_evBoxOk 4 ⟨227, 229, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_53 :
    lm215_evBoxOk 4 ⟨229, 231, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_54 :
    lm215_evBoxOk 4 ⟨231, 233, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_55 :
    lm215_evBoxOk 4 ⟨233, 235, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_56 :
    lm215_evBoxOk 4 ⟨235, 237, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_57 :
    lm215_evBoxOk 4 ⟨237, 239, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_58 :
    lm215_evBoxOk 4 ⟨239, 241, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_59 :
    lm215_evBoxOk 4 ⟨241, 243, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_60 :
    lm215_evBoxOk 4 ⟨243, 245, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_61 :
    lm215_evBoxOk 4 ⟨245, 247, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_62 :
    lm215_evBoxOk 4 ⟨247, 249, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_63 :
    lm215_evBoxOk 4 ⟨249, 251, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_64 :
    lm215_evBoxOk 4 ⟨251, 253, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_65 :
    lm215_evBoxOk 4 ⟨253, 255, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_66 :
    lm215_evBoxOk 4 ⟨255, 257, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_67 :
    lm215_evBoxOk 4 ⟨257, 259, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_68 :
    lm215_evBoxOk 4 ⟨259, 261, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_69 :
    lm215_evBoxOk 4 ⟨261, 263, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_70 :
    lm215_evBoxOk 4 ⟨263, 265, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_71 :
    lm215_evBoxOk 4 ⟨265, 267, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_72 :
    lm215_evBoxOk 4 ⟨267, 269, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_73 :
    lm215_evBoxOk 4 ⟨269, 271, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_74 :
    lm215_evBoxOk 4 ⟨271, 273, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_75 :
    lm215_evBoxOk 4 ⟨273, 275, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_76 :
    lm215_evBoxOk 4 ⟨275, 277, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_77 :
    lm215_evBoxOk 4 ⟨277, 279, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_78 :
    lm215_evBoxOk 4 ⟨279, 281, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_79 :
    lm215_evBoxOk 4 ⟨281, 283, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_80 :
    lm215_evBoxOk 4 ⟨283, 285, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_81 :
    lm215_evBoxOk 4 ⟨285, 287, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_82 :
    lm215_evBoxOk 4 ⟨287, 289, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_83 :
    lm215_evBoxOk 4 ⟨289, 291, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_84 :
    lm215_evBoxOk 4 ⟨291, 295, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_85 :
    lm215_evBoxOk 4 ⟨295, 299, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_86 :
    lm215_evBoxOk 4 ⟨299, 303, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_87 :
    lm215_evBoxOk 4 ⟨303, 307, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_88 :
    lm215_evBoxOk 4 ⟨307, 311, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_89 :
    lm215_evBoxOk 4 ⟨311, 315, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_90 :
    lm215_evBoxOk 4 ⟨315, 319, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_91 :
    lm215_evBoxOk 4 ⟨319, 323, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_92 :
    lm215_evBoxOk 4 ⟨323, 327, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_93 :
    lm215_evBoxOk 4 ⟨327, 331, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_94 :
    lm215_evBoxOk 4 ⟨331, 335, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_95 :
    lm215_evBoxOk 4 ⟨335, 339, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_96 :
    lm215_evBoxOk 4 ⟨339, 343, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_97 :
    lm215_evBoxOk 4 ⟨343, 347, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_98 :
    lm215_evBoxOk 4 ⟨347, 351, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_99 :
    lm215_evBoxOk 4 ⟨351, 359, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_100 :
    lm215_evBoxOk 4 ⟨359, 367, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_101 :
    lm215_evBoxOk 4 ⟨367, 375, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_102 :
    lm215_evBoxOk 4 ⟨375, 383, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_103 :
    lm215_evBoxOk 4 ⟨383, 391, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_104 :
    lm215_evBoxOk 4 ⟨391, 399, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_105 :
    lm215_evBoxOk 4 ⟨399, 407, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_106 :
    lm215_evBoxOk 4 ⟨407, 415, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_107 :
    lm215_evBoxOk 4 ⟨415, 423, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_108 :
    lm215_evBoxOk 4 ⟨423, 431, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_109 :
    lm215_evBoxOk 4 ⟨431, 439, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_110 :
    lm215_evBoxOk 4 ⟨439, 447, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_111 :
    lm215_evBoxOk 4 ⟨447, 455, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_112 :
    lm215_evBoxOk 4 ⟨455, 463, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_113 :
    lm215_evBoxOk 4 ⟨463, 471, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_114 :
    lm215_evBoxOk 4 ⟨471, 479, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_115 :
    lm215_evBoxOk 4 ⟨479, 495, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_116 :
    lm215_evBoxOk 4 ⟨495, 511, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_117 :
    lm215_evBoxOk 4 ⟨511, 527, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_118 :
    lm215_evBoxOk 4 ⟨527, 543, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_119 :
    lm215_evBoxOk 4 ⟨543, 559, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_120 :
    lm215_evBoxOk 4 ⟨559, 575, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_121 :
    lm215_evBoxOk 4 ⟨575, 591, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_122 :
    lm215_evBoxOk 4 ⟨591, 607, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_123 :
    lm215_evBoxOk 4 ⟨607, 623, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_124 :
    lm215_evBoxOk 4 ⟨623, 639, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_125 :
    lm215_evBoxOk 4 ⟨639, 655, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_126 :
    lm215_evBoxOk 4 ⟨655, 671, 32, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_127 :
    lm215_evBoxOk 4 ⟨671, 687, 32, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_128 :
    lm215_evBoxOk 4 ⟨687, 703, 32, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_129 :
    lm215_evBoxOk 4 ⟨703, 719, 32, 10, 2, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_130 :
    lm215_evBoxOk 4 ⟨719, 735, 32, 9, 2, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_131 :
    lm215_evBoxOk 4 ⟨735, 767, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_132 :
    lm215_evBoxOk 4 ⟨767, 799, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_133 :
    lm215_evBoxOk 4 ⟨799, 831, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_134 :
    lm215_evBoxOk 4 ⟨831, 863, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_135 :
    lm215_evBoxOk 4 ⟨863, 895, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_136 :
    lm215_evBoxOk 4 ⟨895, 927, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem lm215_ev4_137 :
    lm215_evBoxOk 4 ⟨927, 959, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm215_ev4_138 :
    lm215_evBoxOk 4 ⟨959, 991, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm215_ev4_139 :
    lm215_evBoxOk 4 ⟨991, 1023, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm215_ev4_140 :
    lm215_evBoxOk 4 ⟨1023, 1055, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm215_ev4_141 :
    lm215_evBoxOk 4 ⟨1055, 1087, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm215_ev4_142 :
    lm215_evBoxOk 4 ⟨1087, 1119, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm215_ev4_143 :
    lm215_evBoxOk 4 ⟨1119, 1151, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem lm215_ev4_144 :
    lm215_evBoxOk 4 ⟨1151, 1183, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm215_ev4_145 :
    lm215_evBoxOk 4 ⟨1183, 1215, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm215_ev4_146 :
    lm215_evBoxOk 4 ⟨1215, 1247, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm215_ev4_147 :
    lm215_evBoxOk 4 ⟨1247, 1280, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm215_ev4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm215_m11 lm215_m12 lm215_m22
      lm215_m11Col lm215_m12Col lm215_m22Col
      lm215_hsI lm215_hσI lm215_heI
      4 40 1
      243 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm215_m11 lm215_m12 lm215_m22
      lm215_m11Col lm215_m12Col lm215_m22Col
      lm215_hsI lm215_hσI lm215_heI
      4 40 1
      5 1 (lm215_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_59 <|
  hr
private theorem lm215_ev4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm215_m11 lm215_m12 lm215_m22
      lm215_m11Col lm215_m12Col lm215_m22Col
      lm215_hsI lm215_hσI lm215_heI
      4 40 1
      559 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm215_m11 lm215_m12 lm215_m22
      lm215_m11Col lm215_m12Col lm215_m22Col
      lm215_hsI lm215_hσI lm215_heI
      4 40 1
      243 32 (lm215_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_119 <|
  hr
private theorem lm215_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm215_m11 lm215_m12 lm215_m22
      lm215_m11Col lm215_m12Col lm215_m22Col
      lm215_hsI lm215_hσI lm215_heI
      4 40 1
      559 32 lm215_ev4_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm215_ev4_147 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm215_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm215_m11 lm215_m12 lm215_m22
      lm215_m11Col lm215_m12Col lm215_m22Col
      lm215_hsI lm215_hσI lm215_heI
      4 40 1
      5 1 lm215_ev4_boxes = true :=
  lm215_ev4_ok_s0 <|
  lm215_ev4_ok_s1 <|
  lm215_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
