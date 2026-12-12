/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207bbCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5030, 0.5045] x [1.186875, 1.1900]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm207bb` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm207bb_ev4_0 :
    lm207bb_evBoxOk 4 ⟨160, 161, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_1 :
    lm207bb_evBoxOk 4 ⟨161, 163, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_2 :
    lm207bb_evBoxOk 4 ⟨163, 165, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_3 :
    lm207bb_evBoxOk 4 ⟨165, 167, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_4 :
    lm207bb_evBoxOk 4 ⟨167, 169, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_5 :
    lm207bb_evBoxOk 4 ⟨169, 171, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_6 :
    lm207bb_evBoxOk 4 ⟨171, 173, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_7 :
    lm207bb_evBoxOk 4 ⟨173, 175, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_8 :
    lm207bb_evBoxOk 4 ⟨175, 177, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_9 :
    lm207bb_evBoxOk 4 ⟨177, 179, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_10 :
    lm207bb_evBoxOk 4 ⟨179, 181, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_11 :
    lm207bb_evBoxOk 4 ⟨181, 182, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_12 :
    lm207bb_evBoxOk 4 ⟨182, 183, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_13 :
    lm207bb_evBoxOk 4 ⟨183, 184, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_14 :
    lm207bb_evBoxOk 4 ⟨184, 185, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_15 :
    lm207bb_evBoxOk 4 ⟨185, 186, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_16 :
    lm207bb_evBoxOk 4 ⟨186, 187, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_17 :
    lm207bb_evBoxOk 4 ⟨187, 188, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_18 :
    lm207bb_evBoxOk 4 ⟨188, 189, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_19 :
    lm207bb_evBoxOk 4 ⟨189, 190, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_20 :
    lm207bb_evBoxOk 4 ⟨190, 191, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_21 :
    lm207bb_evBoxOk 4 ⟨191, 192, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_22 :
    lm207bb_evBoxOk 4 ⟨192, 193, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_23 :
    lm207bb_evBoxOk 4 ⟨193, 194, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_24 :
    lm207bb_evBoxOk 4 ⟨194, 195, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_25 :
    lm207bb_evBoxOk 4 ⟨195, 196, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_26 :
    lm207bb_evBoxOk 4 ⟨196, 197, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_27 :
    lm207bb_evBoxOk 4 ⟨197, 198, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_28 :
    lm207bb_evBoxOk 4 ⟨198, 199, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_29 :
    lm207bb_evBoxOk 4 ⟨199, 200, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_30 :
    lm207bb_evBoxOk 4 ⟨200, 201, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_31 :
    lm207bb_evBoxOk 4 ⟨201, 202, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_32 :
    lm207bb_evBoxOk 4 ⟨202, 203, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_33 :
    lm207bb_evBoxOk 4 ⟨203, 204, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_34 :
    lm207bb_evBoxOk 4 ⟨204, 205, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_35 :
    lm207bb_evBoxOk 4 ⟨205, 206, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_36 :
    lm207bb_evBoxOk 4 ⟨206, 207, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_37 :
    lm207bb_evBoxOk 4 ⟨207, 208, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_38 :
    lm207bb_evBoxOk 4 ⟨208, 209, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_39 :
    lm207bb_evBoxOk 4 ⟨209, 210, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_40 :
    lm207bb_evBoxOk 4 ⟨210, 211, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_41 :
    lm207bb_evBoxOk 4 ⟨211, 212, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_42 :
    lm207bb_evBoxOk 4 ⟨212, 213, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_43 :
    lm207bb_evBoxOk 4 ⟨213, 214, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_44 :
    lm207bb_evBoxOk 4 ⟨214, 215, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_45 :
    lm207bb_evBoxOk 4 ⟨215, 216, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_46 :
    lm207bb_evBoxOk 4 ⟨216, 217, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_47 :
    lm207bb_evBoxOk 4 ⟨217, 218, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_48 :
    lm207bb_evBoxOk 4 ⟨218, 219, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_49 :
    lm207bb_evBoxOk 4 ⟨219, 220, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_50 :
    lm207bb_evBoxOk 4 ⟨220, 221, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_51 :
    lm207bb_evBoxOk 4 ⟨221, 222, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_52 :
    lm207bb_evBoxOk 4 ⟨222, 223, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_53 :
    lm207bb_evBoxOk 4 ⟨223, 224, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_54 :
    lm207bb_evBoxOk 4 ⟨224, 225, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_55 :
    lm207bb_evBoxOk 4 ⟨225, 226, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_56 :
    lm207bb_evBoxOk 4 ⟨226, 227, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_57 :
    lm207bb_evBoxOk 4 ⟨227, 228, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_58 :
    lm207bb_evBoxOk 4 ⟨228, 229, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_59 :
    lm207bb_evBoxOk 4 ⟨229, 230, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_60 :
    lm207bb_evBoxOk 4 ⟨230, 231, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_61 :
    lm207bb_evBoxOk 4 ⟨231, 232, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_62 :
    lm207bb_evBoxOk 4 ⟨232, 233, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_63 :
    lm207bb_evBoxOk 4 ⟨233, 234, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_64 :
    lm207bb_evBoxOk 4 ⟨234, 235, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_65 :
    lm207bb_evBoxOk 4 ⟨235, 236, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_66 :
    lm207bb_evBoxOk 4 ⟨236, 237, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_67 :
    lm207bb_evBoxOk 4 ⟨237, 238, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_68 :
    lm207bb_evBoxOk 4 ⟨238, 239, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_69 :
    lm207bb_evBoxOk 4 ⟨239, 240, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_70 :
    lm207bb_evBoxOk 4 ⟨240, 241, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_71 :
    lm207bb_evBoxOk 4 ⟨241, 242, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_72 :
    lm207bb_evBoxOk 4 ⟨242, 243, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_73 :
    lm207bb_evBoxOk 4 ⟨243, 244, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_74 :
    lm207bb_evBoxOk 4 ⟨244, 245, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_75 :
    lm207bb_evBoxOk 4 ⟨245, 246, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_76 :
    lm207bb_evBoxOk 4 ⟨246, 247, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_77 :
    lm207bb_evBoxOk 4 ⟨247, 248, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_78 :
    lm207bb_evBoxOk 4 ⟨248, 249, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_79 :
    lm207bb_evBoxOk 4 ⟨249, 250, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_80 :
    lm207bb_evBoxOk 4 ⟨250, 251, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_81 :
    lm207bb_evBoxOk 4 ⟨251, 252, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_82 :
    lm207bb_evBoxOk 4 ⟨252, 253, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_83 :
    lm207bb_evBoxOk 4 ⟨253, 254, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_84 :
    lm207bb_evBoxOk 4 ⟨254, 255, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_85 :
    lm207bb_evBoxOk 4 ⟨255, 256, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_86 :
    lm207bb_evBoxOk 4 ⟨256, 257, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_87 :
    lm207bb_evBoxOk 4 ⟨257, 258, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_88 :
    lm207bb_evBoxOk 4 ⟨258, 259, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_89 :
    lm207bb_evBoxOk 4 ⟨259, 260, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_90 :
    lm207bb_evBoxOk 4 ⟨260, 261, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_91 :
    lm207bb_evBoxOk 4 ⟨261, 262, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_92 :
    lm207bb_evBoxOk 4 ⟨262, 263, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_93 :
    lm207bb_evBoxOk 4 ⟨263, 264, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_94 :
    lm207bb_evBoxOk 4 ⟨264, 265, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_95 :
    lm207bb_evBoxOk 4 ⟨265, 266, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_96 :
    lm207bb_evBoxOk 4 ⟨266, 267, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_97 :
    lm207bb_evBoxOk 4 ⟨267, 268, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_98 :
    lm207bb_evBoxOk 4 ⟨268, 269, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_99 :
    lm207bb_evBoxOk 4 ⟨269, 270, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_100 :
    lm207bb_evBoxOk 4 ⟨270, 271, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_101 :
    lm207bb_evBoxOk 4 ⟨271, 273, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_102 :
    lm207bb_evBoxOk 4 ⟨273, 275, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_103 :
    lm207bb_evBoxOk 4 ⟨275, 277, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_104 :
    lm207bb_evBoxOk 4 ⟨277, 279, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_105 :
    lm207bb_evBoxOk 4 ⟨279, 281, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_106 :
    lm207bb_evBoxOk 4 ⟨281, 283, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_107 :
    lm207bb_evBoxOk 4 ⟨283, 285, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_108 :
    lm207bb_evBoxOk 4 ⟨285, 287, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_109 :
    lm207bb_evBoxOk 4 ⟨287, 289, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_110 :
    lm207bb_evBoxOk 4 ⟨289, 291, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_111 :
    lm207bb_evBoxOk 4 ⟨291, 293, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_112 :
    lm207bb_evBoxOk 4 ⟨293, 295, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_113 :
    lm207bb_evBoxOk 4 ⟨295, 297, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_114 :
    lm207bb_evBoxOk 4 ⟨297, 299, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_115 :
    lm207bb_evBoxOk 4 ⟨299, 303, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_116 :
    lm207bb_evBoxOk 4 ⟨303, 307, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_117 :
    lm207bb_evBoxOk 4 ⟨307, 311, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_118 :
    lm207bb_evBoxOk 4 ⟨311, 315, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_119 :
    lm207bb_evBoxOk 4 ⟨315, 319, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_120 :
    lm207bb_evBoxOk 4 ⟨319, 323, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_121 :
    lm207bb_evBoxOk 4 ⟨323, 327, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_122 :
    lm207bb_evBoxOk 4 ⟨327, 331, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_123 :
    lm207bb_evBoxOk 4 ⟨331, 335, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_124 :
    lm207bb_evBoxOk 4 ⟨335, 339, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_125 :
    lm207bb_evBoxOk 4 ⟨339, 343, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_126 :
    lm207bb_evBoxOk 4 ⟨343, 347, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_127 :
    lm207bb_evBoxOk 4 ⟨347, 351, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_128 :
    lm207bb_evBoxOk 4 ⟨351, 355, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_129 :
    lm207bb_evBoxOk 4 ⟨355, 363, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_130 :
    lm207bb_evBoxOk 4 ⟨363, 371, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_131 :
    lm207bb_evBoxOk 4 ⟨371, 379, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_132 :
    lm207bb_evBoxOk 4 ⟨379, 387, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_133 :
    lm207bb_evBoxOk 4 ⟨387, 395, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_134 :
    lm207bb_evBoxOk 4 ⟨395, 403, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_135 :
    lm207bb_evBoxOk 4 ⟨403, 411, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_136 :
    lm207bb_evBoxOk 4 ⟨411, 419, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_137 :
    lm207bb_evBoxOk 4 ⟨419, 427, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_138 :
    lm207bb_evBoxOk 4 ⟨427, 435, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_139 :
    lm207bb_evBoxOk 4 ⟨435, 443, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_140 :
    lm207bb_evBoxOk 4 ⟨443, 451, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_141 :
    lm207bb_evBoxOk 4 ⟨451, 459, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_142 :
    lm207bb_evBoxOk 4 ⟨459, 467, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_143 :
    lm207bb_evBoxOk 4 ⟨467, 475, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_144 :
    lm207bb_evBoxOk 4 ⟨475, 483, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_145 :
    lm207bb_evBoxOk 4 ⟨483, 499, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_146 :
    lm207bb_evBoxOk 4 ⟨499, 515, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_147 :
    lm207bb_evBoxOk 4 ⟨515, 531, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_148 :
    lm207bb_evBoxOk 4 ⟨531, 547, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_149 :
    lm207bb_evBoxOk 4 ⟨547, 563, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_150 :
    lm207bb_evBoxOk 4 ⟨563, 579, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_151 :
    lm207bb_evBoxOk 4 ⟨579, 595, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_152 :
    lm207bb_evBoxOk 4 ⟨595, 611, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_153 :
    lm207bb_evBoxOk 4 ⟨611, 627, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_154 :
    lm207bb_evBoxOk 4 ⟨627, 643, 32, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_155 :
    lm207bb_evBoxOk 4 ⟨643, 659, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_156 :
    lm207bb_evBoxOk 4 ⟨659, 675, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_157 :
    lm207bb_evBoxOk 4 ⟨675, 691, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_158 :
    lm207bb_evBoxOk 4 ⟨691, 707, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_159 :
    lm207bb_evBoxOk 4 ⟨707, 723, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_160 :
    lm207bb_evBoxOk 4 ⟨723, 739, 32, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_161 :
    lm207bb_evBoxOk 4 ⟨739, 771, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_162 :
    lm207bb_evBoxOk 4 ⟨771, 803, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_163 :
    lm207bb_evBoxOk 4 ⟨803, 835, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_164 :
    lm207bb_evBoxOk 4 ⟨835, 867, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_165 :
    lm207bb_evBoxOk 4 ⟨867, 899, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_166 :
    lm207bb_evBoxOk 4 ⟨899, 931, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_167 :
    lm207bb_evBoxOk 4 ⟨931, 963, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_168 :
    lm207bb_evBoxOk 4 ⟨963, 995, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_169 :
    lm207bb_evBoxOk 4 ⟨995, 1027, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_170 :
    lm207bb_evBoxOk 4 ⟨1027, 1059, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_171 :
    lm207bb_evBoxOk 4 ⟨1059, 1091, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_172 :
    lm207bb_evBoxOk 4 ⟨1091, 1123, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_173 :
    lm207bb_evBoxOk 4 ⟨1123, 1155, 32, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_174 :
    lm207bb_evBoxOk 4 ⟨1155, 1187, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_175 :
    lm207bb_evBoxOk 4 ⟨1187, 1219, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_176 :
    lm207bb_evBoxOk 4 ⟨2438, 2499, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_177 :
    lm207bb_evBoxOk 4 ⟨2499, 2560, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm207bb_ev4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_m11 lm207bb_m12 lm207bb_m22
      lm207bb_m11Col lm207bb_m12Col lm207bb_m22Col
      lm207bb_hsI lm207bb_hσI lm207bb_heI
      4 40 1
      230 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_m11 lm207bb_m12 lm207bb_m22
      lm207bb_m11Col lm207bb_m12Col lm207bb_m22Col
      lm207bb_hsI lm207bb_hσI lm207bb_heI
      4 40 1
      5 1 (lm207bb_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_59 <|
  hr
private theorem lm207bb_ev4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_m11 lm207bb_m12 lm207bb_m22
      lm207bb_m11Col lm207bb_m12Col lm207bb_m22Col
      lm207bb_hsI lm207bb_hσI lm207bb_heI
      4 40 1
      319 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_m11 lm207bb_m12 lm207bb_m22
      lm207bb_m11Col lm207bb_m12Col lm207bb_m22Col
      lm207bb_hsI lm207bb_hσI lm207bb_heI
      4 40 1
      230 32 (lm207bb_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_119 <|
  hr
private theorem lm207bb_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_m11 lm207bb_m12 lm207bb_m22
      lm207bb_m11Col lm207bb_m12Col lm207bb_m22Col
      lm207bb_hsI lm207bb_hσI lm207bb_heI
      4 40 1
      319 32 lm207bb_ev4_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm207bb_ev4_177 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm207bb_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207bb_m11 lm207bb_m12 lm207bb_m22
      lm207bb_m11Col lm207bb_m12Col lm207bb_m22Col
      lm207bb_hsI lm207bb_hσI lm207bb_heI
      4 40 1
      5 1 lm207bb_ev4_boxes = true :=
  lm207bb_ev4_ok_s0 <|
  lm207bb_ev4_ok_s1 <|
  lm207bb_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
