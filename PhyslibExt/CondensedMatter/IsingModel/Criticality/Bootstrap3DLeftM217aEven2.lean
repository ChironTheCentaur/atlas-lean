/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM217aCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5045, 0.5060] x [1.1775, 1.18375]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm217a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm217a_ev4_0 :
    lm217a_evBoxOk 4 ⟨160, 161, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_1 :
    lm217a_evBoxOk 4 ⟨161, 163, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_2 :
    lm217a_evBoxOk 4 ⟨163, 165, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_3 :
    lm217a_evBoxOk 4 ⟨165, 167, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_4 :
    lm217a_evBoxOk 4 ⟨167, 169, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_5 :
    lm217a_evBoxOk 4 ⟨169, 171, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_6 :
    lm217a_evBoxOk 4 ⟨171, 173, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_7 :
    lm217a_evBoxOk 4 ⟨173, 175, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_8 :
    lm217a_evBoxOk 4 ⟨175, 177, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_9 :
    lm217a_evBoxOk 4 ⟨177, 179, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_10 :
    lm217a_evBoxOk 4 ⟨179, 180, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_11 :
    lm217a_evBoxOk 4 ⟨180, 181, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_12 :
    lm217a_evBoxOk 4 ⟨181, 182, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_13 :
    lm217a_evBoxOk 4 ⟨182, 183, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_14 :
    lm217a_evBoxOk 4 ⟨183, 184, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_15 :
    lm217a_evBoxOk 4 ⟨184, 185, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_16 :
    lm217a_evBoxOk 4 ⟨185, 186, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_17 :
    lm217a_evBoxOk 4 ⟨186, 187, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_18 :
    lm217a_evBoxOk 4 ⟨187, 188, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_19 :
    lm217a_evBoxOk 4 ⟨188, 189, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_20 :
    lm217a_evBoxOk 4 ⟨189, 190, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_21 :
    lm217a_evBoxOk 4 ⟨190, 191, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_22 :
    lm217a_evBoxOk 4 ⟨191, 192, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_23 :
    lm217a_evBoxOk 4 ⟨192, 193, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_24 :
    lm217a_evBoxOk 4 ⟨193, 194, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_25 :
    lm217a_evBoxOk 4 ⟨194, 195, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_26 :
    lm217a_evBoxOk 4 ⟨195, 196, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_27 :
    lm217a_evBoxOk 4 ⟨196, 197, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_28 :
    lm217a_evBoxOk 4 ⟨197, 198, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_29 :
    lm217a_evBoxOk 4 ⟨198, 199, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_30 :
    lm217a_evBoxOk 4 ⟨199, 200, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_31 :
    lm217a_evBoxOk 4 ⟨200, 201, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_32 :
    lm217a_evBoxOk 4 ⟨201, 202, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_33 :
    lm217a_evBoxOk 4 ⟨202, 203, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_34 :
    lm217a_evBoxOk 4 ⟨203, 204, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_35 :
    lm217a_evBoxOk 4 ⟨204, 205, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_36 :
    lm217a_evBoxOk 4 ⟨205, 206, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_37 :
    lm217a_evBoxOk 4 ⟨206, 207, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_38 :
    lm217a_evBoxOk 4 ⟨207, 208, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_39 :
    lm217a_evBoxOk 4 ⟨208, 209, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_40 :
    lm217a_evBoxOk 4 ⟨209, 210, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_41 :
    lm217a_evBoxOk 4 ⟨210, 211, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_42 :
    lm217a_evBoxOk 4 ⟨211, 212, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_43 :
    lm217a_evBoxOk 4 ⟨212, 213, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_44 :
    lm217a_evBoxOk 4 ⟨213, 214, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_45 :
    lm217a_evBoxOk 4 ⟨214, 215, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_46 :
    lm217a_evBoxOk 4 ⟨215, 216, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_47 :
    lm217a_evBoxOk 4 ⟨216, 217, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_48 :
    lm217a_evBoxOk 4 ⟨217, 218, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_49 :
    lm217a_evBoxOk 4 ⟨218, 219, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_50 :
    lm217a_evBoxOk 4 ⟨219, 220, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_51 :
    lm217a_evBoxOk 4 ⟨220, 221, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_52 :
    lm217a_evBoxOk 4 ⟨221, 222, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_53 :
    lm217a_evBoxOk 4 ⟨222, 223, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_54 :
    lm217a_evBoxOk 4 ⟨223, 224, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_55 :
    lm217a_evBoxOk 4 ⟨224, 225, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_56 :
    lm217a_evBoxOk 4 ⟨225, 226, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_57 :
    lm217a_evBoxOk 4 ⟨226, 227, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_58 :
    lm217a_evBoxOk 4 ⟨227, 228, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_59 :
    lm217a_evBoxOk 4 ⟨228, 229, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_60 :
    lm217a_evBoxOk 4 ⟨229, 230, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_61 :
    lm217a_evBoxOk 4 ⟨230, 231, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_62 :
    lm217a_evBoxOk 4 ⟨231, 232, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_63 :
    lm217a_evBoxOk 4 ⟨232, 233, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_64 :
    lm217a_evBoxOk 4 ⟨233, 234, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_65 :
    lm217a_evBoxOk 4 ⟨234, 235, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_66 :
    lm217a_evBoxOk 4 ⟨235, 236, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_67 :
    lm217a_evBoxOk 4 ⟨236, 237, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_68 :
    lm217a_evBoxOk 4 ⟨237, 238, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_69 :
    lm217a_evBoxOk 4 ⟨238, 239, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_70 :
    lm217a_evBoxOk 4 ⟨239, 240, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_71 :
    lm217a_evBoxOk 4 ⟨240, 241, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_72 :
    lm217a_evBoxOk 4 ⟨241, 242, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_73 :
    lm217a_evBoxOk 4 ⟨242, 243, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_74 :
    lm217a_evBoxOk 4 ⟨243, 244, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_75 :
    lm217a_evBoxOk 4 ⟨244, 245, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_76 :
    lm217a_evBoxOk 4 ⟨245, 246, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_77 :
    lm217a_evBoxOk 4 ⟨246, 247, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_78 :
    lm217a_evBoxOk 4 ⟨247, 248, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_79 :
    lm217a_evBoxOk 4 ⟨248, 249, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_80 :
    lm217a_evBoxOk 4 ⟨249, 250, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_81 :
    lm217a_evBoxOk 4 ⟨250, 251, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_82 :
    lm217a_evBoxOk 4 ⟨251, 252, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_83 :
    lm217a_evBoxOk 4 ⟨252, 253, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_84 :
    lm217a_evBoxOk 4 ⟨253, 254, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_85 :
    lm217a_evBoxOk 4 ⟨254, 255, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_86 :
    lm217a_evBoxOk 4 ⟨255, 256, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_87 :
    lm217a_evBoxOk 4 ⟨256, 257, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_88 :
    lm217a_evBoxOk 4 ⟨257, 258, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_89 :
    lm217a_evBoxOk 4 ⟨258, 259, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_90 :
    lm217a_evBoxOk 4 ⟨259, 260, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_91 :
    lm217a_evBoxOk 4 ⟨260, 261, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_92 :
    lm217a_evBoxOk 4 ⟨261, 262, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_93 :
    lm217a_evBoxOk 4 ⟨262, 263, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_94 :
    lm217a_evBoxOk 4 ⟨263, 264, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_95 :
    lm217a_evBoxOk 4 ⟨264, 265, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_96 :
    lm217a_evBoxOk 4 ⟨265, 266, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_97 :
    lm217a_evBoxOk 4 ⟨133, 134, 16, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_98 :
    lm217a_evBoxOk 4 ⟨134, 135, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_99 :
    lm217a_evBoxOk 4 ⟨135, 136, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_100 :
    lm217a_evBoxOk 4 ⟨136, 137, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_101 :
    lm217a_evBoxOk 4 ⟨137, 138, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_102 :
    lm217a_evBoxOk 4 ⟨138, 139, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_103 :
    lm217a_evBoxOk 4 ⟨139, 140, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_104 :
    lm217a_evBoxOk 4 ⟨140, 141, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_105 :
    lm217a_evBoxOk 4 ⟨141, 142, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_106 :
    lm217a_evBoxOk 4 ⟨142, 143, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_107 :
    lm217a_evBoxOk 4 ⟨143, 144, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_108 :
    lm217a_evBoxOk 4 ⟨144, 145, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_109 :
    lm217a_evBoxOk 4 ⟨145, 146, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_110 :
    lm217a_evBoxOk 4 ⟨146, 147, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_111 :
    lm217a_evBoxOk 4 ⟨147, 148, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_112 :
    lm217a_evBoxOk 4 ⟨74, 75, 8, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_113 :
    lm217a_evBoxOk 4 ⟨75, 76, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_114 :
    lm217a_evBoxOk 4 ⟨76, 77, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_115 :
    lm217a_evBoxOk 4 ⟨77, 78, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_116 :
    lm217a_evBoxOk 4 ⟨78, 79, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_117 :
    lm217a_evBoxOk 4 ⟨79, 80, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_118 :
    lm217a_evBoxOk 4 ⟨80, 81, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_119 :
    lm217a_evBoxOk 4 ⟨81, 82, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_120 :
    lm217a_evBoxOk 4 ⟨82, 83, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_121 :
    lm217a_evBoxOk 4 ⟨83, 84, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_122 :
    lm217a_evBoxOk 4 ⟨84, 85, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_123 :
    lm217a_evBoxOk 4 ⟨85, 86, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_124 :
    lm217a_evBoxOk 4 ⟨86, 87, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_125 :
    lm217a_evBoxOk 4 ⟨87, 88, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_126 :
    lm217a_evBoxOk 4 ⟨88, 89, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_127 :
    lm217a_evBoxOk 4 ⟨89, 91, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_128 :
    lm217a_evBoxOk 4 ⟨91, 93, 8, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_129 :
    lm217a_evBoxOk 4 ⟨93, 95, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_130 :
    lm217a_evBoxOk 4 ⟨95, 97, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_131 :
    lm217a_evBoxOk 4 ⟨97, 99, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_132 :
    lm217a_evBoxOk 4 ⟨99, 101, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_133 :
    lm217a_evBoxOk 4 ⟨101, 103, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_134 :
    lm217a_evBoxOk 4 ⟨103, 105, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_135 :
    lm217a_evBoxOk 4 ⟨105, 107, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_136 :
    lm217a_evBoxOk 4 ⟨107, 109, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_137 :
    lm217a_evBoxOk 4 ⟨109, 111, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_138 :
    lm217a_evBoxOk 4 ⟨111, 113, 8, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_139 :
    lm217a_evBoxOk 4 ⟨113, 115, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_140 :
    lm217a_evBoxOk 4 ⟨115, 117, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_141 :
    lm217a_evBoxOk 4 ⟨117, 119, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_142 :
    lm217a_evBoxOk 4 ⟨119, 123, 8, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_143 :
    lm217a_evBoxOk 4 ⟨123, 127, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_144 :
    lm217a_evBoxOk 4 ⟨127, 131, 8, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_145 :
    lm217a_evBoxOk 4 ⟨131, 135, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_146 :
    lm217a_evBoxOk 4 ⟨135, 139, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_147 :
    lm217a_evBoxOk 4 ⟨139, 143, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_148 :
    lm217a_evBoxOk 4 ⟨143, 147, 8, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_149 :
    lm217a_evBoxOk 4 ⟨147, 151, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_150 :
    lm217a_evBoxOk 4 ⟨151, 155, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_151 :
    lm217a_evBoxOk 4 ⟨155, 159, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_152 :
    lm217a_evBoxOk 4 ⟨159, 163, 8, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_153 :
    lm217a_evBoxOk 4 ⟨163, 167, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_154 :
    lm217a_evBoxOk 4 ⟨167, 171, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_155 :
    lm217a_evBoxOk 4 ⟨171, 175, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_156 :
    lm217a_evBoxOk 4 ⟨175, 179, 8, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_157 :
    lm217a_evBoxOk 4 ⟨179, 183, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_158 :
    lm217a_evBoxOk 4 ⟨183, 187, 8, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_159 :
    lm217a_evBoxOk 4 ⟨187, 195, 8, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_160 :
    lm217a_evBoxOk 4 ⟨195, 203, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_161 :
    lm217a_evBoxOk 4 ⟨203, 211, 8, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_162 :
    lm217a_evBoxOk 4 ⟨211, 219, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_163 :
    lm217a_evBoxOk 4 ⟨219, 227, 8, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_164 :
    lm217a_evBoxOk 4 ⟨227, 235, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_165 :
    lm217a_evBoxOk 4 ⟨235, 243, 8, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_166 :
    lm217a_evBoxOk 4 ⟨243, 251, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_167 :
    lm217a_evBoxOk 4 ⟨251, 259, 8, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_168 :
    lm217a_evBoxOk 4 ⟨259, 267, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_169 :
    lm217a_evBoxOk 4 ⟨267, 275, 8, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_170 :
    lm217a_evBoxOk 4 ⟨275, 283, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_171 :
    lm217a_evBoxOk 4 ⟨283, 291, 8, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_172 :
    lm217a_evBoxOk 4 ⟨291, 299, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_173 :
    lm217a_evBoxOk 4 ⟨299, 307, 8, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_174 :
    lm217a_evBoxOk 4 ⟨307, 320, 8, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm217a_ev4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217a_m11 lm217a_m12 lm217a_m22
      lm217a_m11Col lm217a_m12Col lm217a_m22Col
      lm217a_hsI lm217a_hσI lm217a_heI
      4 40 1
      229 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217a_m11 lm217a_m12 lm217a_m22
      lm217a_m11Col lm217a_m12Col lm217a_m22Col
      lm217a_hsI lm217a_hσI lm217a_heI
      4 40 1
      5 1 (lm217a_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_59 <|
  hr
private theorem lm217a_ev4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217a_m11 lm217a_m12 lm217a_m22
      lm217a_m11Col lm217a_m12Col lm217a_m22Col
      lm217a_hsI lm217a_hσI lm217a_heI
      4 40 1
      82 8 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217a_m11 lm217a_m12 lm217a_m22
      lm217a_m11Col lm217a_m12Col lm217a_m22Col
      lm217a_hsI lm217a_hσI lm217a_heI
      4 40 1
      229 32 (lm217a_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_119 <|
  hr
private theorem lm217a_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217a_m11 lm217a_m12 lm217a_m22
      lm217a_m11Col lm217a_m12Col lm217a_m22Col
      lm217a_hsI lm217a_hσI lm217a_heI
      4 40 1
      82 8 lm217a_ev4_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm217a_ev4_174 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm217a_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217a_m11 lm217a_m12 lm217a_m22
      lm217a_m11Col lm217a_m12Col lm217a_m22Col
      lm217a_hsI lm217a_hσI lm217a_heI
      4 40 1
      5 1 lm217a_ev4_boxes = true :=
  lm217a_ev4_ok_s0 <|
  lm217a_ev4_ok_s1 <|
  lm217a_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
