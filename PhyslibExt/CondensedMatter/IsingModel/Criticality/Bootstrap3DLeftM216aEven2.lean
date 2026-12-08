/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM216aCore

/-!
# Mixed Even Continuum Chunk 2 for `[0.5045, 0.5060] x [1.1650, 1.17125]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `lm216a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm216a_ev4_0 :
    lm216a_evBoxOk 4 ⟨160, 161, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_1 :
    lm216a_evBoxOk 4 ⟨161, 163, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_2 :
    lm216a_evBoxOk 4 ⟨163, 165, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_3 :
    lm216a_evBoxOk 4 ⟨165, 167, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_4 :
    lm216a_evBoxOk 4 ⟨167, 169, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_5 :
    lm216a_evBoxOk 4 ⟨169, 171, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_6 :
    lm216a_evBoxOk 4 ⟨171, 173, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_7 :
    lm216a_evBoxOk 4 ⟨173, 175, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_8 :
    lm216a_evBoxOk 4 ⟨175, 177, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_9 :
    lm216a_evBoxOk 4 ⟨177, 178, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_10 :
    lm216a_evBoxOk 4 ⟨178, 179, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_11 :
    lm216a_evBoxOk 4 ⟨179, 180, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_12 :
    lm216a_evBoxOk 4 ⟨180, 181, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_13 :
    lm216a_evBoxOk 4 ⟨181, 182, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_14 :
    lm216a_evBoxOk 4 ⟨182, 183, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_15 :
    lm216a_evBoxOk 4 ⟨183, 184, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_16 :
    lm216a_evBoxOk 4 ⟨184, 185, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_17 :
    lm216a_evBoxOk 4 ⟨185, 186, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_18 :
    lm216a_evBoxOk 4 ⟨186, 187, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_19 :
    lm216a_evBoxOk 4 ⟨187, 188, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_20 :
    lm216a_evBoxOk 4 ⟨188, 189, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_21 :
    lm216a_evBoxOk 4 ⟨189, 190, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_22 :
    lm216a_evBoxOk 4 ⟨190, 191, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_23 :
    lm216a_evBoxOk 4 ⟨191, 192, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_24 :
    lm216a_evBoxOk 4 ⟨192, 193, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_25 :
    lm216a_evBoxOk 4 ⟨193, 194, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_26 :
    lm216a_evBoxOk 4 ⟨194, 195, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_27 :
    lm216a_evBoxOk 4 ⟨195, 196, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_28 :
    lm216a_evBoxOk 4 ⟨196, 197, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_29 :
    lm216a_evBoxOk 4 ⟨197, 198, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_30 :
    lm216a_evBoxOk 4 ⟨198, 199, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_31 :
    lm216a_evBoxOk 4 ⟨199, 200, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_32 :
    lm216a_evBoxOk 4 ⟨200, 201, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_33 :
    lm216a_evBoxOk 4 ⟨201, 202, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_34 :
    lm216a_evBoxOk 4 ⟨202, 203, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_35 :
    lm216a_evBoxOk 4 ⟨203, 204, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_36 :
    lm216a_evBoxOk 4 ⟨204, 205, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_37 :
    lm216a_evBoxOk 4 ⟨205, 206, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_38 :
    lm216a_evBoxOk 4 ⟨206, 207, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_39 :
    lm216a_evBoxOk 4 ⟨207, 208, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_40 :
    lm216a_evBoxOk 4 ⟨208, 209, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_41 :
    lm216a_evBoxOk 4 ⟨209, 210, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_42 :
    lm216a_evBoxOk 4 ⟨210, 211, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_43 :
    lm216a_evBoxOk 4 ⟨211, 212, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_44 :
    lm216a_evBoxOk 4 ⟨212, 213, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_45 :
    lm216a_evBoxOk 4 ⟨213, 215, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_46 :
    lm216a_evBoxOk 4 ⟨215, 217, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_47 :
    lm216a_evBoxOk 4 ⟨217, 219, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_48 :
    lm216a_evBoxOk 4 ⟨219, 221, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_49 :
    lm216a_evBoxOk 4 ⟨221, 223, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_50 :
    lm216a_evBoxOk 4 ⟨223, 225, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_51 :
    lm216a_evBoxOk 4 ⟨225, 227, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_52 :
    lm216a_evBoxOk 4 ⟨227, 229, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_53 :
    lm216a_evBoxOk 4 ⟨229, 231, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_54 :
    lm216a_evBoxOk 4 ⟨231, 233, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_55 :
    lm216a_evBoxOk 4 ⟨233, 235, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_56 :
    lm216a_evBoxOk 4 ⟨235, 237, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_57 :
    lm216a_evBoxOk 4 ⟨237, 239, 32, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_58 :
    lm216a_evBoxOk 4 ⟨239, 240, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_59 :
    lm216a_evBoxOk 4 ⟨240, 241, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_60 :
    lm216a_evBoxOk 4 ⟨241, 242, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_61 :
    lm216a_evBoxOk 4 ⟨242, 243, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_62 :
    lm216a_evBoxOk 4 ⟨243, 244, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_63 :
    lm216a_evBoxOk 4 ⟨244, 245, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_64 :
    lm216a_evBoxOk 4 ⟨245, 246, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_65 :
    lm216a_evBoxOk 4 ⟨246, 247, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_66 :
    lm216a_evBoxOk 4 ⟨247, 248, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_67 :
    lm216a_evBoxOk 4 ⟨248, 249, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_68 :
    lm216a_evBoxOk 4 ⟨249, 250, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_69 :
    lm216a_evBoxOk 4 ⟨250, 251, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_70 :
    lm216a_evBoxOk 4 ⟨251, 252, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_71 :
    lm216a_evBoxOk 4 ⟨126, 127, 16, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_72 :
    lm216a_evBoxOk 4 ⟨127, 128, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_73 :
    lm216a_evBoxOk 4 ⟨128, 129, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_74 :
    lm216a_evBoxOk 4 ⟨129, 130, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_75 :
    lm216a_evBoxOk 4 ⟨130, 131, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_76 :
    lm216a_evBoxOk 4 ⟨131, 132, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_77 :
    lm216a_evBoxOk 4 ⟨132, 133, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_78 :
    lm216a_evBoxOk 4 ⟨133, 134, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_79 :
    lm216a_evBoxOk 4 ⟨134, 135, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_80 :
    lm216a_evBoxOk 4 ⟨135, 136, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_81 :
    lm216a_evBoxOk 4 ⟨136, 137, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_82 :
    lm216a_evBoxOk 4 ⟨137, 138, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_83 :
    lm216a_evBoxOk 4 ⟨138, 139, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_84 :
    lm216a_evBoxOk 4 ⟨139, 140, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_85 :
    lm216a_evBoxOk 4 ⟨140, 141, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_86 :
    lm216a_evBoxOk 4 ⟨141, 142, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_87 :
    lm216a_evBoxOk 4 ⟨142, 143, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_88 :
    lm216a_evBoxOk 4 ⟨143, 144, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_89 :
    lm216a_evBoxOk 4 ⟨144, 145, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_90 :
    lm216a_evBoxOk 4 ⟨145, 146, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_91 :
    lm216a_evBoxOk 4 ⟨73, 74, 8, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_92 :
    lm216a_evBoxOk 4 ⟨74, 75, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_93 :
    lm216a_evBoxOk 4 ⟨75, 76, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_94 :
    lm216a_evBoxOk 4 ⟨76, 77, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_95 :
    lm216a_evBoxOk 4 ⟨77, 78, 8, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_96 :
    lm216a_evBoxOk 4 ⟨78, 79, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_97 :
    lm216a_evBoxOk 4 ⟨79, 80, 8, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_98 :
    lm216a_evBoxOk 4 ⟨80, 81, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_99 :
    lm216a_evBoxOk 4 ⟨81, 82, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_100 :
    lm216a_evBoxOk 4 ⟨82, 83, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_101 :
    lm216a_evBoxOk 4 ⟨83, 84, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_102 :
    lm216a_evBoxOk 4 ⟨84, 85, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_103 :
    lm216a_evBoxOk 4 ⟨85, 86, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_104 :
    lm216a_evBoxOk 4 ⟨86, 87, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_105 :
    lm216a_evBoxOk 4 ⟨87, 88, 8, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_106 :
    lm216a_evBoxOk 4 ⟨44, 45, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_107 :
    lm216a_evBoxOk 4 ⟨45, 46, 4, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_108 :
    lm216a_evBoxOk 4 ⟨46, 47, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_109 :
    lm216a_evBoxOk 4 ⟨47, 48, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_110 :
    lm216a_evBoxOk 4 ⟨48, 49, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_111 :
    lm216a_evBoxOk 4 ⟨49, 50, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_112 :
    lm216a_evBoxOk 4 ⟨50, 51, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_113 :
    lm216a_evBoxOk 4 ⟨51, 52, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_114 :
    lm216a_evBoxOk 4 ⟨52, 53, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_115 :
    lm216a_evBoxOk 4 ⟨53, 54, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_116 :
    lm216a_evBoxOk 4 ⟨54, 55, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_117 :
    lm216a_evBoxOk 4 ⟨55, 56, 4, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_118 :
    lm216a_evBoxOk 4 ⟨56, 57, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_119 :
    lm216a_evBoxOk 4 ⟨57, 58, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_120 :
    lm216a_evBoxOk 4 ⟨58, 59, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_121 :
    lm216a_evBoxOk 4 ⟨59, 60, 4, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_122 :
    lm216a_evBoxOk 4 ⟨30, 31, 2, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_123 :
    lm216a_evBoxOk 4 ⟨31, 32, 2, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_124 :
    lm216a_evBoxOk 4 ⟨32, 33, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_125 :
    lm216a_evBoxOk 4 ⟨33, 34, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_126 :
    lm216a_evBoxOk 4 ⟨34, 35, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_127 :
    lm216a_evBoxOk 4 ⟨35, 36, 2, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_128 :
    lm216a_evBoxOk 4 ⟨36, 37, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_129 :
    lm216a_evBoxOk 4 ⟨37, 38, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_130 :
    lm216a_evBoxOk 4 ⟨38, 39, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_131 :
    lm216a_evBoxOk 4 ⟨39, 40, 2, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_132 :
    lm216a_evBoxOk 4 ⟨40, 41, 2, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_133 :
    lm216a_evBoxOk 4 ⟨41, 42, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_134 :
    lm216a_evBoxOk 4 ⟨42, 43, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_135 :
    lm216a_evBoxOk 4 ⟨43, 44, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_136 :
    lm216a_evBoxOk 4 ⟨44, 45, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_137 :
    lm216a_evBoxOk 4 ⟨45, 46, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_138 :
    lm216a_evBoxOk 4 ⟨23, 24, 1, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_139 :
    lm216a_evBoxOk 4 ⟨24, 25, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_140 :
    lm216a_evBoxOk 4 ⟨25, 26, 1, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_141 :
    lm216a_evBoxOk 4 ⟨26, 27, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_142 :
    lm216a_evBoxOk 4 ⟨27, 28, 1, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_143 :
    lm216a_evBoxOk 4 ⟨28, 29, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_144 :
    lm216a_evBoxOk 4 ⟨29, 30, 1, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_145 :
    lm216a_evBoxOk 4 ⟨30, 31, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_146 :
    lm216a_evBoxOk 4 ⟨31, 32, 1, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_147 :
    lm216a_evBoxOk 4 ⟨32, 33, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_148 :
    lm216a_evBoxOk 4 ⟨33, 34, 1, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_149 :
    lm216a_evBoxOk 4 ⟨34, 35, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_150 :
    lm216a_evBoxOk 4 ⟨35, 36, 1, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_151 :
    lm216a_evBoxOk 4 ⟨36, 37, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_152 :
    lm216a_evBoxOk 4 ⟨37, 38, 1, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_153 :
    lm216a_evBoxOk 4 ⟨38, 39, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_154 :
    lm216a_evBoxOk 4 ⟨39, 40, 1, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem lm216a_ev4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216a_m11 lm216a_m12 lm216a_m22
      lm216a_m11Col lm216a_m12Col lm216a_m22Col
      lm216a_hsI lm216a_hσI lm216a_heI
      4 40 1
      241 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216a_m11 lm216a_m12 lm216a_m22
      lm216a_m11Col lm216a_m12Col lm216a_m22Col
      lm216a_hsI lm216a_hσI lm216a_heI
      4 40 1
      5 1 (lm216a_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_59 <|
  hr
private theorem lm216a_ev4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216a_m11 lm216a_m12 lm216a_m22
      lm216a_m11Col lm216a_m12Col lm216a_m22Col
      lm216a_hsI lm216a_hσI lm216a_heI
      4 40 1
      58 4 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216a_m11 lm216a_m12 lm216a_m22
      lm216a_m11Col lm216a_m12Col lm216a_m22Col
      lm216a_hsI lm216a_hσI lm216a_heI
      4 40 1
      241 32 (lm216a_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_119 <|
  hr
private theorem lm216a_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216a_m11 lm216a_m12 lm216a_m22
      lm216a_m11Col lm216a_m12Col lm216a_m22Col
      lm216a_hsI lm216a_hσI lm216a_heI
      4 40 1
      58 4 lm216a_ev4_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216a_ev4_154 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm216a_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216a_m11 lm216a_m12 lm216a_m22
      lm216a_m11Col lm216a_m12Col lm216a_m22Col
      lm216a_hsI lm216a_hσI lm216a_heI
      4 40 1
      5 1 lm216a_ev4_boxes = true :=
  lm216a_ev4_ok_s0 <|
  lm216a_ev4_ok_s1 <|
  lm216a_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
