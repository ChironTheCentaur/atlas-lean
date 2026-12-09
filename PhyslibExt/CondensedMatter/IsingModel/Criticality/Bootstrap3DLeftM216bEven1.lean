/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM216bCore

/-!
# Mixed Even Continuum Chunk 1 for `[0.5045, 0.5060] x [1.17125, 1.1775]` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `lm216b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm216b_ev2_0 :
    lm216b_evBoxOk 2 ⟨96, 97, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_1 :
    lm216b_evBoxOk 2 ⟨97, 99, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_2 :
    lm216b_evBoxOk 2 ⟨99, 101, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_3 :
    lm216b_evBoxOk 2 ⟨101, 103, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_4 :
    lm216b_evBoxOk 2 ⟨103, 105, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_5 :
    lm216b_evBoxOk 2 ⟨105, 107, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_6 :
    lm216b_evBoxOk 2 ⟨107, 109, 32, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_7 :
    lm216b_evBoxOk 2 ⟨109, 111, 32, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_8 :
    lm216b_evBoxOk 2 ⟨111, 113, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_9 :
    lm216b_evBoxOk 2 ⟨113, 115, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_10 :
    lm216b_evBoxOk 2 ⟨115, 117, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_11 :
    lm216b_evBoxOk 2 ⟨117, 119, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_12 :
    lm216b_evBoxOk 2 ⟨119, 121, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_13 :
    lm216b_evBoxOk 2 ⟨121, 123, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_14 :
    lm216b_evBoxOk 2 ⟨123, 125, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_15 :
    lm216b_evBoxOk 2 ⟨125, 127, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_16 :
    lm216b_evBoxOk 2 ⟨127, 129, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_17 :
    lm216b_evBoxOk 2 ⟨129, 131, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_18 :
    lm216b_evBoxOk 2 ⟨131, 133, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_19 :
    lm216b_evBoxOk 2 ⟨133, 135, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_20 :
    lm216b_evBoxOk 2 ⟨135, 137, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_21 :
    lm216b_evBoxOk 2 ⟨137, 139, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_22 :
    lm216b_evBoxOk 2 ⟨139, 141, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_23 :
    lm216b_evBoxOk 2 ⟨141, 143, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_24 :
    lm216b_evBoxOk 2 ⟨143, 145, 32, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_25 :
    lm216b_evBoxOk 2 ⟨145, 146, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_26 :
    lm216b_evBoxOk 2 ⟨146, 147, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_27 :
    lm216b_evBoxOk 2 ⟨147, 148, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_28 :
    lm216b_evBoxOk 2 ⟨148, 149, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_29 :
    lm216b_evBoxOk 2 ⟨149, 150, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_30 :
    lm216b_evBoxOk 2 ⟨150, 151, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_31 :
    lm216b_evBoxOk 2 ⟨151, 152, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_32 :
    lm216b_evBoxOk 2 ⟨152, 153, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_33 :
    lm216b_evBoxOk 2 ⟨153, 154, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_34 :
    lm216b_evBoxOk 2 ⟨154, 155, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_35 :
    lm216b_evBoxOk 2 ⟨155, 156, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_36 :
    lm216b_evBoxOk 2 ⟨156, 157, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_37 :
    lm216b_evBoxOk 2 ⟨157, 158, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_38 :
    lm216b_evBoxOk 2 ⟨158, 159, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_39 :
    lm216b_evBoxOk 2 ⟨159, 160, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_40 :
    lm216b_evBoxOk 2 ⟨160, 161, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_41 :
    lm216b_evBoxOk 2 ⟨161, 162, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_42 :
    lm216b_evBoxOk 2 ⟨162, 163, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_43 :
    lm216b_evBoxOk 2 ⟨163, 164, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_44 :
    lm216b_evBoxOk 2 ⟨164, 165, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_45 :
    lm216b_evBoxOk 2 ⟨165, 166, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_46 :
    lm216b_evBoxOk 2 ⟨166, 167, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_47 :
    lm216b_evBoxOk 2 ⟨167, 168, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_48 :
    lm216b_evBoxOk 2 ⟨168, 169, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_49 :
    lm216b_evBoxOk 2 ⟨169, 170, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_50 :
    lm216b_evBoxOk 2 ⟨170, 171, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_51 :
    lm216b_evBoxOk 2 ⟨171, 172, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_52 :
    lm216b_evBoxOk 2 ⟨172, 173, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_53 :
    lm216b_evBoxOk 2 ⟨173, 174, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_54 :
    lm216b_evBoxOk 2 ⟨174, 175, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_55 :
    lm216b_evBoxOk 2 ⟨175, 176, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_56 :
    lm216b_evBoxOk 2 ⟨176, 177, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_57 :
    lm216b_evBoxOk 2 ⟨177, 178, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_58 :
    lm216b_evBoxOk 2 ⟨178, 179, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_59 :
    lm216b_evBoxOk 2 ⟨179, 180, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_60 :
    lm216b_evBoxOk 2 ⟨180, 181, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_61 :
    lm216b_evBoxOk 2 ⟨181, 182, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_62 :
    lm216b_evBoxOk 2 ⟨182, 183, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_63 :
    lm216b_evBoxOk 2 ⟨183, 184, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_64 :
    lm216b_evBoxOk 2 ⟨184, 185, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_65 :
    lm216b_evBoxOk 2 ⟨185, 186, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_66 :
    lm216b_evBoxOk 2 ⟨186, 187, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_67 :
    lm216b_evBoxOk 2 ⟨187, 188, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_68 :
    lm216b_evBoxOk 2 ⟨188, 189, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_69 :
    lm216b_evBoxOk 2 ⟨189, 190, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_70 :
    lm216b_evBoxOk 2 ⟨190, 191, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_71 :
    lm216b_evBoxOk 2 ⟨191, 192, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_72 :
    lm216b_evBoxOk 2 ⟨192, 193, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_73 :
    lm216b_evBoxOk 2 ⟨193, 194, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_74 :
    lm216b_evBoxOk 2 ⟨194, 195, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_75 :
    lm216b_evBoxOk 2 ⟨195, 196, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_76 :
    lm216b_evBoxOk 2 ⟨196, 197, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_77 :
    lm216b_evBoxOk 2 ⟨197, 198, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_78 :
    lm216b_evBoxOk 2 ⟨198, 199, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_79 :
    lm216b_evBoxOk 2 ⟨199, 200, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_80 :
    lm216b_evBoxOk 2 ⟨200, 201, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_81 :
    lm216b_evBoxOk 2 ⟨201, 202, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_82 :
    lm216b_evBoxOk 2 ⟨202, 203, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_83 :
    lm216b_evBoxOk 2 ⟨203, 204, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_84 :
    lm216b_evBoxOk 2 ⟨204, 205, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_85 :
    lm216b_evBoxOk 2 ⟨205, 206, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_86 :
    lm216b_evBoxOk 2 ⟨206, 207, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_87 :
    lm216b_evBoxOk 2 ⟨207, 208, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_88 :
    lm216b_evBoxOk 2 ⟨208, 209, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_89 :
    lm216b_evBoxOk 2 ⟨209, 210, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_90 :
    lm216b_evBoxOk 2 ⟨210, 211, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_91 :
    lm216b_evBoxOk 2 ⟨211, 212, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_92 :
    lm216b_evBoxOk 2 ⟨212, 213, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_93 :
    lm216b_evBoxOk 2 ⟨213, 214, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_94 :
    lm216b_evBoxOk 2 ⟨214, 215, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_95 :
    lm216b_evBoxOk 2 ⟨215, 216, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_96 :
    lm216b_evBoxOk 2 ⟨216, 217, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_97 :
    lm216b_evBoxOk 2 ⟨217, 218, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_98 :
    lm216b_evBoxOk 2 ⟨218, 219, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_99 :
    lm216b_evBoxOk 2 ⟨219, 220, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_100 :
    lm216b_evBoxOk 2 ⟨220, 221, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_101 :
    lm216b_evBoxOk 2 ⟨221, 222, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_102 :
    lm216b_evBoxOk 2 ⟨222, 223, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_103 :
    lm216b_evBoxOk 2 ⟨223, 224, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_104 :
    lm216b_evBoxOk 2 ⟨224, 225, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_105 :
    lm216b_evBoxOk 2 ⟨225, 226, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_106 :
    lm216b_evBoxOk 2 ⟨226, 227, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_107 :
    lm216b_evBoxOk 2 ⟨227, 228, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_108 :
    lm216b_evBoxOk 2 ⟨228, 229, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_109 :
    lm216b_evBoxOk 2 ⟨229, 230, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_110 :
    lm216b_evBoxOk 2 ⟨230, 231, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_111 :
    lm216b_evBoxOk 2 ⟨231, 232, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_112 :
    lm216b_evBoxOk 2 ⟨232, 233, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_113 :
    lm216b_evBoxOk 2 ⟨233, 234, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_114 :
    lm216b_evBoxOk 2 ⟨234, 235, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_115 :
    lm216b_evBoxOk 2 ⟨235, 236, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_116 :
    lm216b_evBoxOk 2 ⟨236, 237, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_117 :
    lm216b_evBoxOk 2 ⟨237, 238, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_118 :
    lm216b_evBoxOk 2 ⟨238, 239, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_119 :
    lm216b_evBoxOk 2 ⟨239, 240, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_120 :
    lm216b_evBoxOk 2 ⟨120, 121, 16, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_121 :
    lm216b_evBoxOk 2 ⟨121, 122, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_122 :
    lm216b_evBoxOk 2 ⟨122, 123, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_123 :
    lm216b_evBoxOk 2 ⟨123, 124, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_124 :
    lm216b_evBoxOk 2 ⟨124, 125, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_125 :
    lm216b_evBoxOk 2 ⟨125, 126, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_126 :
    lm216b_evBoxOk 2 ⟨126, 127, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_127 :
    lm216b_evBoxOk 2 ⟨127, 128, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_128 :
    lm216b_evBoxOk 2 ⟨128, 129, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_129 :
    lm216b_evBoxOk 2 ⟨129, 130, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_130 :
    lm216b_evBoxOk 2 ⟨130, 131, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_131 :
    lm216b_evBoxOk 2 ⟨131, 132, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_132 :
    lm216b_evBoxOk 2 ⟨132, 133, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_133 :
    lm216b_evBoxOk 2 ⟨133, 134, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_134 :
    lm216b_evBoxOk 2 ⟨134, 135, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_135 :
    lm216b_evBoxOk 2 ⟨135, 136, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_136 :
    lm216b_evBoxOk 2 ⟨136, 137, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_137 :
    lm216b_evBoxOk 2 ⟨137, 138, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_138 :
    lm216b_evBoxOk 2 ⟨138, 139, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_139 :
    lm216b_evBoxOk 2 ⟨139, 141, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_140 :
    lm216b_evBoxOk 2 ⟨141, 143, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_141 :
    lm216b_evBoxOk 2 ⟨143, 145, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_142 :
    lm216b_evBoxOk 2 ⟨145, 147, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_143 :
    lm216b_evBoxOk 2 ⟨147, 149, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_144 :
    lm216b_evBoxOk 2 ⟨149, 151, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_145 :
    lm216b_evBoxOk 2 ⟨151, 153, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_146 :
    lm216b_evBoxOk 2 ⟨153, 155, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_147 :
    lm216b_evBoxOk 2 ⟨155, 157, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_148 :
    lm216b_evBoxOk 2 ⟨157, 159, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_149 :
    lm216b_evBoxOk 2 ⟨159, 161, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_150 :
    lm216b_evBoxOk 2 ⟨161, 163, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_151 :
    lm216b_evBoxOk 2 ⟨163, 165, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_152 :
    lm216b_evBoxOk 2 ⟨165, 167, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_153 :
    lm216b_evBoxOk 2 ⟨167, 169, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_154 :
    lm216b_evBoxOk 2 ⟨169, 171, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_155 :
    lm216b_evBoxOk 2 ⟨171, 175, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_156 :
    lm216b_evBoxOk 2 ⟨175, 179, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_157 :
    lm216b_evBoxOk 2 ⟨179, 183, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_158 :
    lm216b_evBoxOk 2 ⟨183, 187, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_159 :
    lm216b_evBoxOk 2 ⟨187, 191, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_160 :
    lm216b_evBoxOk 2 ⟨191, 195, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_161 :
    lm216b_evBoxOk 2 ⟨195, 199, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_162 :
    lm216b_evBoxOk 2 ⟨199, 203, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_163 :
    lm216b_evBoxOk 2 ⟨203, 207, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_164 :
    lm216b_evBoxOk 2 ⟨207, 211, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_165 :
    lm216b_evBoxOk 2 ⟨211, 215, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_166 :
    lm216b_evBoxOk 2 ⟨215, 219, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_167 :
    lm216b_evBoxOk 2 ⟨219, 223, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_168 :
    lm216b_evBoxOk 2 ⟨223, 227, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_169 :
    lm216b_evBoxOk 2 ⟨227, 231, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_170 :
    lm216b_evBoxOk 2 ⟨231, 235, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_171 :
    lm216b_evBoxOk 2 ⟨235, 243, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_172 :
    lm216b_evBoxOk 2 ⟨243, 251, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_173 :
    lm216b_evBoxOk 2 ⟨251, 259, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_174 :
    lm216b_evBoxOk 2 ⟨259, 267, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_175 :
    lm216b_evBoxOk 2 ⟨267, 275, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_176 :
    lm216b_evBoxOk 2 ⟨275, 283, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_177 :
    lm216b_evBoxOk 2 ⟨283, 291, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_178 :
    lm216b_evBoxOk 2 ⟨291, 299, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_179 :
    lm216b_evBoxOk 2 ⟨299, 307, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_180 :
    lm216b_evBoxOk 2 ⟨307, 315, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_181 :
    lm216b_evBoxOk 2 ⟨315, 323, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_182 :
    lm216b_evBoxOk 2 ⟨323, 331, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_183 :
    lm216b_evBoxOk 2 ⟨331, 339, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_184 :
    lm216b_evBoxOk 2 ⟨339, 347, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_185 :
    lm216b_evBoxOk 2 ⟨347, 355, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_186 :
    lm216b_evBoxOk 2 ⟨355, 363, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_187 :
    lm216b_evBoxOk 2 ⟨363, 371, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_188 :
    lm216b_evBoxOk 2 ⟨371, 387, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_189 :
    lm216b_evBoxOk 2 ⟨387, 403, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_190 :
    lm216b_evBoxOk 2 ⟨403, 419, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_191 :
    lm216b_evBoxOk 2 ⟨419, 435, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_192 :
    lm216b_evBoxOk 2 ⟨435, 451, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_193 :
    lm216b_evBoxOk 2 ⟨451, 467, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_194 :
    lm216b_evBoxOk 2 ⟨467, 483, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_195 :
    lm216b_evBoxOk 2 ⟨483, 499, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_196 :
    lm216b_evBoxOk 2 ⟨499, 515, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_197 :
    lm216b_evBoxOk 2 ⟨515, 531, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_198 :
    lm216b_evBoxOk 2 ⟨531, 547, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_199 :
    lm216b_evBoxOk 2 ⟨547, 563, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_200 :
    lm216b_evBoxOk 2 ⟨563, 579, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_201 :
    lm216b_evBoxOk 2 ⟨579, 595, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_202 :
    lm216b_evBoxOk 2 ⟨595, 611, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_203 :
    lm216b_evBoxOk 2 ⟨611, 640, 16, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem lm216b_ev2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216b_m11 lm216b_m12 lm216b_m22
      lm216b_m11Col lm216b_m12Col lm216b_m22Col
      lm216b_hsI lm216b_hσI lm216b_heI
      2 40 1
      180 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216b_m11 lm216b_m12 lm216b_m22
      lm216b_m11Col lm216b_m12Col lm216b_m22Col
      lm216b_hsI lm216b_hσI lm216b_heI
      2 40 1
      3 1 (lm216b_ev2_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_59 <|
  hr
private theorem lm216b_ev2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216b_m11 lm216b_m12 lm216b_m22
      lm216b_m11Col lm216b_m12Col lm216b_m22Col
      lm216b_hsI lm216b_hσI lm216b_heI
      2 40 1
      240 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216b_m11 lm216b_m12 lm216b_m22
      lm216b_m11Col lm216b_m12Col lm216b_m22Col
      lm216b_hsI lm216b_hσI lm216b_heI
      2 40 1
      180 32 (lm216b_ev2_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_119 <|
  hr
private theorem lm216b_ev2_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216b_m11 lm216b_m12 lm216b_m22
      lm216b_m11Col lm216b_m12Col lm216b_m22Col
      lm216b_hsI lm216b_hσI lm216b_heI
      2 40 1
      307 16 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216b_m11 lm216b_m12 lm216b_m22
      lm216b_m11Col lm216b_m12Col lm216b_m22Col
      lm216b_hsI lm216b_hσI lm216b_heI
      2 40 1
      240 32 (lm216b_ev2_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_179 <|
  hr
private theorem lm216b_ev2_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216b_m11 lm216b_m12 lm216b_m22
      lm216b_m11Col lm216b_m12Col lm216b_m22Col
      lm216b_hsI lm216b_hσI lm216b_heI
      2 40 1
      307 16 lm216b_ev2_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) lm216b_ev2_203 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem lm216b_ev2_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216b_m11 lm216b_m12 lm216b_m22
      lm216b_m11Col lm216b_m12Col lm216b_m22Col
      lm216b_hsI lm216b_hσI lm216b_heI
      2 40 1
      3 1 lm216b_ev2_boxes = true :=
  lm216b_ev2_ok_s0 <|
  lm216b_ev2_ok_s1 <|
  lm216b_ev2_ok_s2 <|
  lm216b_ev2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
