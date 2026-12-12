/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A11bCore

/-!
# Mixed Even Chunk 2 for `[0.5105,0.512]x[1.175,1.18]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m5a_11b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_11b_ev4_0 :
    m5a_11b_evBoxOk 4 ⟨160, 161, 32, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_1 :
    m5a_11b_evBoxOk 4 ⟨161, 162, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_2 :
    m5a_11b_evBoxOk 4 ⟨162, 163, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_3 :
    m5a_11b_evBoxOk 4 ⟨163, 164, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_4 :
    m5a_11b_evBoxOk 4 ⟨164, 165, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_5 :
    m5a_11b_evBoxOk 4 ⟨165, 166, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_6 :
    m5a_11b_evBoxOk 4 ⟨166, 167, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_7 :
    m5a_11b_evBoxOk 4 ⟨167, 168, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_8 :
    m5a_11b_evBoxOk 4 ⟨168, 169, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_9 :
    m5a_11b_evBoxOk 4 ⟨169, 170, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_10 :
    m5a_11b_evBoxOk 4 ⟨170, 171, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_11 :
    m5a_11b_evBoxOk 4 ⟨171, 172, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_12 :
    m5a_11b_evBoxOk 4 ⟨172, 173, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_13 :
    m5a_11b_evBoxOk 4 ⟨173, 174, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_14 :
    m5a_11b_evBoxOk 4 ⟨174, 175, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_15 :
    m5a_11b_evBoxOk 4 ⟨175, 176, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_16 :
    m5a_11b_evBoxOk 4 ⟨176, 177, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_17 :
    m5a_11b_evBoxOk 4 ⟨177, 178, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_18 :
    m5a_11b_evBoxOk 4 ⟨178, 179, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_19 :
    m5a_11b_evBoxOk 4 ⟨179, 180, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_20 :
    m5a_11b_evBoxOk 4 ⟨180, 181, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_21 :
    m5a_11b_evBoxOk 4 ⟨181, 182, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_22 :
    m5a_11b_evBoxOk 4 ⟨182, 183, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_23 :
    m5a_11b_evBoxOk 4 ⟨183, 184, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_24 :
    m5a_11b_evBoxOk 4 ⟨184, 185, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_25 :
    m5a_11b_evBoxOk 4 ⟨185, 186, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_26 :
    m5a_11b_evBoxOk 4 ⟨186, 187, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_27 :
    m5a_11b_evBoxOk 4 ⟨187, 188, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_28 :
    m5a_11b_evBoxOk 4 ⟨188, 189, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_29 :
    m5a_11b_evBoxOk 4 ⟨189, 190, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_30 :
    m5a_11b_evBoxOk 4 ⟨190, 191, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_31 :
    m5a_11b_evBoxOk 4 ⟨191, 192, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_32 :
    m5a_11b_evBoxOk 4 ⟨192, 193, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_33 :
    m5a_11b_evBoxOk 4 ⟨193, 194, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_34 :
    m5a_11b_evBoxOk 4 ⟨194, 195, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_35 :
    m5a_11b_evBoxOk 4 ⟨195, 196, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_36 :
    m5a_11b_evBoxOk 4 ⟨196, 197, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_37 :
    m5a_11b_evBoxOk 4 ⟨197, 198, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_38 :
    m5a_11b_evBoxOk 4 ⟨198, 199, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_39 :
    m5a_11b_evBoxOk 4 ⟨199, 200, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_40 :
    m5a_11b_evBoxOk 4 ⟨100, 101, 16, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_41 :
    m5a_11b_evBoxOk 4 ⟨101, 102, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_42 :
    m5a_11b_evBoxOk 4 ⟨102, 103, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_43 :
    m5a_11b_evBoxOk 4 ⟨103, 104, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_44 :
    m5a_11b_evBoxOk 4 ⟨104, 105, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_45 :
    m5a_11b_evBoxOk 4 ⟨105, 106, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_46 :
    m5a_11b_evBoxOk 4 ⟨106, 107, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_47 :
    m5a_11b_evBoxOk 4 ⟨107, 108, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_48 :
    m5a_11b_evBoxOk 4 ⟨108, 109, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_49 :
    m5a_11b_evBoxOk 4 ⟨109, 110, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_50 :
    m5a_11b_evBoxOk 4 ⟨110, 111, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_51 :
    m5a_11b_evBoxOk 4 ⟨111, 112, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_52 :
    m5a_11b_evBoxOk 4 ⟨112, 113, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_53 :
    m5a_11b_evBoxOk 4 ⟨113, 114, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_54 :
    m5a_11b_evBoxOk 4 ⟨114, 115, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_55 :
    m5a_11b_evBoxOk 4 ⟨115, 116, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_56 :
    m5a_11b_evBoxOk 4 ⟨116, 117, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_57 :
    m5a_11b_evBoxOk 4 ⟨117, 118, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_58 :
    m5a_11b_evBoxOk 4 ⟨118, 119, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_59 :
    m5a_11b_evBoxOk 4 ⟨119, 120, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_60 :
    m5a_11b_evBoxOk 4 ⟨120, 121, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_61 :
    m5a_11b_evBoxOk 4 ⟨121, 122, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_62 :
    m5a_11b_evBoxOk 4 ⟨122, 123, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_63 :
    m5a_11b_evBoxOk 4 ⟨123, 124, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_64 :
    m5a_11b_evBoxOk 4 ⟨124, 125, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_65 :
    m5a_11b_evBoxOk 4 ⟨125, 126, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_66 :
    m5a_11b_evBoxOk 4 ⟨126, 127, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_67 :
    m5a_11b_evBoxOk 4 ⟨127, 128, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_68 :
    m5a_11b_evBoxOk 4 ⟨128, 129, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_69 :
    m5a_11b_evBoxOk 4 ⟨129, 130, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_70 :
    m5a_11b_evBoxOk 4 ⟨130, 131, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_71 :
    m5a_11b_evBoxOk 4 ⟨131, 132, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_72 :
    m5a_11b_evBoxOk 4 ⟨132, 133, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_73 :
    m5a_11b_evBoxOk 4 ⟨133, 135, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_74 :
    m5a_11b_evBoxOk 4 ⟨135, 137, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_75 :
    m5a_11b_evBoxOk 4 ⟨137, 139, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_76 :
    m5a_11b_evBoxOk 4 ⟨139, 141, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_77 :
    m5a_11b_evBoxOk 4 ⟨141, 143, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_78 :
    m5a_11b_evBoxOk 4 ⟨143, 145, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_79 :
    m5a_11b_evBoxOk 4 ⟨145, 147, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_80 :
    m5a_11b_evBoxOk 4 ⟨147, 149, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_81 :
    m5a_11b_evBoxOk 4 ⟨149, 151, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_82 :
    m5a_11b_evBoxOk 4 ⟨151, 153, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_83 :
    m5a_11b_evBoxOk 4 ⟨153, 155, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_84 :
    m5a_11b_evBoxOk 4 ⟨155, 157, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_85 :
    m5a_11b_evBoxOk 4 ⟨157, 159, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_86 :
    m5a_11b_evBoxOk 4 ⟨159, 161, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_87 :
    m5a_11b_evBoxOk 4 ⟨161, 165, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_88 :
    m5a_11b_evBoxOk 4 ⟨165, 169, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_89 :
    m5a_11b_evBoxOk 4 ⟨169, 173, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_90 :
    m5a_11b_evBoxOk 4 ⟨173, 177, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_91 :
    m5a_11b_evBoxOk 4 ⟨177, 181, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_92 :
    m5a_11b_evBoxOk 4 ⟨181, 185, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_93 :
    m5a_11b_evBoxOk 4 ⟨185, 189, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_94 :
    m5a_11b_evBoxOk 4 ⟨189, 193, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_95 :
    m5a_11b_evBoxOk 4 ⟨193, 197, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_96 :
    m5a_11b_evBoxOk 4 ⟨197, 201, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_97 :
    m5a_11b_evBoxOk 4 ⟨201, 205, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_98 :
    m5a_11b_evBoxOk 4 ⟨205, 209, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_99 :
    m5a_11b_evBoxOk 4 ⟨209, 213, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_100 :
    m5a_11b_evBoxOk 4 ⟨213, 217, 16, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_101 :
    m5a_11b_evBoxOk 4 ⟨217, 225, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_102 :
    m5a_11b_evBoxOk 4 ⟨225, 233, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_103 :
    m5a_11b_evBoxOk 4 ⟨233, 241, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_104 :
    m5a_11b_evBoxOk 4 ⟨241, 249, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_105 :
    m5a_11b_evBoxOk 4 ⟨249, 257, 16, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_106 :
    m5a_11b_evBoxOk 4 ⟨257, 265, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_107 :
    m5a_11b_evBoxOk 4 ⟨265, 273, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_108 :
    m5a_11b_evBoxOk 4 ⟨273, 281, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_109 :
    m5a_11b_evBoxOk 4 ⟨281, 289, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_110 :
    m5a_11b_evBoxOk 4 ⟨289, 297, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_111 :
    m5a_11b_evBoxOk 4 ⟨297, 305, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_112 :
    m5a_11b_evBoxOk 4 ⟨305, 313, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_113 :
    m5a_11b_evBoxOk 4 ⟨313, 321, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_114 :
    m5a_11b_evBoxOk 4 ⟨321, 329, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_115 :
    m5a_11b_evBoxOk 4 ⟨329, 337, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_116 :
    m5a_11b_evBoxOk 4 ⟨337, 353, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_117 :
    m5a_11b_evBoxOk 4 ⟨353, 369, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_118 :
    m5a_11b_evBoxOk 4 ⟨369, 385, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_119 :
    m5a_11b_evBoxOk 4 ⟨385, 401, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_120 :
    m5a_11b_evBoxOk 4 ⟨401, 417, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_121 :
    m5a_11b_evBoxOk 4 ⟨417, 433, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_122 :
    m5a_11b_evBoxOk 4 ⟨433, 449, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_123 :
    m5a_11b_evBoxOk 4 ⟨449, 465, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_124 :
    m5a_11b_evBoxOk 4 ⟨465, 481, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_125 :
    m5a_11b_evBoxOk 4 ⟨481, 497, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_126 :
    m5a_11b_evBoxOk 4 ⟨497, 513, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_127 :
    m5a_11b_evBoxOk 4 ⟨513, 529, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_128 :
    m5a_11b_evBoxOk 4 ⟨529, 545, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_129 :
    m5a_11b_evBoxOk 4 ⟨545, 561, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_130 :
    m5a_11b_evBoxOk 4 ⟨561, 577, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_131 :
    m5a_11b_evBoxOk 4 ⟨577, 593, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_132 :
    m5a_11b_evBoxOk 4 ⟨593, 625, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_133 :
    m5a_11b_evBoxOk 4 ⟨625, 640, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_11b_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_11b_m11 m5a_11b_m12 m5a_11b_m22
      m5a_11b_m11Col m5a_11b_m12Col m5a_11b_m22Col
      m5a_11b_hsI m5a_11b_hσI m5a_11b_heI
      4 40 1
      120 16 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_11b_m11 m5a_11b_m12 m5a_11b_m22
      m5a_11b_m11Col m5a_11b_m12Col m5a_11b_m22Col
      m5a_11b_hsI m5a_11b_hσI m5a_11b_heI
      4 40 1
      5 1 (m5a_11b_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_59 <|
  hr
private theorem m5a_11b_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_11b_m11 m5a_11b_m12 m5a_11b_m22
      m5a_11b_m11Col m5a_11b_m12Col m5a_11b_m22Col
      m5a_11b_hsI m5a_11b_hσI m5a_11b_heI
      4 40 1
      401 16 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_11b_m11 m5a_11b_m12 m5a_11b_m22
      m5a_11b_m11Col m5a_11b_m12Col m5a_11b_m22Col
      m5a_11b_hsI m5a_11b_hσI m5a_11b_heI
      4 40 1
      120 16 (m5a_11b_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_119 <|
  hr
private theorem m5a_11b_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_11b_m11 m5a_11b_m12 m5a_11b_m22
      m5a_11b_m11Col m5a_11b_m12Col m5a_11b_m22Col
      m5a_11b_hsI m5a_11b_hσI m5a_11b_heI
      4 40 1
      401 16 m5a_11b_ev4_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_11b_ev4_133 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m5a_11b_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_11b_m11 m5a_11b_m12 m5a_11b_m22
      m5a_11b_m11Col m5a_11b_m12Col m5a_11b_m22Col
      m5a_11b_hsI m5a_11b_hσI m5a_11b_heI
      4 40 1
      5 1 m5a_11b_ev4_boxes = true :=
  m5a_11b_ev4_ok_s0 <|
  m5a_11b_ev4_ok_s1 <|
  m5a_11b_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
