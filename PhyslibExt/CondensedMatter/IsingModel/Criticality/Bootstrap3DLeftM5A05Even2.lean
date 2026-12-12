/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A05Core

/-!
# Mixed Even Chunk 2 for `[0.509,0.5105]x[1.2,1.21]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m5a_05` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_05_ev4_0 :
    m5a_05_evBoxOk 4 ⟨160, 161, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_1 :
    m5a_05_evBoxOk 4 ⟨161, 162, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_2 :
    m5a_05_evBoxOk 4 ⟨162, 163, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_3 :
    m5a_05_evBoxOk 4 ⟨163, 164, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_4 :
    m5a_05_evBoxOk 4 ⟨164, 165, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_5 :
    m5a_05_evBoxOk 4 ⟨165, 166, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_6 :
    m5a_05_evBoxOk 4 ⟨83, 84, 16, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_7 :
    m5a_05_evBoxOk 4 ⟨84, 85, 16, 18, 7, 2⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_8 :
    m5a_05_evBoxOk 4 ⟨170, 171, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_9 :
    m5a_05_evBoxOk 4 ⟨171, 172, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_10 :
    m5a_05_evBoxOk 4 ⟨172, 173, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_11 :
    m5a_05_evBoxOk 4 ⟨173, 174, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_12 :
    m5a_05_evBoxOk 4 ⟨174, 175, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_13 :
    m5a_05_evBoxOk 4 ⟨175, 176, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_14 :
    m5a_05_evBoxOk 4 ⟨176, 177, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_15 :
    m5a_05_evBoxOk 4 ⟨177, 178, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_16 :
    m5a_05_evBoxOk 4 ⟨178, 179, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_17 :
    m5a_05_evBoxOk 4 ⟨179, 180, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_18 :
    m5a_05_evBoxOk 4 ⟨180, 181, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_19 :
    m5a_05_evBoxOk 4 ⟨181, 182, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_20 :
    m5a_05_evBoxOk 4 ⟨182, 183, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_21 :
    m5a_05_evBoxOk 4 ⟨183, 184, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_22 :
    m5a_05_evBoxOk 4 ⟨184, 185, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_23 :
    m5a_05_evBoxOk 4 ⟨185, 186, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_24 :
    m5a_05_evBoxOk 4 ⟨186, 187, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_25 :
    m5a_05_evBoxOk 4 ⟨187, 188, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_26 :
    m5a_05_evBoxOk 4 ⟨188, 189, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_27 :
    m5a_05_evBoxOk 4 ⟨189, 190, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_28 :
    m5a_05_evBoxOk 4 ⟨190, 191, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_29 :
    m5a_05_evBoxOk 4 ⟨191, 192, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_30 :
    m5a_05_evBoxOk 4 ⟨192, 193, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_31 :
    m5a_05_evBoxOk 4 ⟨193, 194, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_32 :
    m5a_05_evBoxOk 4 ⟨97, 98, 16, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_33 :
    m5a_05_evBoxOk 4 ⟨98, 99, 16, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_34 :
    m5a_05_evBoxOk 4 ⟨99, 100, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_35 :
    m5a_05_evBoxOk 4 ⟨100, 101, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_36 :
    m5a_05_evBoxOk 4 ⟨101, 102, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_37 :
    m5a_05_evBoxOk 4 ⟨102, 103, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_38 :
    m5a_05_evBoxOk 4 ⟨103, 104, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_39 :
    m5a_05_evBoxOk 4 ⟨104, 105, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_40 :
    m5a_05_evBoxOk 4 ⟨105, 106, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_41 :
    m5a_05_evBoxOk 4 ⟨106, 107, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_42 :
    m5a_05_evBoxOk 4 ⟨107, 108, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_43 :
    m5a_05_evBoxOk 4 ⟨108, 109, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_44 :
    m5a_05_evBoxOk 4 ⟨109, 110, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_45 :
    m5a_05_evBoxOk 4 ⟨110, 111, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_46 :
    m5a_05_evBoxOk 4 ⟨111, 112, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_47 :
    m5a_05_evBoxOk 4 ⟨112, 113, 16, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_48 :
    m5a_05_evBoxOk 4 ⟨226, 227, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_49 :
    m5a_05_evBoxOk 4 ⟨227, 228, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_50 :
    m5a_05_evBoxOk 4 ⟨228, 229, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_51 :
    m5a_05_evBoxOk 4 ⟨229, 230, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_52 :
    m5a_05_evBoxOk 4 ⟨230, 231, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_53 :
    m5a_05_evBoxOk 4 ⟨231, 232, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_54 :
    m5a_05_evBoxOk 4 ⟨232, 233, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_55 :
    m5a_05_evBoxOk 4 ⟨233, 234, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_56 :
    m5a_05_evBoxOk 4 ⟨234, 235, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_57 :
    m5a_05_evBoxOk 4 ⟨235, 236, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_58 :
    m5a_05_evBoxOk 4 ⟨236, 237, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_59 :
    m5a_05_evBoxOk 4 ⟨237, 238, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_60 :
    m5a_05_evBoxOk 4 ⟨119, 120, 16, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_61 :
    m5a_05_evBoxOk 4 ⟨120, 121, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_62 :
    m5a_05_evBoxOk 4 ⟨121, 122, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_63 :
    m5a_05_evBoxOk 4 ⟨122, 123, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_64 :
    m5a_05_evBoxOk 4 ⟨123, 124, 16, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_65 :
    m5a_05_evBoxOk 4 ⟨124, 125, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_66 :
    m5a_05_evBoxOk 4 ⟨125, 126, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_67 :
    m5a_05_evBoxOk 4 ⟨126, 127, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_68 :
    m5a_05_evBoxOk 4 ⟨127, 128, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_69 :
    m5a_05_evBoxOk 4 ⟨128, 129, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_70 :
    m5a_05_evBoxOk 4 ⟨129, 130, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_71 :
    m5a_05_evBoxOk 4 ⟨130, 131, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_72 :
    m5a_05_evBoxOk 4 ⟨131, 132, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_73 :
    m5a_05_evBoxOk 4 ⟨132, 133, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_74 :
    m5a_05_evBoxOk 4 ⟨133, 134, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_75 :
    m5a_05_evBoxOk 4 ⟨134, 135, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_76 :
    m5a_05_evBoxOk 4 ⟨135, 136, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_77 :
    m5a_05_evBoxOk 4 ⟨136, 137, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_78 :
    m5a_05_evBoxOk 4 ⟨137, 139, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_79 :
    m5a_05_evBoxOk 4 ⟨139, 141, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_80 :
    m5a_05_evBoxOk 4 ⟨141, 143, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_81 :
    m5a_05_evBoxOk 4 ⟨143, 145, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_82 :
    m5a_05_evBoxOk 4 ⟨145, 147, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_83 :
    m5a_05_evBoxOk 4 ⟨147, 149, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_84 :
    m5a_05_evBoxOk 4 ⟨149, 151, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_85 :
    m5a_05_evBoxOk 4 ⟨151, 153, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_86 :
    m5a_05_evBoxOk 4 ⟨153, 155, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_87 :
    m5a_05_evBoxOk 4 ⟨155, 157, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_88 :
    m5a_05_evBoxOk 4 ⟨157, 159, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_89 :
    m5a_05_evBoxOk 4 ⟨159, 161, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_90 :
    m5a_05_evBoxOk 4 ⟨161, 163, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_91 :
    m5a_05_evBoxOk 4 ⟨163, 167, 16, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_92 :
    m5a_05_evBoxOk 4 ⟨167, 171, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_93 :
    m5a_05_evBoxOk 4 ⟨171, 175, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_94 :
    m5a_05_evBoxOk 4 ⟨175, 179, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_95 :
    m5a_05_evBoxOk 4 ⟨179, 183, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_96 :
    m5a_05_evBoxOk 4 ⟨183, 187, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_97 :
    m5a_05_evBoxOk 4 ⟨187, 191, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_98 :
    m5a_05_evBoxOk 4 ⟨191, 195, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_99 :
    m5a_05_evBoxOk 4 ⟨195, 199, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_100 :
    m5a_05_evBoxOk 4 ⟨199, 203, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_101 :
    m5a_05_evBoxOk 4 ⟨203, 207, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_102 :
    m5a_05_evBoxOk 4 ⟨207, 211, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_103 :
    m5a_05_evBoxOk 4 ⟨211, 215, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_104 :
    m5a_05_evBoxOk 4 ⟨215, 219, 16, 14, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_105 :
    m5a_05_evBoxOk 4 ⟨219, 227, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_106 :
    m5a_05_evBoxOk 4 ⟨227, 235, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_107 :
    m5a_05_evBoxOk 4 ⟨235, 243, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_108 :
    m5a_05_evBoxOk 4 ⟨243, 251, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_109 :
    m5a_05_evBoxOk 4 ⟨251, 259, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_110 :
    m5a_05_evBoxOk 4 ⟨259, 267, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_111 :
    m5a_05_evBoxOk 4 ⟨267, 275, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_112 :
    m5a_05_evBoxOk 4 ⟨275, 283, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_113 :
    m5a_05_evBoxOk 4 ⟨283, 291, 16, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_114 :
    m5a_05_evBoxOk 4 ⟨291, 299, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_115 :
    m5a_05_evBoxOk 4 ⟨299, 307, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_116 :
    m5a_05_evBoxOk 4 ⟨307, 315, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_117 :
    m5a_05_evBoxOk 4 ⟨315, 323, 16, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_118 :
    m5a_05_evBoxOk 4 ⟨323, 331, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_119 :
    m5a_05_evBoxOk 4 ⟨331, 339, 16, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_120 :
    m5a_05_evBoxOk 4 ⟨339, 355, 16, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_121 :
    m5a_05_evBoxOk 4 ⟨355, 371, 16, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_122 :
    m5a_05_evBoxOk 4 ⟨371, 387, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_123 :
    m5a_05_evBoxOk 4 ⟨387, 403, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_124 :
    m5a_05_evBoxOk 4 ⟨403, 419, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_125 :
    m5a_05_evBoxOk 4 ⟨419, 435, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_126 :
    m5a_05_evBoxOk 4 ⟨435, 451, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_127 :
    m5a_05_evBoxOk 4 ⟨451, 467, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_128 :
    m5a_05_evBoxOk 4 ⟨467, 483, 16, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_129 :
    m5a_05_evBoxOk 4 ⟨483, 499, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_130 :
    m5a_05_evBoxOk 4 ⟨499, 515, 16, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_131 :
    m5a_05_evBoxOk 4 ⟨515, 531, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_132 :
    m5a_05_evBoxOk 4 ⟨531, 547, 16, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_133 :
    m5a_05_evBoxOk 4 ⟨547, 563, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_134 :
    m5a_05_evBoxOk 4 ⟨563, 579, 16, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_135 :
    m5a_05_evBoxOk 4 ⟨579, 595, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_136 :
    m5a_05_evBoxOk 4 ⟨595, 627, 16, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_137 :
    m5a_05_evBoxOk 4 ⟨627, 640, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m5a_05_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_05_m11 m5a_05_m12 m5a_05_m22
      m5a_05_m11Col m5a_05_m12Col m5a_05_m22Col
      m5a_05_hsI m5a_05_hσI m5a_05_heI
      4 40 1
      238 32 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_05_m11 m5a_05_m12 m5a_05_m22
      m5a_05_m11Col m5a_05_m12Col m5a_05_m22Col
      m5a_05_hsI m5a_05_hσI m5a_05_heI
      4 40 1
      5 1 (m5a_05_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_59 <|
  hr
private theorem m5a_05_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_05_m11 m5a_05_m12 m5a_05_m22
      m5a_05_m11Col m5a_05_m12Col m5a_05_m22Col
      m5a_05_hsI m5a_05_hσI m5a_05_heI
      4 40 1
      339 16 rest = true) :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_05_m11 m5a_05_m12 m5a_05_m22
      m5a_05_m11Col m5a_05_m12Col m5a_05_m22Col
      m5a_05_hsI m5a_05_hσI m5a_05_heI
      4 40 1
      238 32 (m5a_05_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_119 <|
  hr
private theorem m5a_05_ev4_ok_last :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_05_m11 m5a_05_m12 m5a_05_m22
      m5a_05_m11Col m5a_05_m12Col m5a_05_m22Col
      m5a_05_hsI m5a_05_hσI m5a_05_heI
      4 40 1
      339 16 m5a_05_ev4_boxes_c2 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m5a_05_ev4_137 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m5a_05_ev4_ok :
    checkEvenSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_05_m11 m5a_05_m12 m5a_05_m22
      m5a_05_m11Col m5a_05_m12Col m5a_05_m22Col
      m5a_05_hsI m5a_05_hσI m5a_05_heI
      4 40 1
      5 1 m5a_05_ev4_boxes = true :=
  m5a_05_ev4_ok_s0 <|
  m5a_05_ev4_ok_s1 <|
  m5a_05_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
