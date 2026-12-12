/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B23aCore

/-!
# Mixed Odd Chunk 2 for `[0.5105,0.512]x[1.265,1.2675]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m5b_23a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_23a_od2_0 :
    m5b_23a_odBoxOk 2
      ⟨24, 25, 8, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_1 :
    m5b_23a_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_2 :
    m5b_23a_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_3 :
    m5b_23a_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_4 :
    m5b_23a_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_5 :
    m5b_23a_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_6 :
    m5b_23a_odBoxOk 2
      ⟨55, 56, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_7 :
    m5b_23a_odBoxOk 2
      ⟨112, 113, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_8 :
    m5b_23a_odBoxOk 2
      ⟨113, 114, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_9 :
    m5b_23a_odBoxOk 2
      ⟨114, 115, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_10 :
    m5b_23a_odBoxOk 2
      ⟨115, 116, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_11 :
    m5b_23a_odBoxOk 2
      ⟨116, 117, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_12 :
    m5b_23a_odBoxOk 2
      ⟨117, 118, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_13 :
    m5b_23a_odBoxOk 2
      ⟨118, 119, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_14 :
    m5b_23a_odBoxOk 2
      ⟨119, 120, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_15 :
    m5b_23a_odBoxOk 2
      ⟨120, 121, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_16 :
    m5b_23a_odBoxOk 2
      ⟨121, 122, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_17 :
    m5b_23a_odBoxOk 2
      ⟨122, 123, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_18 :
    m5b_23a_odBoxOk 2
      ⟨123, 124, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_19 :
    m5b_23a_odBoxOk 2
      ⟨124, 125, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_20 :
    m5b_23a_odBoxOk 2
      ⟨125, 126, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_21 :
    m5b_23a_odBoxOk 2
      ⟨126, 127, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_22 :
    m5b_23a_odBoxOk 2
      ⟨127, 128, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_23 :
    m5b_23a_odBoxOk 2
      ⟨128, 129, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_24 :
    m5b_23a_odBoxOk 2
      ⟨129, 130, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_25 :
    m5b_23a_odBoxOk 2
      ⟨130, 131, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_26 :
    m5b_23a_odBoxOk 2
      ⟨131, 132, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_27 :
    m5b_23a_odBoxOk 2
      ⟨132, 133, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_28 :
    m5b_23a_odBoxOk 2
      ⟨133, 134, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_29 :
    m5b_23a_odBoxOk 2
      ⟨134, 135, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_30 :
    m5b_23a_odBoxOk 2
      ⟨135, 136, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_31 :
    m5b_23a_odBoxOk 2
      ⟨136, 137, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_32 :
    m5b_23a_odBoxOk 2
      ⟨137, 138, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_33 :
    m5b_23a_odBoxOk 2
      ⟨138, 139, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_34 :
    m5b_23a_odBoxOk 2
      ⟨139, 140, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_35 :
    m5b_23a_odBoxOk 2
      ⟨280, 281, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_36 :
    m5b_23a_odBoxOk 2
      ⟨281, 282, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_37 :
    m5b_23a_odBoxOk 2
      ⟨282, 283, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_38 :
    m5b_23a_odBoxOk 2
      ⟨283, 284, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_39 :
    m5b_23a_odBoxOk 2
      ⟨284, 285, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_40 :
    m5b_23a_odBoxOk 2
      ⟨285, 286, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_41 :
    m5b_23a_odBoxOk 2
      ⟨286, 287, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_42 :
    m5b_23a_odBoxOk 2
      ⟨287, 288, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_43 :
    m5b_23a_odBoxOk 2
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_44 :
    m5b_23a_odBoxOk 2
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_45 :
    m5b_23a_odBoxOk 2
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_46 :
    m5b_23a_odBoxOk 2
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_47 :
    m5b_23a_odBoxOk 2
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_48 :
    m5b_23a_odBoxOk 2
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_49 :
    m5b_23a_odBoxOk 2
      ⟨147, 148, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_50 :
    m5b_23a_odBoxOk 2
      ⟨148, 149, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_51 :
    m5b_23a_odBoxOk 2
      ⟨149, 150, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_52 :
    m5b_23a_odBoxOk 2
      ⟨150, 151, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_53 :
    m5b_23a_odBoxOk 2
      ⟨151, 152, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_54 :
    m5b_23a_odBoxOk 2
      ⟨152, 153, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_55 :
    m5b_23a_odBoxOk 2
      ⟨153, 154, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_56 :
    m5b_23a_odBoxOk 2
      ⟨154, 155, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_57 :
    m5b_23a_odBoxOk 2
      ⟨155, 157, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_58 :
    m5b_23a_odBoxOk 2
      ⟨157, 159, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_59 :
    m5b_23a_odBoxOk 2
      ⟨159, 161, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_60 :
    m5b_23a_odBoxOk 2
      ⟨161, 163, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_61 :
    m5b_23a_odBoxOk 2
      ⟨163, 165, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_62 :
    m5b_23a_odBoxOk 2
      ⟨165, 167, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_63 :
    m5b_23a_odBoxOk 2
      ⟨167, 169, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_64 :
    m5b_23a_odBoxOk 2
      ⟨169, 171, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_65 :
    m5b_23a_odBoxOk 2
      ⟨171, 173, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_66 :
    m5b_23a_odBoxOk 2
      ⟨173, 175, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_67 :
    m5b_23a_odBoxOk 2
      ⟨175, 177, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_68 :
    m5b_23a_odBoxOk 2
      ⟨177, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_69 :
    m5b_23a_odBoxOk 2
      ⟨181, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_70 :
    m5b_23a_odBoxOk 2
      ⟨185, 189, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_71 :
    m5b_23a_odBoxOk 2
      ⟨189, 193, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_72 :
    m5b_23a_odBoxOk 2
      ⟨193, 197, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_73 :
    m5b_23a_odBoxOk 2
      ⟨197, 201, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_74 :
    m5b_23a_odBoxOk 2
      ⟨201, 205, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_75 :
    m5b_23a_odBoxOk 2
      ⟨205, 209, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_76 :
    m5b_23a_odBoxOk 2
      ⟨209, 213, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_77 :
    m5b_23a_odBoxOk 2
      ⟨213, 217, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_78 :
    m5b_23a_odBoxOk 2
      ⟨217, 221, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_79 :
    m5b_23a_odBoxOk 2
      ⟨221, 225, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_80 :
    m5b_23a_odBoxOk 2
      ⟨225, 229, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_81 :
    m5b_23a_odBoxOk 2
      ⟨229, 233, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_82 :
    m5b_23a_odBoxOk 2
      ⟨233, 237, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_83 :
    m5b_23a_odBoxOk 2
      ⟨237, 241, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_84 :
    m5b_23a_odBoxOk 2
      ⟨241, 245, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_85 :
    m5b_23a_odBoxOk 2
      ⟨245, 249, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_86 :
    m5b_23a_odBoxOk 2
      ⟨249, 253, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_87 :
    m5b_23a_odBoxOk 2
      ⟨253, 257, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_88 :
    m5b_23a_odBoxOk 2
      ⟨257, 261, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_89 :
    m5b_23a_odBoxOk 2
      ⟨261, 265, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_90 :
    m5b_23a_odBoxOk 2
      ⟨265, 269, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_91 :
    m5b_23a_odBoxOk 2
      ⟨269, 273, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_92 :
    m5b_23a_odBoxOk 2
      ⟨273, 277, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_93 :
    m5b_23a_odBoxOk 2
      ⟨277, 281, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_94 :
    m5b_23a_odBoxOk 2
      ⟨281, 285, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_95 :
    m5b_23a_odBoxOk 2
      ⟨285, 293, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_96 :
    m5b_23a_odBoxOk 2
      ⟨293, 301, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_97 :
    m5b_23a_odBoxOk 2
      ⟨301, 309, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_98 :
    m5b_23a_odBoxOk 2
      ⟨309, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_99 :
    m5b_23a_odBoxOk 2
      ⟨317, 325, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_100 :
    m5b_23a_odBoxOk 2
      ⟨325, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_101 :
    m5b_23a_odBoxOk 2
      ⟨333, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_102 :
    m5b_23a_odBoxOk 2
      ⟨341, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_103 :
    m5b_23a_odBoxOk 2
      ⟨349, 357, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_104 :
    m5b_23a_odBoxOk 2
      ⟨357, 365, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_105 :
    m5b_23a_odBoxOk 2
      ⟨365, 373, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_106 :
    m5b_23a_odBoxOk 2
      ⟨373, 381, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_107 :
    m5b_23a_odBoxOk 2
      ⟨381, 389, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_108 :
    m5b_23a_odBoxOk 2
      ⟨389, 397, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_109 :
    m5b_23a_odBoxOk 2
      ⟨397, 405, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_110 :
    m5b_23a_odBoxOk 2
      ⟨405, 413, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_111 :
    m5b_23a_odBoxOk 2
      ⟨413, 429, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_112 :
    m5b_23a_odBoxOk 2
      ⟨429, 445, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_113 :
    m5b_23a_odBoxOk 2
      ⟨445, 461, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_114 :
    m5b_23a_odBoxOk 2
      ⟨461, 477, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_115 :
    m5b_23a_odBoxOk 2
      ⟨477, 493, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_116 :
    m5b_23a_odBoxOk 2
      ⟨493, 509, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_117 :
    m5b_23a_odBoxOk 2
      ⟨509, 525, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_118 :
    m5b_23a_odBoxOk 2
      ⟨525, 541, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_119 :
    m5b_23a_odBoxOk 2
      ⟨541, 557, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_120 :
    m5b_23a_odBoxOk 2
      ⟨557, 573, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_121 :
    m5b_23a_odBoxOk 2
      ⟨573, 605, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_122 :
    m5b_23a_odBoxOk 2
      ⟨605, 637, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_123 :
    m5b_23a_odBoxOk 2
      ⟨637, 669, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_124 :
    m5b_23a_odBoxOk 2
      ⟨669, 701, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_125 :
    m5b_23a_odBoxOk 2
      ⟨701, 733, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_126 :
    m5b_23a_odBoxOk 2
      ⟨733, 765, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_127 :
    m5b_23a_odBoxOk 2
      ⟨765, 797, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_128 :
    m5b_23a_odBoxOk 2
      ⟨797, 829, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_129 :
    m5b_23a_odBoxOk 2
      ⟨829, 861, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_130 :
    m5b_23a_odBoxOk 2
      ⟨861, 925, 32, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_131 :
    m5b_23a_odBoxOk 2
      ⟨925, 989, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_132 :
    m5b_23a_odBoxOk 2
      ⟨989, 1053, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_133 :
    m5b_23a_odBoxOk 2
      ⟨1053, 1117, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_134 :
    m5b_23a_odBoxOk 2
      ⟨1117, 1181, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_135 :
    m5b_23a_odBoxOk 2
      ⟨1181, 1245, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_136 :
    m5b_23a_odBoxOk 2
      ⟨1245, 1309, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_137 :
    m5b_23a_odBoxOk 2
      ⟨1309, 1373, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_138 :
    m5b_23a_odBoxOk 2
      ⟨1373, 1437, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_139 :
    m5b_23a_odBoxOk 2
      ⟨1437, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_23a_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_23a_pPos m5b_23a_pNeg m5b_23a_pPosCol m5b_23a_pNegCol
      1021 1024 2530 2535 2000 2
      48 1
      161 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_23a_pPos m5b_23a_pNeg m5b_23a_pPosCol m5b_23a_pNegCol
      1021 1024 2530 2535 2000 2
      48 1
      3 1 (m5b_23a_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_59 <|
  hr
private theorem m5b_23a_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_23a_pPos m5b_23a_pNeg m5b_23a_pPosCol m5b_23a_pNegCol
      1021 1024 2530 2535 2000 2
      48 1
      557 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_23a_pPos m5b_23a_pNeg m5b_23a_pPosCol m5b_23a_pNegCol
      1021 1024 2530 2535 2000 2
      48 1
      161 32 (m5b_23a_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_119 <|
  hr
private theorem m5b_23a_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_23a_pPos m5b_23a_pNeg m5b_23a_pPosCol m5b_23a_pNegCol
      1021 1024 2530 2535 2000 2
      48 1
      557 32 m5b_23a_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_23a_od2_139 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_23a_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_23a_pPos m5b_23a_pNeg m5b_23a_pPosCol m5b_23a_pNegCol
      1021 1024 2530 2535 2000 2
      48 1
      3 1 m5b_23a_od2_boxes = true :=
  m5b_23a_od2_ok_s0 <|
  m5b_23a_od2_ok_s1 <|
  m5b_23a_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
