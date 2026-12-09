/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiA00bbCore

/-!
# Mixed Odd Chunk 3 for `[0.51275,0.5135]x[1.359375,1.36125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7bbha_00bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbha_00bb_od3_0 :
    m7bbha_00bb_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_1 :
    m7bbha_00bb_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_2 :
    m7bbha_00bb_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_3 :
    m7bbha_00bb_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_4 :
    m7bbha_00bb_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_5 :
    m7bbha_00bb_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_6 :
    m7bbha_00bb_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_7 :
    m7bbha_00bb_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_8 :
    m7bbha_00bb_odBoxOk 3
      ⟨136, 137, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_9 :
    m7bbha_00bb_odBoxOk 3
      ⟨137, 138, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_10 :
    m7bbha_00bb_odBoxOk 3
      ⟨138, 139, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_11 :
    m7bbha_00bb_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_12 :
    m7bbha_00bb_odBoxOk 3
      ⟨140, 141, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_13 :
    m7bbha_00bb_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_14 :
    m7bbha_00bb_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_15 :
    m7bbha_00bb_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_16 :
    m7bbha_00bb_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_17 :
    m7bbha_00bb_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_18 :
    m7bbha_00bb_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_19 :
    m7bbha_00bb_odBoxOk 3
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_20 :
    m7bbha_00bb_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_21 :
    m7bbha_00bb_odBoxOk 3
      ⟨290, 291, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_22 :
    m7bbha_00bb_odBoxOk 3
      ⟨291, 292, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_23 :
    m7bbha_00bb_odBoxOk 3
      ⟨292, 293, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_24 :
    m7bbha_00bb_odBoxOk 3
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_25 :
    m7bbha_00bb_odBoxOk 3
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_26 :
    m7bbha_00bb_odBoxOk 3
      ⟨295, 296, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_27 :
    m7bbha_00bb_odBoxOk 3
      ⟨296, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_28 :
    m7bbha_00bb_odBoxOk 3
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_29 :
    m7bbha_00bb_odBoxOk 3
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_30 :
    m7bbha_00bb_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_31 :
    m7bbha_00bb_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_32 :
    m7bbha_00bb_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_33 :
    m7bbha_00bb_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_34 :
    m7bbha_00bb_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_35 :
    m7bbha_00bb_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_36 :
    m7bbha_00bb_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_37 :
    m7bbha_00bb_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_38 :
    m7bbha_00bb_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_39 :
    m7bbha_00bb_odBoxOk 3
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_40 :
    m7bbha_00bb_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_41 :
    m7bbha_00bb_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_42 :
    m7bbha_00bb_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_43 :
    m7bbha_00bb_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_44 :
    m7bbha_00bb_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_45 :
    m7bbha_00bb_odBoxOk 3
      ⟨157, 158, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_46 :
    m7bbha_00bb_odBoxOk 3
      ⟨158, 159, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_47 :
    m7bbha_00bb_odBoxOk 3
      ⟨159, 160, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_48 :
    m7bbha_00bb_odBoxOk 3
      ⟨160, 161, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_49 :
    m7bbha_00bb_odBoxOk 3
      ⟨161, 162, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_50 :
    m7bbha_00bb_odBoxOk 3
      ⟨162, 163, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_51 :
    m7bbha_00bb_odBoxOk 3
      ⟨163, 164, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_52 :
    m7bbha_00bb_odBoxOk 3
      ⟨164, 165, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_53 :
    m7bbha_00bb_odBoxOk 3
      ⟨165, 166, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_54 :
    m7bbha_00bb_odBoxOk 3
      ⟨166, 167, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_55 :
    m7bbha_00bb_odBoxOk 3
      ⟨167, 168, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_56 :
    m7bbha_00bb_odBoxOk 3
      ⟨168, 169, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_57 :
    m7bbha_00bb_odBoxOk 3
      ⟨169, 170, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_58 :
    m7bbha_00bb_odBoxOk 3
      ⟨170, 171, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_59 :
    m7bbha_00bb_odBoxOk 3
      ⟨171, 173, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_60 :
    m7bbha_00bb_odBoxOk 3
      ⟨173, 175, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_61 :
    m7bbha_00bb_odBoxOk 3
      ⟨175, 177, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_62 :
    m7bbha_00bb_odBoxOk 3
      ⟨177, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_63 :
    m7bbha_00bb_odBoxOk 3
      ⟨179, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_64 :
    m7bbha_00bb_odBoxOk 3
      ⟨181, 183, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_65 :
    m7bbha_00bb_odBoxOk 3
      ⟨183, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_66 :
    m7bbha_00bb_odBoxOk 3
      ⟨185, 187, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_67 :
    m7bbha_00bb_odBoxOk 3
      ⟨187, 189, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_68 :
    m7bbha_00bb_odBoxOk 3
      ⟨189, 193, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_69 :
    m7bbha_00bb_odBoxOk 3
      ⟨193, 197, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_70 :
    m7bbha_00bb_odBoxOk 3
      ⟨197, 201, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_71 :
    m7bbha_00bb_odBoxOk 3
      ⟨201, 205, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_72 :
    m7bbha_00bb_odBoxOk 3
      ⟨205, 209, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_73 :
    m7bbha_00bb_odBoxOk 3
      ⟨209, 213, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_74 :
    m7bbha_00bb_odBoxOk 3
      ⟨213, 217, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_75 :
    m7bbha_00bb_odBoxOk 3
      ⟨217, 221, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_76 :
    m7bbha_00bb_odBoxOk 3
      ⟨221, 225, 32, 42, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_77 :
    m7bbha_00bb_odBoxOk 3
      ⟨225, 233, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_78 :
    m7bbha_00bb_odBoxOk 3
      ⟨233, 241, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_79 :
    m7bbha_00bb_odBoxOk 3
      ⟨241, 249, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_80 :
    m7bbha_00bb_odBoxOk 3
      ⟨249, 257, 32, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_81 :
    m7bbha_00bb_odBoxOk 3
      ⟨257, 265, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_82 :
    m7bbha_00bb_odBoxOk 3
      ⟨265, 273, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_83 :
    m7bbha_00bb_odBoxOk 3
      ⟨273, 281, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_84 :
    m7bbha_00bb_odBoxOk 3
      ⟨281, 289, 32, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_85 :
    m7bbha_00bb_odBoxOk 3
      ⟨289, 297, 32, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_86 :
    m7bbha_00bb_odBoxOk 3
      ⟨297, 305, 32, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_87 :
    m7bbha_00bb_odBoxOk 3
      ⟨305, 321, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_88 :
    m7bbha_00bb_odBoxOk 3
      ⟨321, 337, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_89 :
    m7bbha_00bb_odBoxOk 3
      ⟨337, 353, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_90 :
    m7bbha_00bb_odBoxOk 3
      ⟨353, 369, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_91 :
    m7bbha_00bb_odBoxOk 3
      ⟨369, 385, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_92 :
    m7bbha_00bb_odBoxOk 3
      ⟨385, 401, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_93 :
    m7bbha_00bb_odBoxOk 3
      ⟨401, 417, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_94 :
    m7bbha_00bb_odBoxOk 3
      ⟨417, 433, 32, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_95 :
    m7bbha_00bb_odBoxOk 3
      ⟨433, 449, 32, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_96 :
    m7bbha_00bb_odBoxOk 3
      ⟨449, 465, 32, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_97 :
    m7bbha_00bb_odBoxOk 3
      ⟨465, 481, 32, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_98 :
    m7bbha_00bb_odBoxOk 3
      ⟨481, 497, 32, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_99 :
    m7bbha_00bb_odBoxOk 3
      ⟨497, 529, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_100 :
    m7bbha_00bb_odBoxOk 3
      ⟨529, 561, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_101 :
    m7bbha_00bb_odBoxOk 3
      ⟨561, 593, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_102 :
    m7bbha_00bb_odBoxOk 3
      ⟨593, 625, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_103 :
    m7bbha_00bb_odBoxOk 3
      ⟨625, 657, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_104 :
    m7bbha_00bb_odBoxOk 3
      ⟨657, 689, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_105 :
    m7bbha_00bb_odBoxOk 3
      ⟨689, 721, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_106 :
    m7bbha_00bb_odBoxOk 3
      ⟨721, 753, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_107 :
    m7bbha_00bb_odBoxOk 3
      ⟨753, 785, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_108 :
    m7bbha_00bb_odBoxOk 3
      ⟨785, 817, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_109 :
    m7bbha_00bb_odBoxOk 3
      ⟨817, 849, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_110 :
    m7bbha_00bb_odBoxOk 3
      ⟨849, 913, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_111 :
    m7bbha_00bb_odBoxOk 3
      ⟨913, 977, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_112 :
    m7bbha_00bb_odBoxOk 3
      ⟨977, 1041, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_113 :
    m7bbha_00bb_odBoxOk 3
      ⟨1041, 1105, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_114 :
    m7bbha_00bb_odBoxOk 3
      ⟨1105, 1169, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_115 :
    m7bbha_00bb_odBoxOk 3
      ⟨1169, 1233, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_116 :
    m7bbha_00bb_odBoxOk 3
      ⟨1233, 1297, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_117 :
    m7bbha_00bb_odBoxOk 3
      ⟨1297, 1361, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_118 :
    m7bbha_00bb_odBoxOk 3
      ⟨1361, 1425, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_119 :
    m7bbha_00bb_odBoxOk 3
      ⟨1425, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_00bb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_00bb_pPos m7bbha_00bb_pNeg m7bbha_00bb_pPosCol m7bbha_00bb_pNegCol
      4102 4108 10875 10890 8000 3
      48 1
      173 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_00bb_pPos m7bbha_00bb_pNeg m7bbha_00bb_pPosCol m7bbha_00bb_pNegCol
      4102 4108 10875 10890 8000 3
      48 1
      4 1 (m7bbha_00bb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_59 <|
  hr
private theorem m7bbha_00bb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_00bb_pPos m7bbha_00bb_pNeg m7bbha_00bb_pPosCol m7bbha_00bb_pNegCol
      4102 4108 10875 10890 8000 3
      48 1
      173 32 m7bbha_00bb_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_00bb_od3_119 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbha_00bb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_00bb_pPos m7bbha_00bb_pNeg m7bbha_00bb_pPosCol m7bbha_00bb_pNegCol
      4102 4108 10875 10890 8000 3
      48 1
      4 1 m7bbha_00bb_od3_boxes = true :=
  m7bbha_00bb_od3_ok_s0 <|
  m7bbha_00bb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
