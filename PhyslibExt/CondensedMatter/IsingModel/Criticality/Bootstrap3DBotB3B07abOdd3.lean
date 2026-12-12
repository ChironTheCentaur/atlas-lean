/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B07abCore

/-!
# Mixed Odd Chunk 3 for `[0.517,0.5184]x[1.3035,1.305]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b3b_07ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_07ab_od3_0 :
    b3b_07ab_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_1 :
    b3b_07ab_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_2 :
    b3b_07ab_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_3 :
    b3b_07ab_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_4 :
    b3b_07ab_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_5 :
    b3b_07ab_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_6 :
    b3b_07ab_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_7 :
    b3b_07ab_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_8 :
    b3b_07ab_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_9 :
    b3b_07ab_odBoxOk 3
      ⟨137, 138, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_10 :
    b3b_07ab_odBoxOk 3
      ⟨138, 139, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_11 :
    b3b_07ab_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_12 :
    b3b_07ab_odBoxOk 3
      ⟨140, 141, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_13 :
    b3b_07ab_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_14 :
    b3b_07ab_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_15 :
    b3b_07ab_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_16 :
    b3b_07ab_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_17 :
    b3b_07ab_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_18 :
    b3b_07ab_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_19 :
    b3b_07ab_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_20 :
    b3b_07ab_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_21 :
    b3b_07ab_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_22 :
    b3b_07ab_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_23 :
    b3b_07ab_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_24 :
    b3b_07ab_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_25 :
    b3b_07ab_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_26 :
    b3b_07ab_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_27 :
    b3b_07ab_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_28 :
    b3b_07ab_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_29 :
    b3b_07ab_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_30 :
    b3b_07ab_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_31 :
    b3b_07ab_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_32 :
    b3b_07ab_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_33 :
    b3b_07ab_odBoxOk 3
      ⟨590, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_34 :
    b3b_07ab_odBoxOk 3
      ⟨591, 592, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_35 :
    b3b_07ab_odBoxOk 3
      ⟨296, 297, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_36 :
    b3b_07ab_odBoxOk 3
      ⟨297, 298, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_37 :
    b3b_07ab_odBoxOk 3
      ⟨298, 299, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_38 :
    b3b_07ab_odBoxOk 3
      ⟨299, 300, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_39 :
    b3b_07ab_odBoxOk 3
      ⟨300, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_40 :
    b3b_07ab_odBoxOk 3
      ⟨301, 302, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_41 :
    b3b_07ab_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_42 :
    b3b_07ab_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_43 :
    b3b_07ab_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_44 :
    b3b_07ab_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_45 :
    b3b_07ab_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_46 :
    b3b_07ab_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_47 :
    b3b_07ab_odBoxOk 3
      ⟨154, 155, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_48 :
    b3b_07ab_odBoxOk 3
      ⟨155, 156, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_49 :
    b3b_07ab_odBoxOk 3
      ⟨156, 157, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_50 :
    b3b_07ab_odBoxOk 3
      ⟨157, 158, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_51 :
    b3b_07ab_odBoxOk 3
      ⟨158, 159, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_52 :
    b3b_07ab_odBoxOk 3
      ⟨159, 160, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_53 :
    b3b_07ab_odBoxOk 3
      ⟨160, 161, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_54 :
    b3b_07ab_odBoxOk 3
      ⟨161, 162, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_55 :
    b3b_07ab_odBoxOk 3
      ⟨162, 163, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_56 :
    b3b_07ab_odBoxOk 3
      ⟨163, 164, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_57 :
    b3b_07ab_odBoxOk 3
      ⟨164, 165, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_58 :
    b3b_07ab_odBoxOk 3
      ⟨165, 166, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_59 :
    b3b_07ab_odBoxOk 3
      ⟨166, 167, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_60 :
    b3b_07ab_odBoxOk 3
      ⟨167, 168, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_61 :
    b3b_07ab_odBoxOk 3
      ⟨168, 169, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_62 :
    b3b_07ab_odBoxOk 3
      ⟨169, 170, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_63 :
    b3b_07ab_odBoxOk 3
      ⟨170, 171, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_64 :
    b3b_07ab_odBoxOk 3
      ⟨171, 173, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_65 :
    b3b_07ab_odBoxOk 3
      ⟨173, 175, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_66 :
    b3b_07ab_odBoxOk 3
      ⟨175, 177, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_67 :
    b3b_07ab_odBoxOk 3
      ⟨177, 179, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_68 :
    b3b_07ab_odBoxOk 3
      ⟨179, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_69 :
    b3b_07ab_odBoxOk 3
      ⟨181, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_70 :
    b3b_07ab_odBoxOk 3
      ⟨183, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_71 :
    b3b_07ab_odBoxOk 3
      ⟨185, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_72 :
    b3b_07ab_odBoxOk 3
      ⟨187, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_73 :
    b3b_07ab_odBoxOk 3
      ⟨189, 191, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_74 :
    b3b_07ab_odBoxOk 3
      ⟨191, 193, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_75 :
    b3b_07ab_odBoxOk 3
      ⟨193, 195, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_76 :
    b3b_07ab_odBoxOk 3
      ⟨195, 197, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_77 :
    b3b_07ab_odBoxOk 3
      ⟨197, 199, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_78 :
    b3b_07ab_odBoxOk 3
      ⟨199, 201, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_79 :
    b3b_07ab_odBoxOk 3
      ⟨201, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_80 :
    b3b_07ab_odBoxOk 3
      ⟨203, 205, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_81 :
    b3b_07ab_odBoxOk 3
      ⟨205, 207, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_82 :
    b3b_07ab_odBoxOk 3
      ⟨207, 209, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_83 :
    b3b_07ab_odBoxOk 3
      ⟨209, 211, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_84 :
    b3b_07ab_odBoxOk 3
      ⟨211, 213, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_85 :
    b3b_07ab_odBoxOk 3
      ⟨213, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_86 :
    b3b_07ab_odBoxOk 3
      ⟨215, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_87 :
    b3b_07ab_odBoxOk 3
      ⟨217, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_88 :
    b3b_07ab_odBoxOk 3
      ⟨219, 221, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_89 :
    b3b_07ab_odBoxOk 3
      ⟨221, 223, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_90 :
    b3b_07ab_odBoxOk 3
      ⟨223, 225, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_91 :
    b3b_07ab_odBoxOk 3
      ⟨225, 227, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_92 :
    b3b_07ab_odBoxOk 3
      ⟨227, 229, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_93 :
    b3b_07ab_odBoxOk 3
      ⟨229, 231, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_94 :
    b3b_07ab_odBoxOk 3
      ⟨231, 233, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_95 :
    b3b_07ab_odBoxOk 3
      ⟨233, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_96 :
    b3b_07ab_odBoxOk 3
      ⟨235, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_97 :
    b3b_07ab_odBoxOk 3
      ⟨237, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_98 :
    b3b_07ab_odBoxOk 3
      ⟨239, 241, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_99 :
    b3b_07ab_odBoxOk 3
      ⟨241, 243, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_100 :
    b3b_07ab_odBoxOk 3
      ⟨243, 245, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_101 :
    b3b_07ab_odBoxOk 3
      ⟨245, 247, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_102 :
    b3b_07ab_odBoxOk 3
      ⟨247, 249, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_103 :
    b3b_07ab_odBoxOk 3
      ⟨249, 251, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_104 :
    b3b_07ab_odBoxOk 3
      ⟨251, 253, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_105 :
    b3b_07ab_odBoxOk 3
      ⟨253, 255, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_106 :
    b3b_07ab_odBoxOk 3
      ⟨255, 257, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_107 :
    b3b_07ab_odBoxOk 3
      ⟨257, 259, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_108 :
    b3b_07ab_odBoxOk 3
      ⟨259, 261, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_109 :
    b3b_07ab_odBoxOk 3
      ⟨261, 265, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_110 :
    b3b_07ab_odBoxOk 3
      ⟨265, 269, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_111 :
    b3b_07ab_odBoxOk 3
      ⟨269, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_112 :
    b3b_07ab_odBoxOk 3
      ⟨273, 277, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_113 :
    b3b_07ab_odBoxOk 3
      ⟨277, 281, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_114 :
    b3b_07ab_odBoxOk 3
      ⟨281, 285, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_115 :
    b3b_07ab_odBoxOk 3
      ⟨285, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_116 :
    b3b_07ab_odBoxOk 3
      ⟨289, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_117 :
    b3b_07ab_odBoxOk 3
      ⟨293, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_118 :
    b3b_07ab_odBoxOk 3
      ⟨297, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_119 :
    b3b_07ab_odBoxOk 3
      ⟨301, 305, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_120 :
    b3b_07ab_odBoxOk 3
      ⟨305, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_121 :
    b3b_07ab_odBoxOk 3
      ⟨309, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_122 :
    b3b_07ab_odBoxOk 3
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_123 :
    b3b_07ab_odBoxOk 3
      ⟨317, 321, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_124 :
    b3b_07ab_odBoxOk 3
      ⟨321, 325, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_125 :
    b3b_07ab_odBoxOk 3
      ⟨325, 329, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_126 :
    b3b_07ab_odBoxOk 3
      ⟨329, 333, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_127 :
    b3b_07ab_odBoxOk 3
      ⟨333, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_128 :
    b3b_07ab_odBoxOk 3
      ⟨341, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_129 :
    b3b_07ab_odBoxOk 3
      ⟨349, 357, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_130 :
    b3b_07ab_odBoxOk 3
      ⟨357, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_131 :
    b3b_07ab_odBoxOk 3
      ⟨365, 373, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_132 :
    b3b_07ab_odBoxOk 3
      ⟨373, 381, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_133 :
    b3b_07ab_odBoxOk 3
      ⟨381, 389, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_134 :
    b3b_07ab_odBoxOk 3
      ⟨389, 397, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_135 :
    b3b_07ab_odBoxOk 3
      ⟨397, 405, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_136 :
    b3b_07ab_odBoxOk 3
      ⟨405, 413, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_137 :
    b3b_07ab_odBoxOk 3
      ⟨413, 421, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_138 :
    b3b_07ab_odBoxOk 3
      ⟨421, 429, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_139 :
    b3b_07ab_odBoxOk 3
      ⟨429, 437, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_140 :
    b3b_07ab_odBoxOk 3
      ⟨437, 445, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_141 :
    b3b_07ab_odBoxOk 3
      ⟨445, 461, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_142 :
    b3b_07ab_odBoxOk 3
      ⟨461, 477, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_143 :
    b3b_07ab_odBoxOk 3
      ⟨477, 493, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_144 :
    b3b_07ab_odBoxOk 3
      ⟨493, 509, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_145 :
    b3b_07ab_odBoxOk 3
      ⟨509, 525, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_146 :
    b3b_07ab_odBoxOk 3
      ⟨525, 541, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_147 :
    b3b_07ab_odBoxOk 3
      ⟨541, 557, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_148 :
    b3b_07ab_odBoxOk 3
      ⟨557, 573, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_149 :
    b3b_07ab_odBoxOk 3
      ⟨573, 589, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_150 :
    b3b_07ab_odBoxOk 3
      ⟨589, 605, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_151 :
    b3b_07ab_odBoxOk 3
      ⟨605, 621, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_152 :
    b3b_07ab_odBoxOk 3
      ⟨621, 637, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_153 :
    b3b_07ab_odBoxOk 3
      ⟨637, 653, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_154 :
    b3b_07ab_odBoxOk 3
      ⟨653, 669, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_155 :
    b3b_07ab_odBoxOk 3
      ⟨669, 701, 32, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_156 :
    b3b_07ab_odBoxOk 3
      ⟨701, 733, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_157 :
    b3b_07ab_odBoxOk 3
      ⟨733, 765, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_158 :
    b3b_07ab_odBoxOk 3
      ⟨765, 797, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_159 :
    b3b_07ab_odBoxOk 3
      ⟨797, 829, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_160 :
    b3b_07ab_odBoxOk 3
      ⟨829, 861, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_161 :
    b3b_07ab_odBoxOk 3
      ⟨861, 893, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_162 :
    b3b_07ab_odBoxOk 3
      ⟨893, 925, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_163 :
    b3b_07ab_odBoxOk 3
      ⟨925, 957, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_164 :
    b3b_07ab_odBoxOk 3
      ⟨957, 989, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_165 :
    b3b_07ab_odBoxOk 3
      ⟨989, 1021, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_166 :
    b3b_07ab_odBoxOk 3
      ⟨1021, 1053, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_167 :
    b3b_07ab_odBoxOk 3
      ⟨1053, 1085, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_168 :
    b3b_07ab_odBoxOk 3
      ⟨1085, 1149, 32, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_169 :
    b3b_07ab_odBoxOk 3
      ⟨1149, 1213, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_170 :
    b3b_07ab_odBoxOk 3
      ⟨1213, 1277, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_171 :
    b3b_07ab_odBoxOk 3
      ⟨1277, 1341, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_172 :
    b3b_07ab_odBoxOk 3
      ⟨1341, 1405, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_173 :
    b3b_07ab_odBoxOk 3
      ⟨1405, 1469, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_174 :
    b3b_07ab_odBoxOk 3
      ⟨1469, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_07ab_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07ab_pPos b3b_07ab_pNeg b3b_07ab_pPosCol b3b_07ab_pNegCol
      5170 5184 13035 13050 10000 3
      48 1
      167 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07ab_pPos b3b_07ab_pNeg b3b_07ab_pPosCol b3b_07ab_pNegCol
      5170 5184 13035 13050 10000 3
      48 1
      4 1 (b3b_07ab_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_59 <|
  hr
private theorem b3b_07ab_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07ab_pPos b3b_07ab_pNeg b3b_07ab_pPosCol b3b_07ab_pNegCol
      5170 5184 13035 13050 10000 3
      48 1
      305 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07ab_pPos b3b_07ab_pNeg b3b_07ab_pPosCol b3b_07ab_pNegCol
      5170 5184 13035 13050 10000 3
      48 1
      167 32 (b3b_07ab_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_119 <|
  hr
private theorem b3b_07ab_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07ab_pPos b3b_07ab_pNeg b3b_07ab_pPosCol b3b_07ab_pNegCol
      5170 5184 13035 13050 10000 3
      48 1
      305 32 b3b_07ab_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_07ab_od3_174 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_07ab_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_07ab_pPos b3b_07ab_pNeg b3b_07ab_pPosCol b3b_07ab_pNegCol
      5170 5184 13035 13050 10000 3
      48 1
      4 1 b3b_07ab_od3_boxes = true :=
  b3b_07ab_od3_ok_s0 <|
  b3b_07ab_od3_ok_s1 <|
  b3b_07ab_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
