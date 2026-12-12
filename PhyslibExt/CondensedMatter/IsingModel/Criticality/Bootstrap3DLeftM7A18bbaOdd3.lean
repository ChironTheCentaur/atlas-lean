/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A18bbaCore

/-!
# Mixed Odd Chunk 3 for `[0.51425,0.515]x[1.2025,1.20375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7a_18bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_18bba_od3_0 :
    m7a_18bba_odBoxOk 3
      ⟨64, 65, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_1 :
    m7a_18bba_odBoxOk 3
      ⟨65, 66, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_2 :
    m7a_18bba_odBoxOk 3
      ⟨66, 67, 16, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_3 :
    m7a_18bba_odBoxOk 3
      ⟨67, 68, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_4 :
    m7a_18bba_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_5 :
    m7a_18bba_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_6 :
    m7a_18bba_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_7 :
    m7a_18bba_odBoxOk 3
      ⟨139, 140, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_8 :
    m7a_18bba_odBoxOk 3
      ⟨140, 141, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_9 :
    m7a_18bba_odBoxOk 3
      ⟨141, 142, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_10 :
    m7a_18bba_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_11 :
    m7a_18bba_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_12 :
    m7a_18bba_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_13 :
    m7a_18bba_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_14 :
    m7a_18bba_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_15 :
    m7a_18bba_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_16 :
    m7a_18bba_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_17 :
    m7a_18bba_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_18 :
    m7a_18bba_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_19 :
    m7a_18bba_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_20 :
    m7a_18bba_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_21 :
    m7a_18bba_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_22 :
    m7a_18bba_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_23 :
    m7a_18bba_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_24 :
    m7a_18bba_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_25 :
    m7a_18bba_odBoxOk 3
      ⟨587, 588, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_26 :
    m7a_18bba_odBoxOk 3
      ⟨588, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_27 :
    m7a_18bba_odBoxOk 3
      ⟨589, 590, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_28 :
    m7a_18bba_odBoxOk 3
      ⟨295, 296, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_29 :
    m7a_18bba_odBoxOk 3
      ⟨296, 297, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_30 :
    m7a_18bba_odBoxOk 3
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_31 :
    m7a_18bba_odBoxOk 3
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_32 :
    m7a_18bba_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_33 :
    m7a_18bba_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_34 :
    m7a_18bba_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_35 :
    m7a_18bba_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_36 :
    m7a_18bba_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_37 :
    m7a_18bba_odBoxOk 3
      ⟨152, 153, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_38 :
    m7a_18bba_odBoxOk 3
      ⟨153, 154, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_39 :
    m7a_18bba_odBoxOk 3
      ⟨154, 155, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_40 :
    m7a_18bba_odBoxOk 3
      ⟨155, 156, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_41 :
    m7a_18bba_odBoxOk 3
      ⟨156, 157, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_42 :
    m7a_18bba_odBoxOk 3
      ⟨157, 158, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_43 :
    m7a_18bba_odBoxOk 3
      ⟨158, 159, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_44 :
    m7a_18bba_odBoxOk 3
      ⟨159, 160, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_45 :
    m7a_18bba_odBoxOk 3
      ⟨160, 161, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_46 :
    m7a_18bba_odBoxOk 3
      ⟨161, 162, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_47 :
    m7a_18bba_odBoxOk 3
      ⟨162, 163, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_48 :
    m7a_18bba_odBoxOk 3
      ⟨163, 165, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_49 :
    m7a_18bba_odBoxOk 3
      ⟨165, 167, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_50 :
    m7a_18bba_odBoxOk 3
      ⟨167, 169, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_51 :
    m7a_18bba_odBoxOk 3
      ⟨169, 171, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_52 :
    m7a_18bba_odBoxOk 3
      ⟨171, 173, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_53 :
    m7a_18bba_odBoxOk 3
      ⟨173, 175, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_54 :
    m7a_18bba_odBoxOk 3
      ⟨175, 177, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_55 :
    m7a_18bba_odBoxOk 3
      ⟨177, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_56 :
    m7a_18bba_odBoxOk 3
      ⟨179, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_57 :
    m7a_18bba_odBoxOk 3
      ⟨181, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_58 :
    m7a_18bba_odBoxOk 3
      ⟨183, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_59 :
    m7a_18bba_odBoxOk 3
      ⟨185, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_60 :
    m7a_18bba_odBoxOk 3
      ⟨187, 189, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_61 :
    m7a_18bba_odBoxOk 3
      ⟨189, 191, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_62 :
    m7a_18bba_odBoxOk 3
      ⟨191, 193, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_63 :
    m7a_18bba_odBoxOk 3
      ⟨193, 195, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_64 :
    m7a_18bba_odBoxOk 3
      ⟨195, 197, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_65 :
    m7a_18bba_odBoxOk 3
      ⟨197, 199, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_66 :
    m7a_18bba_odBoxOk 3
      ⟨199, 201, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_67 :
    m7a_18bba_odBoxOk 3
      ⟨201, 203, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_68 :
    m7a_18bba_odBoxOk 3
      ⟨203, 205, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_69 :
    m7a_18bba_odBoxOk 3
      ⟨205, 207, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_70 :
    m7a_18bba_odBoxOk 3
      ⟨207, 209, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_71 :
    m7a_18bba_odBoxOk 3
      ⟨209, 211, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_72 :
    m7a_18bba_odBoxOk 3
      ⟨211, 213, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_73 :
    m7a_18bba_odBoxOk 3
      ⟨213, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_74 :
    m7a_18bba_odBoxOk 3
      ⟨215, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_75 :
    m7a_18bba_odBoxOk 3
      ⟨217, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_76 :
    m7a_18bba_odBoxOk 3
      ⟨219, 221, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_77 :
    m7a_18bba_odBoxOk 3
      ⟨221, 223, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_78 :
    m7a_18bba_odBoxOk 3
      ⟨223, 225, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_79 :
    m7a_18bba_odBoxOk 3
      ⟨225, 227, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_80 :
    m7a_18bba_odBoxOk 3
      ⟨227, 229, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_81 :
    m7a_18bba_odBoxOk 3
      ⟨229, 231, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_82 :
    m7a_18bba_odBoxOk 3
      ⟨231, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_83 :
    m7a_18bba_odBoxOk 3
      ⟨233, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_84 :
    m7a_18bba_odBoxOk 3
      ⟨235, 237, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_85 :
    m7a_18bba_odBoxOk 3
      ⟨237, 239, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_86 :
    m7a_18bba_odBoxOk 3
      ⟨239, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_87 :
    m7a_18bba_odBoxOk 3
      ⟨241, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_88 :
    m7a_18bba_odBoxOk 3
      ⟨243, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_89 :
    m7a_18bba_odBoxOk 3
      ⟨245, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_90 :
    m7a_18bba_odBoxOk 3
      ⟨247, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_91 :
    m7a_18bba_odBoxOk 3
      ⟨249, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_92 :
    m7a_18bba_odBoxOk 3
      ⟨251, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_93 :
    m7a_18bba_odBoxOk 3
      ⟨253, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_94 :
    m7a_18bba_odBoxOk 3
      ⟨255, 257, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_95 :
    m7a_18bba_odBoxOk 3
      ⟨257, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_96 :
    m7a_18bba_odBoxOk 3
      ⟨259, 261, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_97 :
    m7a_18bba_odBoxOk 3
      ⟨261, 263, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_98 :
    m7a_18bba_odBoxOk 3
      ⟨263, 265, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_99 :
    m7a_18bba_odBoxOk 3
      ⟨265, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_100 :
    m7a_18bba_odBoxOk 3
      ⟨267, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_101 :
    m7a_18bba_odBoxOk 3
      ⟨269, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_102 :
    m7a_18bba_odBoxOk 3
      ⟨271, 273, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_103 :
    m7a_18bba_odBoxOk 3
      ⟨273, 275, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_104 :
    m7a_18bba_odBoxOk 3
      ⟨275, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_105 :
    m7a_18bba_odBoxOk 3
      ⟨277, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_106 :
    m7a_18bba_odBoxOk 3
      ⟨279, 283, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_107 :
    m7a_18bba_odBoxOk 3
      ⟨283, 287, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_108 :
    m7a_18bba_odBoxOk 3
      ⟨287, 291, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_109 :
    m7a_18bba_odBoxOk 3
      ⟨291, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_110 :
    m7a_18bba_odBoxOk 3
      ⟨295, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_111 :
    m7a_18bba_odBoxOk 3
      ⟨299, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_112 :
    m7a_18bba_odBoxOk 3
      ⟨303, 307, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_113 :
    m7a_18bba_odBoxOk 3
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_114 :
    m7a_18bba_odBoxOk 3
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_115 :
    m7a_18bba_odBoxOk 3
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_116 :
    m7a_18bba_odBoxOk 3
      ⟨319, 323, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_117 :
    m7a_18bba_odBoxOk 3
      ⟨323, 327, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_118 :
    m7a_18bba_odBoxOk 3
      ⟨327, 331, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_119 :
    m7a_18bba_odBoxOk 3
      ⟨331, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_120 :
    m7a_18bba_odBoxOk 3
      ⟨339, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_121 :
    m7a_18bba_odBoxOk 3
      ⟨347, 355, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_122 :
    m7a_18bba_odBoxOk 3
      ⟨355, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_123 :
    m7a_18bba_odBoxOk 3
      ⟨363, 371, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_124 :
    m7a_18bba_odBoxOk 3
      ⟨371, 379, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_125 :
    m7a_18bba_odBoxOk 3
      ⟨379, 387, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_126 :
    m7a_18bba_odBoxOk 3
      ⟨387, 395, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_127 :
    m7a_18bba_odBoxOk 3
      ⟨395, 403, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_128 :
    m7a_18bba_odBoxOk 3
      ⟨403, 411, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_129 :
    m7a_18bba_odBoxOk 3
      ⟨411, 419, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_130 :
    m7a_18bba_odBoxOk 3
      ⟨419, 427, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_131 :
    m7a_18bba_odBoxOk 3
      ⟨427, 435, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_132 :
    m7a_18bba_odBoxOk 3
      ⟨435, 451, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_133 :
    m7a_18bba_odBoxOk 3
      ⟨451, 467, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_134 :
    m7a_18bba_odBoxOk 3
      ⟨467, 483, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_135 :
    m7a_18bba_odBoxOk 3
      ⟨483, 499, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_136 :
    m7a_18bba_odBoxOk 3
      ⟨499, 515, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_137 :
    m7a_18bba_odBoxOk 3
      ⟨515, 531, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_138 :
    m7a_18bba_odBoxOk 3
      ⟨531, 547, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_139 :
    m7a_18bba_odBoxOk 3
      ⟨547, 563, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_140 :
    m7a_18bba_odBoxOk 3
      ⟨563, 579, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_141 :
    m7a_18bba_odBoxOk 3
      ⟨579, 595, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_142 :
    m7a_18bba_odBoxOk 3
      ⟨595, 611, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_143 :
    m7a_18bba_odBoxOk 3
      ⟨611, 627, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_144 :
    m7a_18bba_odBoxOk 3
      ⟨627, 659, 32, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_145 :
    m7a_18bba_odBoxOk 3
      ⟨659, 691, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_146 :
    m7a_18bba_odBoxOk 3
      ⟨691, 723, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_147 :
    m7a_18bba_odBoxOk 3
      ⟨723, 755, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_148 :
    m7a_18bba_odBoxOk 3
      ⟨755, 787, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_149 :
    m7a_18bba_odBoxOk 3
      ⟨787, 819, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_150 :
    m7a_18bba_odBoxOk 3
      ⟨819, 851, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_151 :
    m7a_18bba_odBoxOk 3
      ⟨851, 883, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_152 :
    m7a_18bba_odBoxOk 3
      ⟨883, 915, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_153 :
    m7a_18bba_odBoxOk 3
      ⟨915, 947, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_154 :
    m7a_18bba_odBoxOk 3
      ⟨947, 979, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_155 :
    m7a_18bba_odBoxOk 3
      ⟨979, 1011, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_156 :
    m7a_18bba_odBoxOk 3
      ⟨1011, 1043, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_157 :
    m7a_18bba_odBoxOk 3
      ⟨1043, 1107, 32, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_158 :
    m7a_18bba_odBoxOk 3
      ⟨1107, 1171, 32, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_159 :
    m7a_18bba_odBoxOk 3
      ⟨1171, 1235, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_160 :
    m7a_18bba_odBoxOk 3
      ⟨1235, 1299, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_161 :
    m7a_18bba_odBoxOk 3
      ⟨1299, 1363, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_162 :
    m7a_18bba_odBoxOk 3
      ⟨1363, 1427, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_163 :
    m7a_18bba_odBoxOk 3
      ⟨2854, 2963, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_164 :
    m7a_18bba_odBoxOk 3
      ⟨2963, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18bba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18bba_pPos m7a_18bba_pNeg m7a_18bba_pPosCol m7a_18bba_pNegCol
      2057 2060 4810 4815 4000 3
      48 1
      187 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18bba_pPos m7a_18bba_pNeg m7a_18bba_pPosCol m7a_18bba_pNegCol
      2057 2060 4810 4815 4000 3
      48 1
      4 1 (m7a_18bba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_59 <|
  hr
private theorem m7a_18bba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18bba_pPos m7a_18bba_pNeg m7a_18bba_pPosCol m7a_18bba_pNegCol
      2057 2060 4810 4815 4000 3
      48 1
      339 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18bba_pPos m7a_18bba_pNeg m7a_18bba_pPosCol m7a_18bba_pNegCol
      2057 2060 4810 4815 4000 3
      48 1
      187 32 (m7a_18bba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_119 <|
  hr
private theorem m7a_18bba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18bba_pPos m7a_18bba_pNeg m7a_18bba_pPosCol m7a_18bba_pNegCol
      2057 2060 4810 4815 4000 3
      48 1
      339 32 m7a_18bba_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18bba_od3_164 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_18bba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18bba_pPos m7a_18bba_pNeg m7a_18bba_pPosCol m7a_18bba_pNegCol
      2057 2060 4810 4815 4000 3
      48 1
      4 1 m7a_18bba_od3_boxes = true :=
  m7a_18bba_od3_ok_s0 <|
  m7a_18bba_od3_ok_s1 <|
  m7a_18bba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
