/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00baCore

/-!
# Mixed Odd Chunk 2 for `[0.5135,0.51425]x[1.355625,1.3575]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7bbco_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbco_00ba_od2_0 :
    m7bbco_00ba_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_1 :
    m7bbco_00ba_odBoxOk 2
      ⟨49, 50, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_2 :
    m7bbco_00ba_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_3 :
    m7bbco_00ba_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_4 :
    m7bbco_00ba_odBoxOk 2
      ⟨52, 53, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_5 :
    m7bbco_00ba_odBoxOk 2
      ⟨53, 54, 16, 45, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_6 :
    m7bbco_00ba_odBoxOk 2
      ⟨108, 109, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_7 :
    m7bbco_00ba_odBoxOk 2
      ⟨109, 110, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_8 :
    m7bbco_00ba_odBoxOk 2
      ⟨110, 111, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_9 :
    m7bbco_00ba_odBoxOk 2
      ⟨111, 112, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_10 :
    m7bbco_00ba_odBoxOk 2
      ⟨224, 225, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_11 :
    m7bbco_00ba_odBoxOk 2
      ⟨225, 226, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_12 :
    m7bbco_00ba_odBoxOk 2
      ⟨226, 227, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_13 :
    m7bbco_00ba_odBoxOk 2
      ⟨227, 228, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_14 :
    m7bbco_00ba_odBoxOk 2
      ⟨228, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_15 :
    m7bbco_00ba_odBoxOk 2
      ⟨229, 230, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_16 :
    m7bbco_00ba_odBoxOk 2
      ⟨230, 231, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_17 :
    m7bbco_00ba_odBoxOk 2
      ⟨231, 232, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_18 :
    m7bbco_00ba_odBoxOk 2
      ⟨232, 233, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_19 :
    m7bbco_00ba_odBoxOk 2
      ⟨233, 234, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_20 :
    m7bbco_00ba_odBoxOk 2
      ⟨234, 235, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_21 :
    m7bbco_00ba_odBoxOk 2
      ⟨235, 236, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_22 :
    m7bbco_00ba_odBoxOk 2
      ⟨236, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_23 :
    m7bbco_00ba_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_24 :
    m7bbco_00ba_odBoxOk 2
      ⟨238, 239, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_25 :
    m7bbco_00ba_odBoxOk 2
      ⟨239, 240, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_26 :
    m7bbco_00ba_odBoxOk 2
      ⟨240, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_27 :
    m7bbco_00ba_odBoxOk 2
      ⟨241, 242, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_28 :
    m7bbco_00ba_odBoxOk 2
      ⟨242, 243, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_29 :
    m7bbco_00ba_odBoxOk 2
      ⟨243, 244, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_30 :
    m7bbco_00ba_odBoxOk 2
      ⟨244, 245, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_31 :
    m7bbco_00ba_odBoxOk 2
      ⟨245, 246, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_32 :
    m7bbco_00ba_odBoxOk 2
      ⟨246, 247, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_33 :
    m7bbco_00ba_odBoxOk 2
      ⟨247, 248, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_34 :
    m7bbco_00ba_odBoxOk 2
      ⟨248, 249, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_35 :
    m7bbco_00ba_odBoxOk 2
      ⟨249, 250, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_36 :
    m7bbco_00ba_odBoxOk 2
      ⟨250, 251, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_37 :
    m7bbco_00ba_odBoxOk 2
      ⟨251, 252, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_38 :
    m7bbco_00ba_odBoxOk 2
      ⟨252, 253, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_39 :
    m7bbco_00ba_odBoxOk 2
      ⟨253, 254, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_40 :
    m7bbco_00ba_odBoxOk 2
      ⟨254, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_41 :
    m7bbco_00ba_odBoxOk 2
      ⟨255, 256, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_42 :
    m7bbco_00ba_odBoxOk 2
      ⟨256, 257, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_43 :
    m7bbco_00ba_odBoxOk 2
      ⟨257, 258, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_44 :
    m7bbco_00ba_odBoxOk 2
      ⟨258, 259, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_45 :
    m7bbco_00ba_odBoxOk 2
      ⟨259, 260, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_46 :
    m7bbco_00ba_odBoxOk 2
      ⟨260, 261, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_47 :
    m7bbco_00ba_odBoxOk 2
      ⟨261, 262, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_48 :
    m7bbco_00ba_odBoxOk 2
      ⟨262, 263, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_49 :
    m7bbco_00ba_odBoxOk 2
      ⟨263, 264, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_50 :
    m7bbco_00ba_odBoxOk 2
      ⟨264, 265, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_51 :
    m7bbco_00ba_odBoxOk 2
      ⟨265, 266, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_52 :
    m7bbco_00ba_odBoxOk 2
      ⟨266, 267, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_53 :
    m7bbco_00ba_odBoxOk 2
      ⟨267, 268, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_54 :
    m7bbco_00ba_odBoxOk 2
      ⟨268, 269, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_55 :
    m7bbco_00ba_odBoxOk 2
      ⟨269, 270, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_56 :
    m7bbco_00ba_odBoxOk 2
      ⟨270, 271, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_57 :
    m7bbco_00ba_odBoxOk 2
      ⟨271, 272, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_58 :
    m7bbco_00ba_odBoxOk 2
      ⟨272, 273, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_59 :
    m7bbco_00ba_odBoxOk 2
      ⟨273, 274, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_60 :
    m7bbco_00ba_odBoxOk 2
      ⟨274, 275, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_61 :
    m7bbco_00ba_odBoxOk 2
      ⟨275, 276, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_62 :
    m7bbco_00ba_odBoxOk 2
      ⟨276, 277, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_63 :
    m7bbco_00ba_odBoxOk 2
      ⟨277, 278, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_64 :
    m7bbco_00ba_odBoxOk 2
      ⟨278, 279, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_65 :
    m7bbco_00ba_odBoxOk 2
      ⟨279, 280, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_66 :
    m7bbco_00ba_odBoxOk 2
      ⟨280, 281, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_67 :
    m7bbco_00ba_odBoxOk 2
      ⟨281, 282, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_68 :
    m7bbco_00ba_odBoxOk 2
      ⟨282, 283, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_69 :
    m7bbco_00ba_odBoxOk 2
      ⟨283, 284, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_70 :
    m7bbco_00ba_odBoxOk 2
      ⟨284, 285, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_71 :
    m7bbco_00ba_odBoxOk 2
      ⟨285, 286, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_72 :
    m7bbco_00ba_odBoxOk 2
      ⟨286, 287, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_73 :
    m7bbco_00ba_odBoxOk 2
      ⟨287, 288, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_74 :
    m7bbco_00ba_odBoxOk 2
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_75 :
    m7bbco_00ba_odBoxOk 2
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_76 :
    m7bbco_00ba_odBoxOk 2
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_77 :
    m7bbco_00ba_odBoxOk 2
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_78 :
    m7bbco_00ba_odBoxOk 2
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_79 :
    m7bbco_00ba_odBoxOk 2
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_80 :
    m7bbco_00ba_odBoxOk 2
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_81 :
    m7bbco_00ba_odBoxOk 2
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_82 :
    m7bbco_00ba_odBoxOk 2
      ⟨148, 149, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_83 :
    m7bbco_00ba_odBoxOk 2
      ⟨149, 150, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_84 :
    m7bbco_00ba_odBoxOk 2
      ⟨150, 151, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_85 :
    m7bbco_00ba_odBoxOk 2
      ⟨151, 152, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_86 :
    m7bbco_00ba_odBoxOk 2
      ⟨152, 153, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_87 :
    m7bbco_00ba_odBoxOk 2
      ⟨153, 154, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_88 :
    m7bbco_00ba_odBoxOk 2
      ⟨154, 155, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_89 :
    m7bbco_00ba_odBoxOk 2
      ⟨155, 156, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_90 :
    m7bbco_00ba_odBoxOk 2
      ⟨156, 157, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_91 :
    m7bbco_00ba_odBoxOk 2
      ⟨157, 158, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_92 :
    m7bbco_00ba_odBoxOk 2
      ⟨158, 159, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_93 :
    m7bbco_00ba_odBoxOk 2
      ⟨159, 160, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_94 :
    m7bbco_00ba_odBoxOk 2
      ⟨160, 161, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_95 :
    m7bbco_00ba_odBoxOk 2
      ⟨161, 162, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_96 :
    m7bbco_00ba_odBoxOk 2
      ⟨162, 163, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_97 :
    m7bbco_00ba_odBoxOk 2
      ⟨163, 164, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_98 :
    m7bbco_00ba_odBoxOk 2
      ⟨164, 165, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_99 :
    m7bbco_00ba_odBoxOk 2
      ⟨165, 166, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_100 :
    m7bbco_00ba_odBoxOk 2
      ⟨166, 167, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_101 :
    m7bbco_00ba_odBoxOk 2
      ⟨167, 168, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_102 :
    m7bbco_00ba_odBoxOk 2
      ⟨168, 169, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_103 :
    m7bbco_00ba_odBoxOk 2
      ⟨169, 171, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_104 :
    m7bbco_00ba_odBoxOk 2
      ⟨171, 173, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_105 :
    m7bbco_00ba_odBoxOk 2
      ⟨173, 175, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_106 :
    m7bbco_00ba_odBoxOk 2
      ⟨175, 177, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_107 :
    m7bbco_00ba_odBoxOk 2
      ⟨177, 179, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_108 :
    m7bbco_00ba_odBoxOk 2
      ⟨179, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_109 :
    m7bbco_00ba_odBoxOk 2
      ⟨181, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_110 :
    m7bbco_00ba_odBoxOk 2
      ⟨183, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_111 :
    m7bbco_00ba_odBoxOk 2
      ⟨185, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_112 :
    m7bbco_00ba_odBoxOk 2
      ⟨187, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_113 :
    m7bbco_00ba_odBoxOk 2
      ⟨189, 191, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_114 :
    m7bbco_00ba_odBoxOk 2
      ⟨191, 193, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_115 :
    m7bbco_00ba_odBoxOk 2
      ⟨193, 195, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_116 :
    m7bbco_00ba_odBoxOk 2
      ⟨195, 197, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_117 :
    m7bbco_00ba_odBoxOk 2
      ⟨197, 199, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_118 :
    m7bbco_00ba_odBoxOk 2
      ⟨199, 201, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_119 :
    m7bbco_00ba_odBoxOk 2
      ⟨201, 203, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_120 :
    m7bbco_00ba_odBoxOk 2
      ⟨203, 205, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_121 :
    m7bbco_00ba_odBoxOk 2
      ⟨205, 207, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_122 :
    m7bbco_00ba_odBoxOk 2
      ⟨207, 209, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_123 :
    m7bbco_00ba_odBoxOk 2
      ⟨209, 211, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_124 :
    m7bbco_00ba_odBoxOk 2
      ⟨211, 213, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_125 :
    m7bbco_00ba_odBoxOk 2
      ⟨213, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_126 :
    m7bbco_00ba_odBoxOk 2
      ⟨215, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_127 :
    m7bbco_00ba_odBoxOk 2
      ⟨217, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_128 :
    m7bbco_00ba_odBoxOk 2
      ⟨219, 221, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_129 :
    m7bbco_00ba_odBoxOk 2
      ⟨221, 223, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_130 :
    m7bbco_00ba_odBoxOk 2
      ⟨223, 225, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_131 :
    m7bbco_00ba_odBoxOk 2
      ⟨225, 227, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_132 :
    m7bbco_00ba_odBoxOk 2
      ⟨227, 229, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_133 :
    m7bbco_00ba_odBoxOk 2
      ⟨229, 231, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_134 :
    m7bbco_00ba_odBoxOk 2
      ⟨231, 233, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_135 :
    m7bbco_00ba_odBoxOk 2
      ⟨233, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_136 :
    m7bbco_00ba_odBoxOk 2
      ⟨235, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_137 :
    m7bbco_00ba_odBoxOk 2
      ⟨237, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_138 :
    m7bbco_00ba_odBoxOk 2
      ⟨239, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_139 :
    m7bbco_00ba_odBoxOk 2
      ⟨241, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_140 :
    m7bbco_00ba_odBoxOk 2
      ⟨243, 245, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_141 :
    m7bbco_00ba_odBoxOk 2
      ⟨245, 247, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_142 :
    m7bbco_00ba_odBoxOk 2
      ⟨247, 249, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_143 :
    m7bbco_00ba_odBoxOk 2
      ⟨249, 251, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_144 :
    m7bbco_00ba_odBoxOk 2
      ⟨251, 253, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_145 :
    m7bbco_00ba_odBoxOk 2
      ⟨253, 255, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_146 :
    m7bbco_00ba_odBoxOk 2
      ⟨255, 257, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_147 :
    m7bbco_00ba_odBoxOk 2
      ⟨257, 261, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_148 :
    m7bbco_00ba_odBoxOk 2
      ⟨261, 265, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_149 :
    m7bbco_00ba_odBoxOk 2
      ⟨265, 269, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_150 :
    m7bbco_00ba_odBoxOk 2
      ⟨269, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_151 :
    m7bbco_00ba_odBoxOk 2
      ⟨273, 277, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_152 :
    m7bbco_00ba_odBoxOk 2
      ⟨277, 281, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_153 :
    m7bbco_00ba_odBoxOk 2
      ⟨281, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_154 :
    m7bbco_00ba_odBoxOk 2
      ⟨285, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_155 :
    m7bbco_00ba_odBoxOk 2
      ⟨289, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_156 :
    m7bbco_00ba_odBoxOk 2
      ⟨293, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_157 :
    m7bbco_00ba_odBoxOk 2
      ⟨297, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_158 :
    m7bbco_00ba_odBoxOk 2
      ⟨301, 305, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_159 :
    m7bbco_00ba_odBoxOk 2
      ⟨305, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_160 :
    m7bbco_00ba_odBoxOk 2
      ⟨309, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_161 :
    m7bbco_00ba_odBoxOk 2
      ⟨313, 317, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_162 :
    m7bbco_00ba_odBoxOk 2
      ⟨317, 325, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_163 :
    m7bbco_00ba_odBoxOk 2
      ⟨325, 333, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_164 :
    m7bbco_00ba_odBoxOk 2
      ⟨333, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_165 :
    m7bbco_00ba_odBoxOk 2
      ⟨341, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_166 :
    m7bbco_00ba_odBoxOk 2
      ⟨349, 357, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_167 :
    m7bbco_00ba_odBoxOk 2
      ⟨357, 365, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_168 :
    m7bbco_00ba_odBoxOk 2
      ⟨365, 373, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_169 :
    m7bbco_00ba_odBoxOk 2
      ⟨373, 381, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_170 :
    m7bbco_00ba_odBoxOk 2
      ⟨381, 389, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_171 :
    m7bbco_00ba_odBoxOk 2
      ⟨389, 397, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_172 :
    m7bbco_00ba_odBoxOk 2
      ⟨397, 405, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_173 :
    m7bbco_00ba_odBoxOk 2
      ⟨405, 413, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_174 :
    m7bbco_00ba_odBoxOk 2
      ⟨413, 421, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_175 :
    m7bbco_00ba_odBoxOk 2
      ⟨421, 437, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_176 :
    m7bbco_00ba_odBoxOk 2
      ⟨437, 453, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_177 :
    m7bbco_00ba_odBoxOk 2
      ⟨453, 469, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_178 :
    m7bbco_00ba_odBoxOk 2
      ⟨469, 485, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_179 :
    m7bbco_00ba_odBoxOk 2
      ⟨485, 501, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_180 :
    m7bbco_00ba_odBoxOk 2
      ⟨501, 517, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_181 :
    m7bbco_00ba_odBoxOk 2
      ⟨517, 533, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_182 :
    m7bbco_00ba_odBoxOk 2
      ⟨533, 549, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_183 :
    m7bbco_00ba_odBoxOk 2
      ⟨549, 565, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_184 :
    m7bbco_00ba_odBoxOk 2
      ⟨565, 581, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_185 :
    m7bbco_00ba_odBoxOk 2
      ⟨581, 597, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_186 :
    m7bbco_00ba_odBoxOk 2
      ⟨597, 629, 32, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_187 :
    m7bbco_00ba_odBoxOk 2
      ⟨629, 661, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_188 :
    m7bbco_00ba_odBoxOk 2
      ⟨661, 693, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_189 :
    m7bbco_00ba_odBoxOk 2
      ⟨693, 725, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_190 :
    m7bbco_00ba_odBoxOk 2
      ⟨725, 757, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_191 :
    m7bbco_00ba_odBoxOk 2
      ⟨757, 789, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_192 :
    m7bbco_00ba_odBoxOk 2
      ⟨789, 821, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_193 :
    m7bbco_00ba_odBoxOk 2
      ⟨821, 853, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_194 :
    m7bbco_00ba_odBoxOk 2
      ⟨853, 885, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_195 :
    m7bbco_00ba_odBoxOk 2
      ⟨885, 917, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_196 :
    m7bbco_00ba_odBoxOk 2
      ⟨917, 981, 32, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_197 :
    m7bbco_00ba_odBoxOk 2
      ⟨981, 1045, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_198 :
    m7bbco_00ba_odBoxOk 2
      ⟨1045, 1109, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_199 :
    m7bbco_00ba_odBoxOk 2
      ⟨1109, 1173, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_200 :
    m7bbco_00ba_odBoxOk 2
      ⟨1173, 1237, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_201 :
    m7bbco_00ba_odBoxOk 2
      ⟨1237, 1301, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_202 :
    m7bbco_00ba_odBoxOk 2
      ⟨1301, 1365, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_203 :
    m7bbco_00ba_odBoxOk 2
      ⟨1365, 1429, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_204 :
    m7bbco_00ba_odBoxOk 2
      ⟨1429, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00ba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00ba_pPos m7bbco_00ba_pNeg m7bbco_00ba_pPosCol m7bbco_00ba_pNegCol
      4108 4114 10845 10860 8000 2
      48 1
      274 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00ba_pPos m7bbco_00ba_pNeg m7bbco_00ba_pPosCol m7bbco_00ba_pNegCol
      4108 4114 10845 10860 8000 2
      48 1
      3 1 (m7bbco_00ba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_59 <|
  hr
private theorem m7bbco_00ba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00ba_pPos m7bbco_00ba_pNeg m7bbco_00ba_pPosCol m7bbco_00ba_pNegCol
      4108 4114 10845 10860 8000 2
      48 1
      203 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00ba_pPos m7bbco_00ba_pNeg m7bbco_00ba_pPosCol m7bbco_00ba_pNegCol
      4108 4114 10845 10860 8000 2
      48 1
      274 64 (m7bbco_00ba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_119 <|
  hr
private theorem m7bbco_00ba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00ba_pPos m7bbco_00ba_pNeg m7bbco_00ba_pPosCol m7bbco_00ba_pNegCol
      4108 4114 10845 10860 8000 2
      48 1
      501 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00ba_pPos m7bbco_00ba_pNeg m7bbco_00ba_pPosCol m7bbco_00ba_pNegCol
      4108 4114 10845 10860 8000 2
      48 1
      203 32 (m7bbco_00ba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_179 <|
  hr
private theorem m7bbco_00ba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00ba_pPos m7bbco_00ba_pNeg m7bbco_00ba_pPosCol m7bbco_00ba_pNegCol
      4108 4114 10845 10860 8000 2
      48 1
      501 32 m7bbco_00ba_od2_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00ba_od2_204 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbco_00ba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00ba_pPos m7bbco_00ba_pNeg m7bbco_00ba_pPosCol m7bbco_00ba_pNegCol
      4108 4114 10845 10860 8000 2
      48 1
      3 1 m7bbco_00ba_od2_boxes = true :=
  m7bbco_00ba_od2_ok_s0 <|
  m7bbco_00ba_od2_ok_s1 <|
  m7bbco_00ba_od2_ok_s2 <|
  m7bbco_00ba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
