/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiB00aCore

/-!
# Mixed Odd Chunk 2 for `[0.512,0.5135]x[1.36875,1.370625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7bbhb_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhb_00a_od2_0 :
    m7bbhb_00a_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_1 :
    m7bbhb_00a_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_2 :
    m7bbhb_00a_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_3 :
    m7bbhb_00a_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_4 :
    m7bbhb_00a_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_5 :
    m7bbhb_00a_odBoxOk 2
      ⟨54, 55, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_6 :
    m7bbhb_00a_odBoxOk 2
      ⟨55, 56, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_7 :
    m7bbhb_00a_odBoxOk 2
      ⟨112, 113, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_8 :
    m7bbhb_00a_odBoxOk 2
      ⟨113, 114, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_9 :
    m7bbhb_00a_odBoxOk 2
      ⟨228, 229, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_10 :
    m7bbhb_00a_odBoxOk 2
      ⟨229, 230, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_11 :
    m7bbhb_00a_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_12 :
    m7bbhb_00a_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_13 :
    m7bbhb_00a_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_14 :
    m7bbhb_00a_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_15 :
    m7bbhb_00a_odBoxOk 2
      ⟨234, 235, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_16 :
    m7bbhb_00a_odBoxOk 2
      ⟨235, 236, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_17 :
    m7bbhb_00a_odBoxOk 2
      ⟨236, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_18 :
    m7bbhb_00a_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_19 :
    m7bbhb_00a_odBoxOk 2
      ⟨238, 239, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_20 :
    m7bbhb_00a_odBoxOk 2
      ⟨239, 240, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_21 :
    m7bbhb_00a_odBoxOk 2
      ⟨240, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_22 :
    m7bbhb_00a_odBoxOk 2
      ⟨241, 242, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_23 :
    m7bbhb_00a_odBoxOk 2
      ⟨242, 243, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_24 :
    m7bbhb_00a_odBoxOk 2
      ⟨243, 244, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_25 :
    m7bbhb_00a_odBoxOk 2
      ⟨244, 245, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_26 :
    m7bbhb_00a_odBoxOk 2
      ⟨245, 246, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_27 :
    m7bbhb_00a_odBoxOk 2
      ⟨246, 247, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_28 :
    m7bbhb_00a_odBoxOk 2
      ⟨247, 248, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_29 :
    m7bbhb_00a_odBoxOk 2
      ⟨248, 249, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_30 :
    m7bbhb_00a_odBoxOk 2
      ⟨249, 250, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_31 :
    m7bbhb_00a_odBoxOk 2
      ⟨250, 251, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_32 :
    m7bbhb_00a_odBoxOk 2
      ⟨251, 252, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_33 :
    m7bbhb_00a_odBoxOk 2
      ⟨252, 253, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_34 :
    m7bbhb_00a_odBoxOk 2
      ⟨253, 254, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_35 :
    m7bbhb_00a_odBoxOk 2
      ⟨254, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_36 :
    m7bbhb_00a_odBoxOk 2
      ⟨255, 256, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_37 :
    m7bbhb_00a_odBoxOk 2
      ⟨256, 257, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_38 :
    m7bbhb_00a_odBoxOk 2
      ⟨257, 258, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_39 :
    m7bbhb_00a_odBoxOk 2
      ⟨258, 259, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_40 :
    m7bbhb_00a_odBoxOk 2
      ⟨259, 260, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_41 :
    m7bbhb_00a_odBoxOk 2
      ⟨260, 261, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_42 :
    m7bbhb_00a_odBoxOk 2
      ⟨261, 262, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_43 :
    m7bbhb_00a_odBoxOk 2
      ⟨262, 263, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_44 :
    m7bbhb_00a_odBoxOk 2
      ⟨263, 264, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_45 :
    m7bbhb_00a_odBoxOk 2
      ⟨264, 265, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_46 :
    m7bbhb_00a_odBoxOk 2
      ⟨265, 266, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_47 :
    m7bbhb_00a_odBoxOk 2
      ⟨266, 267, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_48 :
    m7bbhb_00a_odBoxOk 2
      ⟨267, 268, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_49 :
    m7bbhb_00a_odBoxOk 2
      ⟨268, 269, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_50 :
    m7bbhb_00a_odBoxOk 2
      ⟨269, 270, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_51 :
    m7bbhb_00a_odBoxOk 2
      ⟨270, 271, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_52 :
    m7bbhb_00a_odBoxOk 2
      ⟨271, 272, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_53 :
    m7bbhb_00a_odBoxOk 2
      ⟨136, 137, 32, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_54 :
    m7bbhb_00a_odBoxOk 2
      ⟨137, 138, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_55 :
    m7bbhb_00a_odBoxOk 2
      ⟨138, 139, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_56 :
    m7bbhb_00a_odBoxOk 2
      ⟨139, 140, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_57 :
    m7bbhb_00a_odBoxOk 2
      ⟨140, 141, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_58 :
    m7bbhb_00a_odBoxOk 2
      ⟨141, 142, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_59 :
    m7bbhb_00a_odBoxOk 2
      ⟨142, 143, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_60 :
    m7bbhb_00a_odBoxOk 2
      ⟨143, 144, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_61 :
    m7bbhb_00a_odBoxOk 2
      ⟨144, 145, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_62 :
    m7bbhb_00a_odBoxOk 2
      ⟨145, 146, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_63 :
    m7bbhb_00a_odBoxOk 2
      ⟨146, 147, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_64 :
    m7bbhb_00a_odBoxOk 2
      ⟨147, 148, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_65 :
    m7bbhb_00a_odBoxOk 2
      ⟨148, 149, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_66 :
    m7bbhb_00a_odBoxOk 2
      ⟨149, 150, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_67 :
    m7bbhb_00a_odBoxOk 2
      ⟨150, 151, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_68 :
    m7bbhb_00a_odBoxOk 2
      ⟨151, 152, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_69 :
    m7bbhb_00a_odBoxOk 2
      ⟨152, 153, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_70 :
    m7bbhb_00a_odBoxOk 2
      ⟨153, 154, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_71 :
    m7bbhb_00a_odBoxOk 2
      ⟨154, 155, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_72 :
    m7bbhb_00a_odBoxOk 2
      ⟨155, 156, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_73 :
    m7bbhb_00a_odBoxOk 2
      ⟨156, 157, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_74 :
    m7bbhb_00a_odBoxOk 2
      ⟨157, 158, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_75 :
    m7bbhb_00a_odBoxOk 2
      ⟨158, 159, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_76 :
    m7bbhb_00a_odBoxOk 2
      ⟨159, 161, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_77 :
    m7bbhb_00a_odBoxOk 2
      ⟨161, 163, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_78 :
    m7bbhb_00a_odBoxOk 2
      ⟨163, 165, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_79 :
    m7bbhb_00a_odBoxOk 2
      ⟨165, 167, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_80 :
    m7bbhb_00a_odBoxOk 2
      ⟨167, 169, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_81 :
    m7bbhb_00a_odBoxOk 2
      ⟨169, 171, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_82 :
    m7bbhb_00a_odBoxOk 2
      ⟨171, 173, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_83 :
    m7bbhb_00a_odBoxOk 2
      ⟨173, 175, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_84 :
    m7bbhb_00a_odBoxOk 2
      ⟨175, 177, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_85 :
    m7bbhb_00a_odBoxOk 2
      ⟨177, 179, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_86 :
    m7bbhb_00a_odBoxOk 2
      ⟨179, 181, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_87 :
    m7bbhb_00a_odBoxOk 2
      ⟨181, 183, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_88 :
    m7bbhb_00a_odBoxOk 2
      ⟨183, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_89 :
    m7bbhb_00a_odBoxOk 2
      ⟨185, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_90 :
    m7bbhb_00a_odBoxOk 2
      ⟨187, 189, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_91 :
    m7bbhb_00a_odBoxOk 2
      ⟨189, 191, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_92 :
    m7bbhb_00a_odBoxOk 2
      ⟨191, 193, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_93 :
    m7bbhb_00a_odBoxOk 2
      ⟨193, 195, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_94 :
    m7bbhb_00a_odBoxOk 2
      ⟨195, 197, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_95 :
    m7bbhb_00a_odBoxOk 2
      ⟨197, 199, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_96 :
    m7bbhb_00a_odBoxOk 2
      ⟨199, 203, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_97 :
    m7bbhb_00a_odBoxOk 2
      ⟨203, 207, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_98 :
    m7bbhb_00a_odBoxOk 2
      ⟨207, 211, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_99 :
    m7bbhb_00a_odBoxOk 2
      ⟨211, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_100 :
    m7bbhb_00a_odBoxOk 2
      ⟨215, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_101 :
    m7bbhb_00a_odBoxOk 2
      ⟨219, 223, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_102 :
    m7bbhb_00a_odBoxOk 2
      ⟨223, 227, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_103 :
    m7bbhb_00a_odBoxOk 2
      ⟨227, 231, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_104 :
    m7bbhb_00a_odBoxOk 2
      ⟨231, 235, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_105 :
    m7bbhb_00a_odBoxOk 2
      ⟨235, 239, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_106 :
    m7bbhb_00a_odBoxOk 2
      ⟨239, 243, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_107 :
    m7bbhb_00a_odBoxOk 2
      ⟨243, 247, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_108 :
    m7bbhb_00a_odBoxOk 2
      ⟨247, 251, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_109 :
    m7bbhb_00a_odBoxOk 2
      ⟨251, 255, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_110 :
    m7bbhb_00a_odBoxOk 2
      ⟨255, 259, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_111 :
    m7bbhb_00a_odBoxOk 2
      ⟨259, 263, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_112 :
    m7bbhb_00a_odBoxOk 2
      ⟨263, 267, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_113 :
    m7bbhb_00a_odBoxOk 2
      ⟨267, 271, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_114 :
    m7bbhb_00a_odBoxOk 2
      ⟨271, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_115 :
    m7bbhb_00a_odBoxOk 2
      ⟨275, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_116 :
    m7bbhb_00a_odBoxOk 2
      ⟨279, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_117 :
    m7bbhb_00a_odBoxOk 2
      ⟨283, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_118 :
    m7bbhb_00a_odBoxOk 2
      ⟨287, 291, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_119 :
    m7bbhb_00a_odBoxOk 2
      ⟨291, 295, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_120 :
    m7bbhb_00a_odBoxOk 2
      ⟨295, 303, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_121 :
    m7bbhb_00a_odBoxOk 2
      ⟨303, 311, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_122 :
    m7bbhb_00a_odBoxOk 2
      ⟨311, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_123 :
    m7bbhb_00a_odBoxOk 2
      ⟨319, 327, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_124 :
    m7bbhb_00a_odBoxOk 2
      ⟨327, 335, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_125 :
    m7bbhb_00a_odBoxOk 2
      ⟨335, 343, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_126 :
    m7bbhb_00a_odBoxOk 2
      ⟨343, 351, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_127 :
    m7bbhb_00a_odBoxOk 2
      ⟨351, 359, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_128 :
    m7bbhb_00a_odBoxOk 2
      ⟨359, 367, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_129 :
    m7bbhb_00a_odBoxOk 2
      ⟨367, 375, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_130 :
    m7bbhb_00a_odBoxOk 2
      ⟨375, 383, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_131 :
    m7bbhb_00a_odBoxOk 2
      ⟨383, 391, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_132 :
    m7bbhb_00a_odBoxOk 2
      ⟨391, 399, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_133 :
    m7bbhb_00a_odBoxOk 2
      ⟨399, 407, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_134 :
    m7bbhb_00a_odBoxOk 2
      ⟨407, 415, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_135 :
    m7bbhb_00a_odBoxOk 2
      ⟨415, 423, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_136 :
    m7bbhb_00a_odBoxOk 2
      ⟨423, 431, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_137 :
    m7bbhb_00a_odBoxOk 2
      ⟨431, 447, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_138 :
    m7bbhb_00a_odBoxOk 2
      ⟨447, 463, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_139 :
    m7bbhb_00a_odBoxOk 2
      ⟨463, 479, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_140 :
    m7bbhb_00a_odBoxOk 2
      ⟨479, 495, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_141 :
    m7bbhb_00a_odBoxOk 2
      ⟨495, 511, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_142 :
    m7bbhb_00a_odBoxOk 2
      ⟨511, 527, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_143 :
    m7bbhb_00a_odBoxOk 2
      ⟨527, 543, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_144 :
    m7bbhb_00a_odBoxOk 2
      ⟨543, 559, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_145 :
    m7bbhb_00a_odBoxOk 2
      ⟨559, 575, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_146 :
    m7bbhb_00a_odBoxOk 2
      ⟨575, 591, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_147 :
    m7bbhb_00a_odBoxOk 2
      ⟨591, 607, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_148 :
    m7bbhb_00a_odBoxOk 2
      ⟨607, 623, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_149 :
    m7bbhb_00a_odBoxOk 2
      ⟨623, 639, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_150 :
    m7bbhb_00a_odBoxOk 2
      ⟨639, 655, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_151 :
    m7bbhb_00a_odBoxOk 2
      ⟨655, 687, 32, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_152 :
    m7bbhb_00a_odBoxOk 2
      ⟨687, 719, 32, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_153 :
    m7bbhb_00a_odBoxOk 2
      ⟨719, 751, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_154 :
    m7bbhb_00a_odBoxOk 2
      ⟨751, 783, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_155 :
    m7bbhb_00a_odBoxOk 2
      ⟨783, 815, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_156 :
    m7bbhb_00a_odBoxOk 2
      ⟨815, 847, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_157 :
    m7bbhb_00a_odBoxOk 2
      ⟨847, 879, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_158 :
    m7bbhb_00a_odBoxOk 2
      ⟨879, 911, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_159 :
    m7bbhb_00a_odBoxOk 2
      ⟨911, 943, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_160 :
    m7bbhb_00a_odBoxOk 2
      ⟨943, 975, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_161 :
    m7bbhb_00a_odBoxOk 2
      ⟨975, 1007, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_162 :
    m7bbhb_00a_odBoxOk 2
      ⟨1007, 1039, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_163 :
    m7bbhb_00a_odBoxOk 2
      ⟨1039, 1071, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_164 :
    m7bbhb_00a_odBoxOk 2
      ⟨1071, 1103, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_165 :
    m7bbhb_00a_odBoxOk 2
      ⟨1103, 1167, 32, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_166 :
    m7bbhb_00a_odBoxOk 2
      ⟨1167, 1231, 32, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_167 :
    m7bbhb_00a_odBoxOk 2
      ⟨1231, 1295, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_168 :
    m7bbhb_00a_odBoxOk 2
      ⟨1295, 1359, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_169 :
    m7bbhb_00a_odBoxOk 2
      ⟨1359, 1423, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_170 :
    m7bbhb_00a_odBoxOk 2
      ⟨2846, 2959, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_171 :
    m7bbhb_00a_odBoxOk 2
      ⟨2959, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_00a_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_00a_pPos m7bbhb_00a_pNeg m7bbhb_00a_pPosCol m7bbhb_00a_pNegCol
      4096 4108 10950 10965 8000 2
      48 1
      143 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_00a_pPos m7bbhb_00a_pNeg m7bbhb_00a_pPosCol m7bbhb_00a_pNegCol
      4096 4108 10950 10965 8000 2
      48 1
      3 1 (m7bbhb_00a_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_59 <|
  hr
private theorem m7bbhb_00a_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_00a_pPos m7bbhb_00a_pNeg m7bbhb_00a_pPosCol m7bbhb_00a_pNegCol
      4096 4108 10950 10965 8000 2
      48 1
      295 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_00a_pPos m7bbhb_00a_pNeg m7bbhb_00a_pPosCol m7bbhb_00a_pNegCol
      4096 4108 10950 10965 8000 2
      48 1
      143 32 (m7bbhb_00a_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_119 <|
  hr
private theorem m7bbhb_00a_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_00a_pPos m7bbhb_00a_pNeg m7bbhb_00a_pPosCol m7bbhb_00a_pNegCol
      4096 4108 10950 10965 8000 2
      48 1
      295 32 m7bbhb_00a_od2_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_00a_od2_171 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbhb_00a_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_00a_pPos m7bbhb_00a_pNeg m7bbhb_00a_pPosCol m7bbhb_00a_pNegCol
      4096 4108 10950 10965 8000 2
      48 1
      3 1 m7bbhb_00a_od2_boxes = true :=
  m7bbhb_00a_od2_ok_s0 <|
  m7bbhb_00a_od2_ok_s1 <|
  m7bbhb_00a_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
