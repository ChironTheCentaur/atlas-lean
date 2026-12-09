/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo10bbaCore

/-!
# Mixed Odd Chunk 2 for `[0.51425,0.515]x[1.351875,1.352812]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7bblo_10bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_10bba_od2_0 :
    m7bblo_10bba_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_1 :
    m7bblo_10bba_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_2 :
    m7bblo_10bba_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_3 :
    m7bblo_10bba_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_4 :
    m7bblo_10bba_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_5 :
    m7bblo_10bba_odBoxOk 2
      ⟨54, 55, 16, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_6 :
    m7bblo_10bba_odBoxOk 2
      ⟨110, 111, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_7 :
    m7bblo_10bba_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_8 :
    m7bblo_10bba_odBoxOk 2
      ⟨224, 225, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_9 :
    m7bblo_10bba_odBoxOk 2
      ⟨225, 226, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_10 :
    m7bblo_10bba_odBoxOk 2
      ⟨226, 227, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_11 :
    m7bblo_10bba_odBoxOk 2
      ⟨227, 228, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_12 :
    m7bblo_10bba_odBoxOk 2
      ⟨228, 229, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_13 :
    m7bblo_10bba_odBoxOk 2
      ⟨229, 230, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_14 :
    m7bblo_10bba_odBoxOk 2
      ⟨230, 231, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_15 :
    m7bblo_10bba_odBoxOk 2
      ⟨231, 232, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_16 :
    m7bblo_10bba_odBoxOk 2
      ⟨232, 233, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_17 :
    m7bblo_10bba_odBoxOk 2
      ⟨233, 234, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_18 :
    m7bblo_10bba_odBoxOk 2
      ⟨234, 235, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_19 :
    m7bblo_10bba_odBoxOk 2
      ⟨235, 236, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_20 :
    m7bblo_10bba_odBoxOk 2
      ⟨236, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_21 :
    m7bblo_10bba_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_22 :
    m7bblo_10bba_odBoxOk 2
      ⟨238, 239, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_23 :
    m7bblo_10bba_odBoxOk 2
      ⟨239, 240, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_24 :
    m7bblo_10bba_odBoxOk 2
      ⟨240, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_25 :
    m7bblo_10bba_odBoxOk 2
      ⟨241, 242, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_26 :
    m7bblo_10bba_odBoxOk 2
      ⟨242, 243, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_27 :
    m7bblo_10bba_odBoxOk 2
      ⟨243, 244, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_28 :
    m7bblo_10bba_odBoxOk 2
      ⟨244, 245, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_29 :
    m7bblo_10bba_odBoxOk 2
      ⟨245, 246, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_30 :
    m7bblo_10bba_odBoxOk 2
      ⟨246, 247, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_31 :
    m7bblo_10bba_odBoxOk 2
      ⟨247, 248, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_32 :
    m7bblo_10bba_odBoxOk 2
      ⟨248, 249, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_33 :
    m7bblo_10bba_odBoxOk 2
      ⟨249, 250, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_34 :
    m7bblo_10bba_odBoxOk 2
      ⟨250, 251, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_35 :
    m7bblo_10bba_odBoxOk 2
      ⟨251, 252, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_36 :
    m7bblo_10bba_odBoxOk 2
      ⟨252, 253, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_37 :
    m7bblo_10bba_odBoxOk 2
      ⟨253, 254, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_38 :
    m7bblo_10bba_odBoxOk 2
      ⟨254, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_39 :
    m7bblo_10bba_odBoxOk 2
      ⟨255, 256, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_40 :
    m7bblo_10bba_odBoxOk 2
      ⟨256, 257, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_41 :
    m7bblo_10bba_odBoxOk 2
      ⟨257, 258, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_42 :
    m7bblo_10bba_odBoxOk 2
      ⟨258, 259, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_43 :
    m7bblo_10bba_odBoxOk 2
      ⟨259, 260, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_44 :
    m7bblo_10bba_odBoxOk 2
      ⟨260, 261, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_45 :
    m7bblo_10bba_odBoxOk 2
      ⟨261, 262, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_46 :
    m7bblo_10bba_odBoxOk 2
      ⟨262, 263, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_47 :
    m7bblo_10bba_odBoxOk 2
      ⟨263, 264, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_48 :
    m7bblo_10bba_odBoxOk 2
      ⟨264, 265, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_49 :
    m7bblo_10bba_odBoxOk 2
      ⟨265, 266, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_50 :
    m7bblo_10bba_odBoxOk 2
      ⟨266, 267, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_51 :
    m7bblo_10bba_odBoxOk 2
      ⟨267, 268, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_52 :
    m7bblo_10bba_odBoxOk 2
      ⟨268, 269, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_53 :
    m7bblo_10bba_odBoxOk 2
      ⟨269, 270, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_54 :
    m7bblo_10bba_odBoxOk 2
      ⟨270, 271, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_55 :
    m7bblo_10bba_odBoxOk 2
      ⟨271, 272, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_56 :
    m7bblo_10bba_odBoxOk 2
      ⟨272, 273, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_57 :
    m7bblo_10bba_odBoxOk 2
      ⟨273, 274, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_58 :
    m7bblo_10bba_odBoxOk 2
      ⟨274, 275, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_59 :
    m7bblo_10bba_odBoxOk 2
      ⟨275, 276, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_60 :
    m7bblo_10bba_odBoxOk 2
      ⟨276, 277, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_61 :
    m7bblo_10bba_odBoxOk 2
      ⟨277, 278, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_62 :
    m7bblo_10bba_odBoxOk 2
      ⟨278, 279, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_63 :
    m7bblo_10bba_odBoxOk 2
      ⟨279, 280, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_64 :
    m7bblo_10bba_odBoxOk 2
      ⟨280, 281, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_65 :
    m7bblo_10bba_odBoxOk 2
      ⟨281, 282, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_66 :
    m7bblo_10bba_odBoxOk 2
      ⟨282, 283, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_67 :
    m7bblo_10bba_odBoxOk 2
      ⟨283, 284, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_68 :
    m7bblo_10bba_odBoxOk 2
      ⟨284, 285, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_69 :
    m7bblo_10bba_odBoxOk 2
      ⟨285, 286, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_70 :
    m7bblo_10bba_odBoxOk 2
      ⟨286, 287, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_71 :
    m7bblo_10bba_odBoxOk 2
      ⟨287, 288, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_72 :
    m7bblo_10bba_odBoxOk 2
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_73 :
    m7bblo_10bba_odBoxOk 2
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_74 :
    m7bblo_10bba_odBoxOk 2
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_75 :
    m7bblo_10bba_odBoxOk 2
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_76 :
    m7bblo_10bba_odBoxOk 2
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_77 :
    m7bblo_10bba_odBoxOk 2
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_78 :
    m7bblo_10bba_odBoxOk 2
      ⟨147, 148, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_79 :
    m7bblo_10bba_odBoxOk 2
      ⟨148, 149, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_80 :
    m7bblo_10bba_odBoxOk 2
      ⟨149, 150, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_81 :
    m7bblo_10bba_odBoxOk 2
      ⟨150, 151, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_82 :
    m7bblo_10bba_odBoxOk 2
      ⟨151, 152, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_83 :
    m7bblo_10bba_odBoxOk 2
      ⟨152, 153, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_84 :
    m7bblo_10bba_odBoxOk 2
      ⟨153, 154, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_85 :
    m7bblo_10bba_odBoxOk 2
      ⟨154, 155, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_86 :
    m7bblo_10bba_odBoxOk 2
      ⟨155, 156, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_87 :
    m7bblo_10bba_odBoxOk 2
      ⟨156, 157, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_88 :
    m7bblo_10bba_odBoxOk 2
      ⟨157, 158, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_89 :
    m7bblo_10bba_odBoxOk 2
      ⟨158, 159, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_90 :
    m7bblo_10bba_odBoxOk 2
      ⟨159, 160, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_91 :
    m7bblo_10bba_odBoxOk 2
      ⟨160, 161, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_92 :
    m7bblo_10bba_odBoxOk 2
      ⟨161, 162, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_93 :
    m7bblo_10bba_odBoxOk 2
      ⟨81, 82, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_94 :
    m7bblo_10bba_odBoxOk 2
      ⟨82, 83, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_95 :
    m7bblo_10bba_odBoxOk 2
      ⟨83, 84, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_96 :
    m7bblo_10bba_odBoxOk 2
      ⟨84, 85, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_97 :
    m7bblo_10bba_odBoxOk 2
      ⟨85, 86, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_98 :
    m7bblo_10bba_odBoxOk 2
      ⟨86, 87, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_99 :
    m7bblo_10bba_odBoxOk 2
      ⟨87, 88, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_100 :
    m7bblo_10bba_odBoxOk 2
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_101 :
    m7bblo_10bba_odBoxOk 2
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_102 :
    m7bblo_10bba_odBoxOk 2
      ⟨90, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_103 :
    m7bblo_10bba_odBoxOk 2
      ⟨91, 92, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_104 :
    m7bblo_10bba_odBoxOk 2
      ⟨92, 93, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_105 :
    m7bblo_10bba_odBoxOk 2
      ⟨93, 94, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_106 :
    m7bblo_10bba_odBoxOk 2
      ⟨94, 95, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_107 :
    m7bblo_10bba_odBoxOk 2
      ⟨95, 96, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_108 :
    m7bblo_10bba_odBoxOk 2
      ⟨96, 97, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_109 :
    m7bblo_10bba_odBoxOk 2
      ⟨97, 98, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_110 :
    m7bblo_10bba_odBoxOk 2
      ⟨98, 99, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_111 :
    m7bblo_10bba_odBoxOk 2
      ⟨99, 100, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_112 :
    m7bblo_10bba_odBoxOk 2
      ⟨100, 101, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_113 :
    m7bblo_10bba_odBoxOk 2
      ⟨101, 102, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_114 :
    m7bblo_10bba_odBoxOk 2
      ⟨102, 103, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_115 :
    m7bblo_10bba_odBoxOk 2
      ⟨103, 104, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_116 :
    m7bblo_10bba_odBoxOk 2
      ⟨104, 105, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_117 :
    m7bblo_10bba_odBoxOk 2
      ⟨105, 106, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_118 :
    m7bblo_10bba_odBoxOk 2
      ⟨106, 107, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_119 :
    m7bblo_10bba_odBoxOk 2
      ⟨107, 108, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_120 :
    m7bblo_10bba_odBoxOk 2
      ⟨54, 55, 8, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_121 :
    m7bblo_10bba_odBoxOk 2
      ⟨55, 56, 8, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_122 :
    m7bblo_10bba_odBoxOk 2
      ⟨56, 57, 8, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_123 :
    m7bblo_10bba_odBoxOk 2
      ⟨57, 58, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_124 :
    m7bblo_10bba_odBoxOk 2
      ⟨58, 59, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_125 :
    m7bblo_10bba_odBoxOk 2
      ⟨59, 60, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_126 :
    m7bblo_10bba_odBoxOk 2
      ⟨60, 61, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_127 :
    m7bblo_10bba_odBoxOk 2
      ⟨61, 62, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_128 :
    m7bblo_10bba_odBoxOk 2
      ⟨62, 63, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_129 :
    m7bblo_10bba_odBoxOk 2
      ⟨63, 64, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_130 :
    m7bblo_10bba_odBoxOk 2
      ⟨64, 65, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_131 :
    m7bblo_10bba_odBoxOk 2
      ⟨65, 66, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_132 :
    m7bblo_10bba_odBoxOk 2
      ⟨66, 67, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_133 :
    m7bblo_10bba_odBoxOk 2
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_134 :
    m7bblo_10bba_odBoxOk 2
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_135 :
    m7bblo_10bba_odBoxOk 2
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_136 :
    m7bblo_10bba_odBoxOk 2
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_137 :
    m7bblo_10bba_odBoxOk 2
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_138 :
    m7bblo_10bba_odBoxOk 2
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_139 :
    m7bblo_10bba_odBoxOk 2
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_140 :
    m7bblo_10bba_odBoxOk 2
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_141 :
    m7bblo_10bba_odBoxOk 2
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_142 :
    m7bblo_10bba_odBoxOk 2
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_143 :
    m7bblo_10bba_odBoxOk 2
      ⟨77, 78, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_144 :
    m7bblo_10bba_odBoxOk 2
      ⟨78, 79, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_145 :
    m7bblo_10bba_odBoxOk 2
      ⟨79, 80, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_146 :
    m7bblo_10bba_odBoxOk 2
      ⟨80, 81, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_147 :
    m7bblo_10bba_odBoxOk 2
      ⟨81, 83, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_148 :
    m7bblo_10bba_odBoxOk 2
      ⟨83, 85, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_149 :
    m7bblo_10bba_odBoxOk 2
      ⟨85, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_150 :
    m7bblo_10bba_odBoxOk 2
      ⟨87, 89, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_151 :
    m7bblo_10bba_odBoxOk 2
      ⟨89, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_152 :
    m7bblo_10bba_odBoxOk 2
      ⟨91, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_153 :
    m7bblo_10bba_odBoxOk 2
      ⟨93, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_154 :
    m7bblo_10bba_odBoxOk 2
      ⟨95, 97, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_155 :
    m7bblo_10bba_odBoxOk 2
      ⟨97, 99, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_156 :
    m7bblo_10bba_odBoxOk 2
      ⟨99, 101, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_157 :
    m7bblo_10bba_odBoxOk 2
      ⟨101, 103, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_158 :
    m7bblo_10bba_odBoxOk 2
      ⟨103, 105, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_159 :
    m7bblo_10bba_odBoxOk 2
      ⟨105, 107, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_160 :
    m7bblo_10bba_odBoxOk 2
      ⟨107, 109, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_161 :
    m7bblo_10bba_odBoxOk 2
      ⟨109, 113, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_162 :
    m7bblo_10bba_odBoxOk 2
      ⟨113, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_163 :
    m7bblo_10bba_odBoxOk 2
      ⟨117, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_164 :
    m7bblo_10bba_odBoxOk 2
      ⟨121, 125, 8, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_165 :
    m7bblo_10bba_odBoxOk 2
      ⟨125, 129, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_166 :
    m7bblo_10bba_odBoxOk 2
      ⟨129, 133, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_167 :
    m7bblo_10bba_odBoxOk 2
      ⟨133, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_168 :
    m7bblo_10bba_odBoxOk 2
      ⟨137, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_169 :
    m7bblo_10bba_odBoxOk 2
      ⟨141, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_170 :
    m7bblo_10bba_odBoxOk 2
      ⟨145, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_171 :
    m7bblo_10bba_odBoxOk 2
      ⟨149, 153, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_172 :
    m7bblo_10bba_odBoxOk 2
      ⟨153, 157, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_173 :
    m7bblo_10bba_odBoxOk 2
      ⟨157, 165, 8, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_174 :
    m7bblo_10bba_odBoxOk 2
      ⟨165, 173, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_175 :
    m7bblo_10bba_odBoxOk 2
      ⟨173, 181, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_176 :
    m7bblo_10bba_odBoxOk 2
      ⟨181, 189, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_177 :
    m7bblo_10bba_odBoxOk 2
      ⟨189, 197, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_178 :
    m7bblo_10bba_odBoxOk 2
      ⟨197, 205, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_179 :
    m7bblo_10bba_odBoxOk 2
      ⟨205, 213, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_180 :
    m7bblo_10bba_odBoxOk 2
      ⟨213, 221, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_181 :
    m7bblo_10bba_odBoxOk 2
      ⟨221, 229, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_182 :
    m7bblo_10bba_odBoxOk 2
      ⟨229, 237, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_183 :
    m7bblo_10bba_odBoxOk 2
      ⟨237, 245, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_184 :
    m7bblo_10bba_odBoxOk 2
      ⟨245, 253, 8, 18, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_185 :
    m7bblo_10bba_odBoxOk 2
      ⟨253, 269, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_186 :
    m7bblo_10bba_odBoxOk 2
      ⟨269, 285, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_187 :
    m7bblo_10bba_odBoxOk 2
      ⟨285, 301, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_188 :
    m7bblo_10bba_odBoxOk 2
      ⟨301, 317, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_189 :
    m7bblo_10bba_odBoxOk 2
      ⟨317, 333, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_190 :
    m7bblo_10bba_odBoxOk 2
      ⟨333, 349, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_191 :
    m7bblo_10bba_odBoxOk 2
      ⟨349, 365, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_192 :
    m7bblo_10bba_odBoxOk 2
      ⟨365, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bblo_10bba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_pPos m7bblo_10bba_pNeg m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 2
      48 1
      276 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_pPos m7bblo_10bba_pNeg m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 2
      48 1
      3 1 (m7bblo_10bba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_59 <|
  hr
private theorem m7bblo_10bba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_pPos m7bblo_10bba_pNeg m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 2
      48 1
      108 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_pPos m7bblo_10bba_pNeg m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 2
      48 1
      276 64 (m7bblo_10bba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_119 <|
  hr
private theorem m7bblo_10bba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_pPos m7bblo_10bba_pNeg m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 2
      48 1
      213 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_pPos m7bblo_10bba_pNeg m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 2
      48 1
      108 16 (m7bblo_10bba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_179 <|
  hr
private theorem m7bblo_10bba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_pPos m7bblo_10bba_pNeg m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 2
      48 1
      213 8 m7bblo_10bba_od2_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bblo_10bba_od2_192 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bblo_10bba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10bba_pPos m7bblo_10bba_pNeg m7bblo_10bba_pPosCol m7bblo_10bba_pNegCol
      8228 8240 21630 21645 16000 2
      48 1
      3 1 m7bblo_10bba_od2_boxes = true :=
  m7bblo_10bba_od2_ok_s0 <|
  m7bblo_10bba_od2_ok_s1 <|
  m7bblo_10bba_od2_ok_s2 <|
  m7bblo_10bba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
