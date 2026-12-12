/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9B5SL05Core

/-!
# Mixed Odd Chunk 2 for `[0.51675,0.517]x[1.378203,1.378906]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9b5sl_05` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9b5sl_05_od2_0 :
    m9b5sl_05_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_1 :
    m9b5sl_05_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_2 :
    m9b5sl_05_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_3 :
    m9b5sl_05_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_4 :
    m9b5sl_05_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_5 :
    m9b5sl_05_odBoxOk 2
      ⟨54, 55, 16, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_6 :
    m9b5sl_05_odBoxOk 2
      ⟨110, 111, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_7 :
    m9b5sl_05_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_8 :
    m9b5sl_05_odBoxOk 2
      ⟨224, 225, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_9 :
    m9b5sl_05_odBoxOk 2
      ⟨225, 226, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_10 :
    m9b5sl_05_odBoxOk 2
      ⟨226, 227, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_11 :
    m9b5sl_05_odBoxOk 2
      ⟨227, 228, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_12 :
    m9b5sl_05_odBoxOk 2
      ⟨228, 229, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_13 :
    m9b5sl_05_odBoxOk 2
      ⟨229, 230, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_14 :
    m9b5sl_05_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_15 :
    m9b5sl_05_odBoxOk 2
      ⟨231, 232, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_16 :
    m9b5sl_05_odBoxOk 2
      ⟨232, 233, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_17 :
    m9b5sl_05_odBoxOk 2
      ⟨233, 234, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_18 :
    m9b5sl_05_odBoxOk 2
      ⟨234, 235, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_19 :
    m9b5sl_05_odBoxOk 2
      ⟨235, 236, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_20 :
    m9b5sl_05_odBoxOk 2
      ⟨236, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_21 :
    m9b5sl_05_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_22 :
    m9b5sl_05_odBoxOk 2
      ⟨238, 239, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_23 :
    m9b5sl_05_odBoxOk 2
      ⟨239, 240, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_24 :
    m9b5sl_05_odBoxOk 2
      ⟨240, 241, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_25 :
    m9b5sl_05_odBoxOk 2
      ⟨241, 242, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_26 :
    m9b5sl_05_odBoxOk 2
      ⟨242, 243, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_27 :
    m9b5sl_05_odBoxOk 2
      ⟨243, 244, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_28 :
    m9b5sl_05_odBoxOk 2
      ⟨244, 245, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_29 :
    m9b5sl_05_odBoxOk 2
      ⟨245, 246, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_30 :
    m9b5sl_05_odBoxOk 2
      ⟨246, 247, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_31 :
    m9b5sl_05_odBoxOk 2
      ⟨247, 248, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_32 :
    m9b5sl_05_odBoxOk 2
      ⟨248, 249, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_33 :
    m9b5sl_05_odBoxOk 2
      ⟨249, 250, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_34 :
    m9b5sl_05_odBoxOk 2
      ⟨250, 251, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_35 :
    m9b5sl_05_odBoxOk 2
      ⟨251, 252, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_36 :
    m9b5sl_05_odBoxOk 2
      ⟨252, 253, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_37 :
    m9b5sl_05_odBoxOk 2
      ⟨253, 254, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_38 :
    m9b5sl_05_odBoxOk 2
      ⟨254, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_39 :
    m9b5sl_05_odBoxOk 2
      ⟨255, 256, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_40 :
    m9b5sl_05_odBoxOk 2
      ⟨256, 257, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_41 :
    m9b5sl_05_odBoxOk 2
      ⟨257, 258, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_42 :
    m9b5sl_05_odBoxOk 2
      ⟨258, 259, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_43 :
    m9b5sl_05_odBoxOk 2
      ⟨259, 260, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_44 :
    m9b5sl_05_odBoxOk 2
      ⟨260, 261, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_45 :
    m9b5sl_05_odBoxOk 2
      ⟨261, 262, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_46 :
    m9b5sl_05_odBoxOk 2
      ⟨262, 263, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_47 :
    m9b5sl_05_odBoxOk 2
      ⟨263, 264, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_48 :
    m9b5sl_05_odBoxOk 2
      ⟨264, 265, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_49 :
    m9b5sl_05_odBoxOk 2
      ⟨265, 266, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_50 :
    m9b5sl_05_odBoxOk 2
      ⟨266, 267, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_51 :
    m9b5sl_05_odBoxOk 2
      ⟨267, 268, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_52 :
    m9b5sl_05_odBoxOk 2
      ⟨268, 269, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_53 :
    m9b5sl_05_odBoxOk 2
      ⟨269, 270, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_54 :
    m9b5sl_05_odBoxOk 2
      ⟨270, 271, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_55 :
    m9b5sl_05_odBoxOk 2
      ⟨271, 272, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_56 :
    m9b5sl_05_odBoxOk 2
      ⟨272, 273, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_57 :
    m9b5sl_05_odBoxOk 2
      ⟨273, 274, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_58 :
    m9b5sl_05_odBoxOk 2
      ⟨274, 275, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_59 :
    m9b5sl_05_odBoxOk 2
      ⟨275, 276, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_60 :
    m9b5sl_05_odBoxOk 2
      ⟨276, 277, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_61 :
    m9b5sl_05_odBoxOk 2
      ⟨277, 278, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_62 :
    m9b5sl_05_odBoxOk 2
      ⟨278, 279, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_63 :
    m9b5sl_05_odBoxOk 2
      ⟨279, 280, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_64 :
    m9b5sl_05_odBoxOk 2
      ⟨280, 281, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_65 :
    m9b5sl_05_odBoxOk 2
      ⟨281, 282, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_66 :
    m9b5sl_05_odBoxOk 2
      ⟨282, 283, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_67 :
    m9b5sl_05_odBoxOk 2
      ⟨283, 284, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_68 :
    m9b5sl_05_odBoxOk 2
      ⟨284, 285, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_69 :
    m9b5sl_05_odBoxOk 2
      ⟨285, 286, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_70 :
    m9b5sl_05_odBoxOk 2
      ⟨286, 287, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_71 :
    m9b5sl_05_odBoxOk 2
      ⟨287, 288, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_72 :
    m9b5sl_05_odBoxOk 2
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_73 :
    m9b5sl_05_odBoxOk 2
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_74 :
    m9b5sl_05_odBoxOk 2
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_75 :
    m9b5sl_05_odBoxOk 2
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_76 :
    m9b5sl_05_odBoxOk 2
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_77 :
    m9b5sl_05_odBoxOk 2
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_78 :
    m9b5sl_05_odBoxOk 2
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_79 :
    m9b5sl_05_odBoxOk 2
      ⟨295, 296, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_80 :
    m9b5sl_05_odBoxOk 2
      ⟨296, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_81 :
    m9b5sl_05_odBoxOk 2
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_82 :
    m9b5sl_05_odBoxOk 2
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_83 :
    m9b5sl_05_odBoxOk 2
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_84 :
    m9b5sl_05_odBoxOk 2
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_85 :
    m9b5sl_05_odBoxOk 2
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_86 :
    m9b5sl_05_odBoxOk 2
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_87 :
    m9b5sl_05_odBoxOk 2
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_88 :
    m9b5sl_05_odBoxOk 2
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_89 :
    m9b5sl_05_odBoxOk 2
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_90 :
    m9b5sl_05_odBoxOk 2
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_91 :
    m9b5sl_05_odBoxOk 2
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_92 :
    m9b5sl_05_odBoxOk 2
      ⟨308, 309, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_93 :
    m9b5sl_05_odBoxOk 2
      ⟨309, 310, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_94 :
    m9b5sl_05_odBoxOk 2
      ⟨310, 311, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_95 :
    m9b5sl_05_odBoxOk 2
      ⟨311, 312, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_96 :
    m9b5sl_05_odBoxOk 2
      ⟨156, 157, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_97 :
    m9b5sl_05_odBoxOk 2
      ⟨157, 158, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_98 :
    m9b5sl_05_odBoxOk 2
      ⟨158, 159, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_99 :
    m9b5sl_05_odBoxOk 2
      ⟨159, 160, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_100 :
    m9b5sl_05_odBoxOk 2
      ⟨160, 161, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_101 :
    m9b5sl_05_odBoxOk 2
      ⟨161, 162, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_102 :
    m9b5sl_05_odBoxOk 2
      ⟨162, 163, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_103 :
    m9b5sl_05_odBoxOk 2
      ⟨163, 164, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_104 :
    m9b5sl_05_odBoxOk 2
      ⟨164, 165, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_105 :
    m9b5sl_05_odBoxOk 2
      ⟨165, 166, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_106 :
    m9b5sl_05_odBoxOk 2
      ⟨166, 167, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_107 :
    m9b5sl_05_odBoxOk 2
      ⟨167, 168, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_108 :
    m9b5sl_05_odBoxOk 2
      ⟨168, 169, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_109 :
    m9b5sl_05_odBoxOk 2
      ⟨169, 170, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_110 :
    m9b5sl_05_odBoxOk 2
      ⟨170, 171, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_111 :
    m9b5sl_05_odBoxOk 2
      ⟨171, 172, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_112 :
    m9b5sl_05_odBoxOk 2
      ⟨172, 173, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_113 :
    m9b5sl_05_odBoxOk 2
      ⟨173, 174, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_114 :
    m9b5sl_05_odBoxOk 2
      ⟨174, 175, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_115 :
    m9b5sl_05_odBoxOk 2
      ⟨175, 176, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_116 :
    m9b5sl_05_odBoxOk 2
      ⟨176, 177, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_117 :
    m9b5sl_05_odBoxOk 2
      ⟨177, 178, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_118 :
    m9b5sl_05_odBoxOk 2
      ⟨178, 179, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_119 :
    m9b5sl_05_odBoxOk 2
      ⟨179, 180, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_120 :
    m9b5sl_05_odBoxOk 2
      ⟨180, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_121 :
    m9b5sl_05_odBoxOk 2
      ⟨181, 182, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_122 :
    m9b5sl_05_odBoxOk 2
      ⟨182, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_123 :
    m9b5sl_05_odBoxOk 2
      ⟨183, 184, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_124 :
    m9b5sl_05_odBoxOk 2
      ⟨184, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_125 :
    m9b5sl_05_odBoxOk 2
      ⟨185, 186, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_126 :
    m9b5sl_05_odBoxOk 2
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_127 :
    m9b5sl_05_odBoxOk 2
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_128 :
    m9b5sl_05_odBoxOk 2
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_129 :
    m9b5sl_05_odBoxOk 2
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_130 :
    m9b5sl_05_odBoxOk 2
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_131 :
    m9b5sl_05_odBoxOk 2
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_132 :
    m9b5sl_05_odBoxOk 2
      ⟨192, 193, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_133 :
    m9b5sl_05_odBoxOk 2
      ⟨193, 194, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_134 :
    m9b5sl_05_odBoxOk 2
      ⟨194, 195, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_135 :
    m9b5sl_05_odBoxOk 2
      ⟨195, 196, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_136 :
    m9b5sl_05_odBoxOk 2
      ⟨196, 197, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_137 :
    m9b5sl_05_odBoxOk 2
      ⟨197, 198, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_138 :
    m9b5sl_05_odBoxOk 2
      ⟨198, 199, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_139 :
    m9b5sl_05_odBoxOk 2
      ⟨199, 200, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_140 :
    m9b5sl_05_odBoxOk 2
      ⟨200, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_141 :
    m9b5sl_05_odBoxOk 2
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_142 :
    m9b5sl_05_odBoxOk 2
      ⟨202, 203, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_143 :
    m9b5sl_05_odBoxOk 2
      ⟨203, 204, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_144 :
    m9b5sl_05_odBoxOk 2
      ⟨204, 205, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_145 :
    m9b5sl_05_odBoxOk 2
      ⟨205, 206, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_146 :
    m9b5sl_05_odBoxOk 2
      ⟨206, 207, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_147 :
    m9b5sl_05_odBoxOk 2
      ⟨207, 208, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_148 :
    m9b5sl_05_odBoxOk 2
      ⟨208, 209, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_149 :
    m9b5sl_05_odBoxOk 2
      ⟨209, 210, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_150 :
    m9b5sl_05_odBoxOk 2
      ⟨210, 211, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_151 :
    m9b5sl_05_odBoxOk 2
      ⟨211, 212, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_152 :
    m9b5sl_05_odBoxOk 2
      ⟨212, 213, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_153 :
    m9b5sl_05_odBoxOk 2
      ⟨213, 214, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_154 :
    m9b5sl_05_odBoxOk 2
      ⟨214, 215, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_155 :
    m9b5sl_05_odBoxOk 2
      ⟨215, 216, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_156 :
    m9b5sl_05_odBoxOk 2
      ⟨216, 217, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_157 :
    m9b5sl_05_odBoxOk 2
      ⟨217, 218, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_158 :
    m9b5sl_05_odBoxOk 2
      ⟨218, 219, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_159 :
    m9b5sl_05_odBoxOk 2
      ⟨219, 220, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_160 :
    m9b5sl_05_odBoxOk 2
      ⟨220, 221, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_161 :
    m9b5sl_05_odBoxOk 2
      ⟨221, 222, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_162 :
    m9b5sl_05_odBoxOk 2
      ⟨222, 223, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_163 :
    m9b5sl_05_odBoxOk 2
      ⟨223, 224, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_164 :
    m9b5sl_05_odBoxOk 2
      ⟨224, 225, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_165 :
    m9b5sl_05_odBoxOk 2
      ⟨225, 226, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_166 :
    m9b5sl_05_odBoxOk 2
      ⟨226, 227, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_167 :
    m9b5sl_05_odBoxOk 2
      ⟨227, 228, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_168 :
    m9b5sl_05_odBoxOk 2
      ⟨228, 229, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_169 :
    m9b5sl_05_odBoxOk 2
      ⟨229, 230, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_170 :
    m9b5sl_05_odBoxOk 2
      ⟨230, 231, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_171 :
    m9b5sl_05_odBoxOk 2
      ⟨231, 232, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_172 :
    m9b5sl_05_odBoxOk 2
      ⟨232, 233, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_173 :
    m9b5sl_05_odBoxOk 2
      ⟨233, 234, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_174 :
    m9b5sl_05_odBoxOk 2
      ⟨117, 118, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_175 :
    m9b5sl_05_odBoxOk 2
      ⟨118, 119, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_176 :
    m9b5sl_05_odBoxOk 2
      ⟨119, 120, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_177 :
    m9b5sl_05_odBoxOk 2
      ⟨120, 121, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_178 :
    m9b5sl_05_odBoxOk 2
      ⟨121, 122, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_179 :
    m9b5sl_05_odBoxOk 2
      ⟨122, 123, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_180 :
    m9b5sl_05_odBoxOk 2
      ⟨123, 124, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_181 :
    m9b5sl_05_odBoxOk 2
      ⟨124, 125, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_182 :
    m9b5sl_05_odBoxOk 2
      ⟨125, 126, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_183 :
    m9b5sl_05_odBoxOk 2
      ⟨126, 127, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_184 :
    m9b5sl_05_odBoxOk 2
      ⟨127, 128, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_185 :
    m9b5sl_05_odBoxOk 2
      ⟨128, 129, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_186 :
    m9b5sl_05_odBoxOk 2
      ⟨129, 130, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_187 :
    m9b5sl_05_odBoxOk 2
      ⟨130, 131, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_188 :
    m9b5sl_05_odBoxOk 2
      ⟨131, 132, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_189 :
    m9b5sl_05_odBoxOk 2
      ⟨132, 133, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_190 :
    m9b5sl_05_odBoxOk 2
      ⟨133, 135, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_191 :
    m9b5sl_05_odBoxOk 2
      ⟨135, 137, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_192 :
    m9b5sl_05_odBoxOk 2
      ⟨137, 139, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_193 :
    m9b5sl_05_odBoxOk 2
      ⟨139, 141, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_194 :
    m9b5sl_05_odBoxOk 2
      ⟨141, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_195 :
    m9b5sl_05_odBoxOk 2
      ⟨143, 145, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_196 :
    m9b5sl_05_odBoxOk 2
      ⟨145, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_197 :
    m9b5sl_05_odBoxOk 2
      ⟨147, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_198 :
    m9b5sl_05_odBoxOk 2
      ⟨149, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_199 :
    m9b5sl_05_odBoxOk 2
      ⟨151, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_200 :
    m9b5sl_05_odBoxOk 2
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_201 :
    m9b5sl_05_odBoxOk 2
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_202 :
    m9b5sl_05_odBoxOk 2
      ⟨157, 159, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_203 :
    m9b5sl_05_odBoxOk 2
      ⟨159, 161, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_204 :
    m9b5sl_05_odBoxOk 2
      ⟨161, 163, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_205 :
    m9b5sl_05_odBoxOk 2
      ⟨163, 165, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_206 :
    m9b5sl_05_odBoxOk 2
      ⟨165, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_207 :
    m9b5sl_05_odBoxOk 2
      ⟨169, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_208 :
    m9b5sl_05_odBoxOk 2
      ⟨173, 177, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_209 :
    m9b5sl_05_odBoxOk 2
      ⟨177, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_210 :
    m9b5sl_05_odBoxOk 2
      ⟨181, 185, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_211 :
    m9b5sl_05_odBoxOk 2
      ⟨185, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_212 :
    m9b5sl_05_odBoxOk 2
      ⟨189, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_213 :
    m9b5sl_05_odBoxOk 2
      ⟨193, 197, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_214 :
    m9b5sl_05_odBoxOk 2
      ⟨197, 201, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_215 :
    m9b5sl_05_odBoxOk 2
      ⟨201, 205, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_216 :
    m9b5sl_05_odBoxOk 2
      ⟨205, 209, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_217 :
    m9b5sl_05_odBoxOk 2
      ⟨209, 213, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_218 :
    m9b5sl_05_odBoxOk 2
      ⟨213, 217, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_219 :
    m9b5sl_05_odBoxOk 2
      ⟨217, 221, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_220 :
    m9b5sl_05_odBoxOk 2
      ⟨221, 225, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_221 :
    m9b5sl_05_odBoxOk 2
      ⟨225, 229, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_222 :
    m9b5sl_05_odBoxOk 2
      ⟨229, 233, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_223 :
    m9b5sl_05_odBoxOk 2
      ⟨233, 241, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_224 :
    m9b5sl_05_odBoxOk 2
      ⟨241, 249, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_225 :
    m9b5sl_05_odBoxOk 2
      ⟨249, 257, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_226 :
    m9b5sl_05_odBoxOk 2
      ⟨257, 265, 16, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_227 :
    m9b5sl_05_odBoxOk 2
      ⟨265, 273, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_228 :
    m9b5sl_05_odBoxOk 2
      ⟨273, 281, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_229 :
    m9b5sl_05_odBoxOk 2
      ⟨281, 289, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_230 :
    m9b5sl_05_odBoxOk 2
      ⟨289, 297, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_231 :
    m9b5sl_05_odBoxOk 2
      ⟨297, 305, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_232 :
    m9b5sl_05_odBoxOk 2
      ⟨305, 313, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_233 :
    m9b5sl_05_odBoxOk 2
      ⟨313, 321, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_234 :
    m9b5sl_05_odBoxOk 2
      ⟨321, 329, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_235 :
    m9b5sl_05_odBoxOk 2
      ⟨329, 337, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_236 :
    m9b5sl_05_odBoxOk 2
      ⟨337, 345, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_237 :
    m9b5sl_05_odBoxOk 2
      ⟨345, 353, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_238 :
    m9b5sl_05_odBoxOk 2
      ⟨353, 361, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_239 :
    m9b5sl_05_odBoxOk 2
      ⟨361, 377, 16, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_240 :
    m9b5sl_05_odBoxOk 2
      ⟨377, 393, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_241 :
    m9b5sl_05_odBoxOk 2
      ⟨393, 409, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_242 :
    m9b5sl_05_odBoxOk 2
      ⟨409, 425, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_243 :
    m9b5sl_05_odBoxOk 2
      ⟨425, 441, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_244 :
    m9b5sl_05_odBoxOk 2
      ⟨441, 457, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_245 :
    m9b5sl_05_odBoxOk 2
      ⟨457, 473, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_246 :
    m9b5sl_05_odBoxOk 2
      ⟨473, 489, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_247 :
    m9b5sl_05_odBoxOk 2
      ⟨489, 505, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_248 :
    m9b5sl_05_odBoxOk 2
      ⟨505, 521, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_249 :
    m9b5sl_05_odBoxOk 2
      ⟨521, 537, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_250 :
    m9b5sl_05_odBoxOk 2
      ⟨537, 553, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_251 :
    m9b5sl_05_odBoxOk 2
      ⟨553, 569, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_252 :
    m9b5sl_05_odBoxOk 2
      ⟨569, 585, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_253 :
    m9b5sl_05_odBoxOk 2
      ⟨585, 601, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_254 :
    m9b5sl_05_odBoxOk 2
      ⟨601, 633, 16, 11, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_255 :
    m9b5sl_05_odBoxOk 2
      ⟨633, 665, 16, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_256 :
    m9b5sl_05_odBoxOk 2
      ⟨665, 697, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_257 :
    m9b5sl_05_odBoxOk 2
      ⟨697, 729, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_258 :
    m9b5sl_05_odBoxOk 2
      ⟨729, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9b5sl_05_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_05_pPos m9b5sl_05_pNeg m9b5sl_05_pPosCol m9b5sl_05_pNegCol
      33072 33088 88205 88250 64000 2
      48 1
      276 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_05_pPos m9b5sl_05_pNeg m9b5sl_05_pPosCol m9b5sl_05_pNegCol
      33072 33088 88205 88250 64000 2
      48 1
      3 1 (m9b5sl_05_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_59 <|
  hr
private theorem m9b5sl_05_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_05_pPos m9b5sl_05_pNeg m9b5sl_05_pPosCol m9b5sl_05_pNegCol
      33072 33088 88205 88250 64000 2
      48 1
      180 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_05_pPos m9b5sl_05_pNeg m9b5sl_05_pPosCol m9b5sl_05_pNegCol
      33072 33088 88205 88250 64000 2
      48 1
      276 64 (m9b5sl_05_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_119 <|
  hr
private theorem m9b5sl_05_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_05_pPos m9b5sl_05_pNeg m9b5sl_05_pPosCol m9b5sl_05_pNegCol
      33072 33088 88205 88250 64000 2
      48 1
      123 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_05_pPos m9b5sl_05_pNeg m9b5sl_05_pPosCol m9b5sl_05_pNegCol
      33072 33088 88205 88250 64000 2
      48 1
      180 32 (m9b5sl_05_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_179 <|
  hr
private theorem m9b5sl_05_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_05_pPos m9b5sl_05_pNeg m9b5sl_05_pPosCol m9b5sl_05_pNegCol
      33072 33088 88205 88250 64000 2
      48 1
      377 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_05_pPos m9b5sl_05_pNeg m9b5sl_05_pPosCol m9b5sl_05_pNegCol
      33072 33088 88205 88250 64000 2
      48 1
      123 16 (m9b5sl_05_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_239 <|
  hr
private theorem m9b5sl_05_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_05_pPos m9b5sl_05_pNeg m9b5sl_05_pPosCol m9b5sl_05_pNegCol
      33072 33088 88205 88250 64000 2
      48 1
      377 16 m9b5sl_05_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9b5sl_05_od2_258 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9b5sl_05_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9b5sl_05_pPos m9b5sl_05_pNeg m9b5sl_05_pPosCol m9b5sl_05_pNegCol
      33072 33088 88205 88250 64000 2
      48 1
      3 1 m9b5sl_05_od2_boxes = true :=
  m9b5sl_05_od2_ok_s0 <|
  m9b5sl_05_od2_ok_s1 <|
  m9b5sl_05_od2_ok_s2 <|
  m9b5sl_05_od2_ok_s3 <|
  m9b5sl_05_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
