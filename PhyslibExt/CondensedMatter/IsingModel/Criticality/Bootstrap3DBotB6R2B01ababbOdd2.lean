/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B01ababbCore

/-!
# Mixed Odd Chunk 2 for `[0.517744,0.517787]x[1.398375,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6r2b_01ababb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2b_01ababb_od2_0 :
    b6r2b_01ababb_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 3, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_1 :
    b6r2b_01ababb_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_2 :
    b6r2b_01ababb_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_3 :
    b6r2b_01ababb_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_4 :
    b6r2b_01ababb_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_5 :
    b6r2b_01ababb_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_6 :
    b6r2b_01ababb_odBoxOk 2
      ⟨55, 56, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_7 :
    b6r2b_01ababb_odBoxOk 2
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_8 :
    b6r2b_01ababb_odBoxOk 2
      ⟨113, 114, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_9 :
    b6r2b_01ababb_odBoxOk 2
      ⟨114, 115, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_10 :
    b6r2b_01ababb_odBoxOk 2
      ⟨115, 116, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_11 :
    b6r2b_01ababb_odBoxOk 2
      ⟨116, 117, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_12 :
    b6r2b_01ababb_odBoxOk 2
      ⟨117, 118, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_13 :
    b6r2b_01ababb_odBoxOk 2
      ⟨118, 119, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_14 :
    b6r2b_01ababb_odBoxOk 2
      ⟨238, 239, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_15 :
    b6r2b_01ababb_odBoxOk 2
      ⟨239, 240, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_16 :
    b6r2b_01ababb_odBoxOk 2
      ⟨240, 241, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_17 :
    b6r2b_01ababb_odBoxOk 2
      ⟨241, 242, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_18 :
    b6r2b_01ababb_odBoxOk 2
      ⟨242, 243, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_19 :
    b6r2b_01ababb_odBoxOk 2
      ⟨243, 244, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_20 :
    b6r2b_01ababb_odBoxOk 2
      ⟨244, 245, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_21 :
    b6r2b_01ababb_odBoxOk 2
      ⟨245, 246, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_22 :
    b6r2b_01ababb_odBoxOk 2
      ⟨246, 247, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_23 :
    b6r2b_01ababb_odBoxOk 2
      ⟨247, 248, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_24 :
    b6r2b_01ababb_odBoxOk 2
      ⟨248, 249, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_25 :
    b6r2b_01ababb_odBoxOk 2
      ⟨249, 250, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_26 :
    b6r2b_01ababb_odBoxOk 2
      ⟨250, 251, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_27 :
    b6r2b_01ababb_odBoxOk 2
      ⟨251, 252, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_28 :
    b6r2b_01ababb_odBoxOk 2
      ⟨252, 253, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_29 :
    b6r2b_01ababb_odBoxOk 2
      ⟨253, 254, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_30 :
    b6r2b_01ababb_odBoxOk 2
      ⟨254, 255, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_31 :
    b6r2b_01ababb_odBoxOk 2
      ⟨255, 256, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_32 :
    b6r2b_01ababb_odBoxOk 2
      ⟨256, 257, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_33 :
    b6r2b_01ababb_odBoxOk 2
      ⟨257, 258, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_34 :
    b6r2b_01ababb_odBoxOk 2
      ⟨258, 259, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_35 :
    b6r2b_01ababb_odBoxOk 2
      ⟨259, 260, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_36 :
    b6r2b_01ababb_odBoxOk 2
      ⟨260, 261, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_37 :
    b6r2b_01ababb_odBoxOk 2
      ⟨261, 262, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_38 :
    b6r2b_01ababb_odBoxOk 2
      ⟨262, 263, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_39 :
    b6r2b_01ababb_odBoxOk 2
      ⟨263, 264, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_40 :
    b6r2b_01ababb_odBoxOk 2
      ⟨264, 265, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_41 :
    b6r2b_01ababb_odBoxOk 2
      ⟨265, 266, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_42 :
    b6r2b_01ababb_odBoxOk 2
      ⟨266, 267, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_43 :
    b6r2b_01ababb_odBoxOk 2
      ⟨267, 268, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_44 :
    b6r2b_01ababb_odBoxOk 2
      ⟨268, 269, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_45 :
    b6r2b_01ababb_odBoxOk 2
      ⟨269, 270, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_46 :
    b6r2b_01ababb_odBoxOk 2
      ⟨270, 271, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_47 :
    b6r2b_01ababb_odBoxOk 2
      ⟨271, 272, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_48 :
    b6r2b_01ababb_odBoxOk 2
      ⟨272, 273, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_49 :
    b6r2b_01ababb_odBoxOk 2
      ⟨273, 274, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_50 :
    b6r2b_01ababb_odBoxOk 2
      ⟨274, 275, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_51 :
    b6r2b_01ababb_odBoxOk 2
      ⟨275, 276, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_52 :
    b6r2b_01ababb_odBoxOk 2
      ⟨276, 277, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_53 :
    b6r2b_01ababb_odBoxOk 2
      ⟨277, 278, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_54 :
    b6r2b_01ababb_odBoxOk 2
      ⟨278, 279, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_55 :
    b6r2b_01ababb_odBoxOk 2
      ⟨279, 280, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_56 :
    b6r2b_01ababb_odBoxOk 2
      ⟨280, 281, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_57 :
    b6r2b_01ababb_odBoxOk 2
      ⟨281, 282, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_58 :
    b6r2b_01ababb_odBoxOk 2
      ⟨282, 283, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_59 :
    b6r2b_01ababb_odBoxOk 2
      ⟨283, 284, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_60 :
    b6r2b_01ababb_odBoxOk 2
      ⟨284, 285, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_61 :
    b6r2b_01ababb_odBoxOk 2
      ⟨285, 286, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_62 :
    b6r2b_01ababb_odBoxOk 2
      ⟨286, 287, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_63 :
    b6r2b_01ababb_odBoxOk 2
      ⟨287, 288, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_64 :
    b6r2b_01ababb_odBoxOk 2
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_65 :
    b6r2b_01ababb_odBoxOk 2
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_66 :
    b6r2b_01ababb_odBoxOk 2
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_67 :
    b6r2b_01ababb_odBoxOk 2
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_68 :
    b6r2b_01ababb_odBoxOk 2
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_69 :
    b6r2b_01ababb_odBoxOk 2
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_70 :
    b6r2b_01ababb_odBoxOk 2
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_71 :
    b6r2b_01ababb_odBoxOk 2
      ⟨295, 296, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_72 :
    b6r2b_01ababb_odBoxOk 2
      ⟨296, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_73 :
    b6r2b_01ababb_odBoxOk 2
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_74 :
    b6r2b_01ababb_odBoxOk 2
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_75 :
    b6r2b_01ababb_odBoxOk 2
      ⟨299, 300, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_76 :
    b6r2b_01ababb_odBoxOk 2
      ⟨300, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_77 :
    b6r2b_01ababb_odBoxOk 2
      ⟨301, 302, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_78 :
    b6r2b_01ababb_odBoxOk 2
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_79 :
    b6r2b_01ababb_odBoxOk 2
      ⟨303, 304, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_80 :
    b6r2b_01ababb_odBoxOk 2
      ⟨304, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_81 :
    b6r2b_01ababb_odBoxOk 2
      ⟨305, 306, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_82 :
    b6r2b_01ababb_odBoxOk 2
      ⟨306, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_83 :
    b6r2b_01ababb_odBoxOk 2
      ⟨307, 308, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_84 :
    b6r2b_01ababb_odBoxOk 2
      ⟨308, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_85 :
    b6r2b_01ababb_odBoxOk 2
      ⟨309, 310, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_86 :
    b6r2b_01ababb_odBoxOk 2
      ⟨310, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_87 :
    b6r2b_01ababb_odBoxOk 2
      ⟨311, 312, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_88 :
    b6r2b_01ababb_odBoxOk 2
      ⟨312, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_89 :
    b6r2b_01ababb_odBoxOk 2
      ⟨313, 314, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_90 :
    b6r2b_01ababb_odBoxOk 2
      ⟨314, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_91 :
    b6r2b_01ababb_odBoxOk 2
      ⟨315, 316, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_92 :
    b6r2b_01ababb_odBoxOk 2
      ⟨316, 317, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_93 :
    b6r2b_01ababb_odBoxOk 2
      ⟨317, 318, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_94 :
    b6r2b_01ababb_odBoxOk 2
      ⟨318, 319, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_95 :
    b6r2b_01ababb_odBoxOk 2
      ⟨319, 320, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_96 :
    b6r2b_01ababb_odBoxOk 2
      ⟨320, 321, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_97 :
    b6r2b_01ababb_odBoxOk 2
      ⟨321, 322, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_98 :
    b6r2b_01ababb_odBoxOk 2
      ⟨322, 323, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_99 :
    b6r2b_01ababb_odBoxOk 2
      ⟨323, 324, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_100 :
    b6r2b_01ababb_odBoxOk 2
      ⟨324, 325, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_101 :
    b6r2b_01ababb_odBoxOk 2
      ⟨325, 326, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_102 :
    b6r2b_01ababb_odBoxOk 2
      ⟨326, 327, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_103 :
    b6r2b_01ababb_odBoxOk 2
      ⟨327, 328, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_104 :
    b6r2b_01ababb_odBoxOk 2
      ⟨328, 329, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_105 :
    b6r2b_01ababb_odBoxOk 2
      ⟨329, 330, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_106 :
    b6r2b_01ababb_odBoxOk 2
      ⟨330, 331, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_107 :
    b6r2b_01ababb_odBoxOk 2
      ⟨331, 332, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_108 :
    b6r2b_01ababb_odBoxOk 2
      ⟨332, 333, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_109 :
    b6r2b_01ababb_odBoxOk 2
      ⟨333, 334, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_110 :
    b6r2b_01ababb_odBoxOk 2
      ⟨334, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_111 :
    b6r2b_01ababb_odBoxOk 2
      ⟨335, 336, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_112 :
    b6r2b_01ababb_odBoxOk 2
      ⟨336, 337, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_113 :
    b6r2b_01ababb_odBoxOk 2
      ⟨337, 338, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_114 :
    b6r2b_01ababb_odBoxOk 2
      ⟨338, 339, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_115 :
    b6r2b_01ababb_odBoxOk 2
      ⟨339, 340, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_116 :
    b6r2b_01ababb_odBoxOk 2
      ⟨340, 341, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_117 :
    b6r2b_01ababb_odBoxOk 2
      ⟨341, 342, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_118 :
    b6r2b_01ababb_odBoxOk 2
      ⟨342, 343, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_119 :
    b6r2b_01ababb_odBoxOk 2
      ⟨343, 344, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_120 :
    b6r2b_01ababb_odBoxOk 2
      ⟨344, 345, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_121 :
    b6r2b_01ababb_odBoxOk 2
      ⟨345, 346, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_122 :
    b6r2b_01ababb_odBoxOk 2
      ⟨346, 347, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_123 :
    b6r2b_01ababb_odBoxOk 2
      ⟨347, 348, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_124 :
    b6r2b_01ababb_odBoxOk 2
      ⟨348, 349, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_125 :
    b6r2b_01ababb_odBoxOk 2
      ⟨349, 350, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_126 :
    b6r2b_01ababb_odBoxOk 2
      ⟨350, 351, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_127 :
    b6r2b_01ababb_odBoxOk 2
      ⟨351, 352, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_128 :
    b6r2b_01ababb_odBoxOk 2
      ⟨352, 353, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_129 :
    b6r2b_01ababb_odBoxOk 2
      ⟨353, 354, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_130 :
    b6r2b_01ababb_odBoxOk 2
      ⟨354, 355, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_131 :
    b6r2b_01ababb_odBoxOk 2
      ⟨355, 356, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_132 :
    b6r2b_01ababb_odBoxOk 2
      ⟨356, 357, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_133 :
    b6r2b_01ababb_odBoxOk 2
      ⟨357, 358, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_134 :
    b6r2b_01ababb_odBoxOk 2
      ⟨358, 359, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_135 :
    b6r2b_01ababb_odBoxOk 2
      ⟨359, 361, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_136 :
    b6r2b_01ababb_odBoxOk 2
      ⟨361, 363, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_137 :
    b6r2b_01ababb_odBoxOk 2
      ⟨363, 365, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_138 :
    b6r2b_01ababb_odBoxOk 2
      ⟨365, 367, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_139 :
    b6r2b_01ababb_odBoxOk 2
      ⟨367, 369, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_140 :
    b6r2b_01ababb_odBoxOk 2
      ⟨369, 371, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_141 :
    b6r2b_01ababb_odBoxOk 2
      ⟨371, 373, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_142 :
    b6r2b_01ababb_odBoxOk 2
      ⟨373, 375, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_143 :
    b6r2b_01ababb_odBoxOk 2
      ⟨375, 377, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_144 :
    b6r2b_01ababb_odBoxOk 2
      ⟨377, 379, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_145 :
    b6r2b_01ababb_odBoxOk 2
      ⟨379, 381, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_146 :
    b6r2b_01ababb_odBoxOk 2
      ⟨381, 383, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_147 :
    b6r2b_01ababb_odBoxOk 2
      ⟨383, 385, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_148 :
    b6r2b_01ababb_odBoxOk 2
      ⟨385, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_149 :
    b6r2b_01ababb_odBoxOk 2
      ⟨387, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_150 :
    b6r2b_01ababb_odBoxOk 2
      ⟨389, 391, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_151 :
    b6r2b_01ababb_odBoxOk 2
      ⟨391, 393, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_152 :
    b6r2b_01ababb_odBoxOk 2
      ⟨393, 395, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_153 :
    b6r2b_01ababb_odBoxOk 2
      ⟨395, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_154 :
    b6r2b_01ababb_odBoxOk 2
      ⟨397, 399, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_155 :
    b6r2b_01ababb_odBoxOk 2
      ⟨399, 401, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_156 :
    b6r2b_01ababb_odBoxOk 2
      ⟨401, 403, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_157 :
    b6r2b_01ababb_odBoxOk 2
      ⟨403, 405, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_158 :
    b6r2b_01ababb_odBoxOk 2
      ⟨405, 407, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_159 :
    b6r2b_01ababb_odBoxOk 2
      ⟨407, 409, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_160 :
    b6r2b_01ababb_odBoxOk 2
      ⟨409, 411, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_161 :
    b6r2b_01ababb_odBoxOk 2
      ⟨411, 413, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_162 :
    b6r2b_01ababb_odBoxOk 2
      ⟨413, 415, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_163 :
    b6r2b_01ababb_odBoxOk 2
      ⟨415, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_164 :
    b6r2b_01ababb_odBoxOk 2
      ⟨417, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_165 :
    b6r2b_01ababb_odBoxOk 2
      ⟨419, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_166 :
    b6r2b_01ababb_odBoxOk 2
      ⟨421, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_167 :
    b6r2b_01ababb_odBoxOk 2
      ⟨423, 425, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_168 :
    b6r2b_01ababb_odBoxOk 2
      ⟨425, 427, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_169 :
    b6r2b_01ababb_odBoxOk 2
      ⟨427, 429, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_170 :
    b6r2b_01ababb_odBoxOk 2
      ⟨429, 431, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_171 :
    b6r2b_01ababb_odBoxOk 2
      ⟨431, 433, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_172 :
    b6r2b_01ababb_odBoxOk 2
      ⟨433, 435, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_173 :
    b6r2b_01ababb_odBoxOk 2
      ⟨435, 437, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_174 :
    b6r2b_01ababb_odBoxOk 2
      ⟨437, 439, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_175 :
    b6r2b_01ababb_odBoxOk 2
      ⟨439, 441, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_176 :
    b6r2b_01ababb_odBoxOk 2
      ⟨441, 443, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_177 :
    b6r2b_01ababb_odBoxOk 2
      ⟨443, 445, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_178 :
    b6r2b_01ababb_odBoxOk 2
      ⟨445, 447, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_179 :
    b6r2b_01ababb_odBoxOk 2
      ⟨447, 449, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_180 :
    b6r2b_01ababb_odBoxOk 2
      ⟨449, 453, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_181 :
    b6r2b_01ababb_odBoxOk 2
      ⟨453, 457, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_182 :
    b6r2b_01ababb_odBoxOk 2
      ⟨457, 461, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_183 :
    b6r2b_01ababb_odBoxOk 2
      ⟨461, 465, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_184 :
    b6r2b_01ababb_odBoxOk 2
      ⟨465, 469, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_185 :
    b6r2b_01ababb_odBoxOk 2
      ⟨469, 473, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_186 :
    b6r2b_01ababb_odBoxOk 2
      ⟨473, 477, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_187 :
    b6r2b_01ababb_odBoxOk 2
      ⟨477, 481, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_188 :
    b6r2b_01ababb_odBoxOk 2
      ⟨481, 485, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_189 :
    b6r2b_01ababb_odBoxOk 2
      ⟨485, 489, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_190 :
    b6r2b_01ababb_odBoxOk 2
      ⟨489, 493, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_191 :
    b6r2b_01ababb_odBoxOk 2
      ⟨493, 497, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_192 :
    b6r2b_01ababb_odBoxOk 2
      ⟨497, 501, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_193 :
    b6r2b_01ababb_odBoxOk 2
      ⟨501, 505, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_194 :
    b6r2b_01ababb_odBoxOk 2
      ⟨505, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_195 :
    b6r2b_01ababb_odBoxOk 2
      ⟨509, 513, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_196 :
    b6r2b_01ababb_odBoxOk 2
      ⟨513, 517, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_197 :
    b6r2b_01ababb_odBoxOk 2
      ⟨517, 521, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_198 :
    b6r2b_01ababb_odBoxOk 2
      ⟨521, 525, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_199 :
    b6r2b_01ababb_odBoxOk 2
      ⟨525, 529, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_200 :
    b6r2b_01ababb_odBoxOk 2
      ⟨529, 537, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_201 :
    b6r2b_01ababb_odBoxOk 2
      ⟨537, 545, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_202 :
    b6r2b_01ababb_odBoxOk 2
      ⟨545, 553, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_203 :
    b6r2b_01ababb_odBoxOk 2
      ⟨553, 561, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_204 :
    b6r2b_01ababb_odBoxOk 2
      ⟨561, 569, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_205 :
    b6r2b_01ababb_odBoxOk 2
      ⟨569, 577, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_206 :
    b6r2b_01ababb_odBoxOk 2
      ⟨577, 585, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_207 :
    b6r2b_01ababb_odBoxOk 2
      ⟨585, 593, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_208 :
    b6r2b_01ababb_odBoxOk 2
      ⟨593, 601, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_209 :
    b6r2b_01ababb_odBoxOk 2
      ⟨601, 609, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_210 :
    b6r2b_01ababb_odBoxOk 2
      ⟨609, 617, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_211 :
    b6r2b_01ababb_odBoxOk 2
      ⟨617, 625, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_212 :
    b6r2b_01ababb_odBoxOk 2
      ⟨625, 633, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_213 :
    b6r2b_01ababb_odBoxOk 2
      ⟨633, 641, 64, 39, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_214 :
    b6r2b_01ababb_odBoxOk 2
      ⟨641, 649, 64, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_215 :
    b6r2b_01ababb_odBoxOk 2
      ⟨649, 665, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_216 :
    b6r2b_01ababb_odBoxOk 2
      ⟨665, 681, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_217 :
    b6r2b_01ababb_odBoxOk 2
      ⟨681, 697, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_218 :
    b6r2b_01ababb_odBoxOk 2
      ⟨697, 713, 64, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_219 :
    b6r2b_01ababb_odBoxOk 2
      ⟨713, 729, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_220 :
    b6r2b_01ababb_odBoxOk 2
      ⟨729, 745, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_221 :
    b6r2b_01ababb_odBoxOk 2
      ⟨745, 761, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_222 :
    b6r2b_01ababb_odBoxOk 2
      ⟨761, 777, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_223 :
    b6r2b_01ababb_odBoxOk 2
      ⟨777, 793, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_224 :
    b6r2b_01ababb_odBoxOk 2
      ⟨793, 809, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_225 :
    b6r2b_01ababb_odBoxOk 2
      ⟨809, 825, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_226 :
    b6r2b_01ababb_odBoxOk 2
      ⟨825, 841, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_227 :
    b6r2b_01ababb_odBoxOk 2
      ⟨841, 873, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_228 :
    b6r2b_01ababb_odBoxOk 2
      ⟨873, 905, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_229 :
    b6r2b_01ababb_odBoxOk 2
      ⟨905, 937, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_230 :
    b6r2b_01ababb_odBoxOk 2
      ⟨937, 969, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_231 :
    b6r2b_01ababb_odBoxOk 2
      ⟨969, 1001, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_232 :
    b6r2b_01ababb_odBoxOk 2
      ⟨1001, 1033, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_233 :
    b6r2b_01ababb_odBoxOk 2
      ⟨1033, 1065, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_234 :
    b6r2b_01ababb_odBoxOk 2
      ⟨1065, 1097, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_235 :
    b6r2b_01ababb_odBoxOk 2
      ⟨1097, 1129, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_236 :
    b6r2b_01ababb_odBoxOk 2
      ⟨1129, 1161, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_237 :
    b6r2b_01ababb_odBoxOk 2
      ⟨1161, 1193, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_238 :
    b6r2b_01ababb_odBoxOk 2
      ⟨1193, 1257, 64, 30, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_239 :
    b6r2b_01ababb_odBoxOk 2
      ⟨1257, 1321, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_240 :
    b6r2b_01ababb_odBoxOk 2
      ⟨1321, 1385, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_241 :
    b6r2b_01ababb_odBoxOk 2
      ⟨1385, 1449, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_242 :
    b6r2b_01ababb_odBoxOk 2
      ⟨1449, 1513, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_243 :
    b6r2b_01ababb_odBoxOk 2
      ⟨1513, 1577, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_244 :
    b6r2b_01ababb_odBoxOk 2
      ⟨1577, 1641, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_245 :
    b6r2b_01ababb_odBoxOk 2
      ⟨1641, 1705, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_246 :
    b6r2b_01ababb_odBoxOk 2
      ⟨1705, 1769, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_247 :
    b6r2b_01ababb_odBoxOk 2
      ⟨1769, 1833, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_248 :
    b6r2b_01ababb_odBoxOk 2
      ⟨1833, 1897, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_249 :
    b6r2b_01ababb_odBoxOk 2
      ⟨1897, 2025, 64, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_250 :
    b6r2b_01ababb_odBoxOk 2
      ⟨2025, 2153, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_251 :
    b6r2b_01ababb_odBoxOk 2
      ⟨2153, 2281, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_252 :
    b6r2b_01ababb_odBoxOk 2
      ⟨2281, 2409, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_253 :
    b6r2b_01ababb_odBoxOk 2
      ⟨2409, 2537, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_254 :
    b6r2b_01ababb_odBoxOk 2
      ⟨2537, 2665, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_255 :
    b6r2b_01ababb_odBoxOk 2
      ⟨2665, 2793, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_256 :
    b6r2b_01ababb_odBoxOk 2
      ⟨2793, 2921, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_257 :
    b6r2b_01ababb_odBoxOk 2
      ⟨2921, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01ababb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01ababb_pPos b6r2b_01ababb_pNeg b6r2b_01ababb_pPosCol b6r2b_01ababb_pNegCol
      82839 82846 223740 223760 160000 2
      48 1
      284 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01ababb_pPos b6r2b_01ababb_pNeg b6r2b_01ababb_pPosCol b6r2b_01ababb_pNegCol
      82839 82846 223740 223760 160000 2
      48 1
      3 1 (b6r2b_01ababb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_59 <|
  hr
private theorem b6r2b_01ababb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01ababb_pPos b6r2b_01ababb_pNeg b6r2b_01ababb_pPosCol b6r2b_01ababb_pNegCol
      82839 82846 223740 223760 160000 2
      48 1
      344 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01ababb_pPos b6r2b_01ababb_pNeg b6r2b_01ababb_pPosCol b6r2b_01ababb_pNegCol
      82839 82846 223740 223760 160000 2
      48 1
      284 64 (b6r2b_01ababb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_119 <|
  hr
private theorem b6r2b_01ababb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01ababb_pPos b6r2b_01ababb_pNeg b6r2b_01ababb_pPosCol b6r2b_01ababb_pNegCol
      82839 82846 223740 223760 160000 2
      48 1
      449 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01ababb_pPos b6r2b_01ababb_pNeg b6r2b_01ababb_pPosCol b6r2b_01ababb_pNegCol
      82839 82846 223740 223760 160000 2
      48 1
      344 64 (b6r2b_01ababb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_179 <|
  hr
private theorem b6r2b_01ababb_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01ababb_pPos b6r2b_01ababb_pNeg b6r2b_01ababb_pPosCol b6r2b_01ababb_pNegCol
      82839 82846 223740 223760 160000 2
      48 1
      1321 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01ababb_pPos b6r2b_01ababb_pNeg b6r2b_01ababb_pPosCol b6r2b_01ababb_pNegCol
      82839 82846 223740 223760 160000 2
      48 1
      449 64 (b6r2b_01ababb_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_239 <|
  hr
private theorem b6r2b_01ababb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01ababb_pPos b6r2b_01ababb_pNeg b6r2b_01ababb_pPosCol b6r2b_01ababb_pNegCol
      82839 82846 223740 223760 160000 2
      48 1
      1321 64 b6r2b_01ababb_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01ababb_od2_257 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r2b_01ababb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01ababb_pPos b6r2b_01ababb_pNeg b6r2b_01ababb_pPosCol b6r2b_01ababb_pNegCol
      82839 82846 223740 223760 160000 2
      48 1
      3 1 b6r2b_01ababb_od2_boxes = true :=
  b6r2b_01ababb_od2_ok_s0 <|
  b6r2b_01ababb_od2_ok_s1 <|
  b6r2b_01ababb_od2_ok_s2 <|
  b6r2b_01ababb_od2_ok_s3 <|
  b6r2b_01ababb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
