/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB06bbCore

/-!
# Mixed Odd Chunk 2 for `[0.5165,0.517]x[1.382656,1.383438]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9abb_06bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9abb_06bb_od2_0 :
    m9abb_06bb_odBoxOk 2
      ⟨24, 25, 8, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_1 :
    m9abb_06bb_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_2 :
    m9abb_06bb_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_3 :
    m9abb_06bb_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_4 :
    m9abb_06bb_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_5 :
    m9abb_06bb_odBoxOk 2
      ⟨54, 55, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_6 :
    m9abb_06bb_odBoxOk 2
      ⟨55, 56, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_7 :
    m9abb_06bb_odBoxOk 2
      ⟨112, 113, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_8 :
    m9abb_06bb_odBoxOk 2
      ⟨113, 114, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_9 :
    m9abb_06bb_odBoxOk 2
      ⟨114, 115, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_10 :
    m9abb_06bb_odBoxOk 2
      ⟨115, 116, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_11 :
    m9abb_06bb_odBoxOk 2
      ⟨116, 117, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_12 :
    m9abb_06bb_odBoxOk 2
      ⟨234, 235, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_13 :
    m9abb_06bb_odBoxOk 2
      ⟨235, 236, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_14 :
    m9abb_06bb_odBoxOk 2
      ⟨236, 237, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_15 :
    m9abb_06bb_odBoxOk 2
      ⟨237, 238, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_16 :
    m9abb_06bb_odBoxOk 2
      ⟨238, 239, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_17 :
    m9abb_06bb_odBoxOk 2
      ⟨239, 240, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_18 :
    m9abb_06bb_odBoxOk 2
      ⟨240, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_19 :
    m9abb_06bb_odBoxOk 2
      ⟨241, 242, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_20 :
    m9abb_06bb_odBoxOk 2
      ⟨242, 243, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_21 :
    m9abb_06bb_odBoxOk 2
      ⟨243, 244, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_22 :
    m9abb_06bb_odBoxOk 2
      ⟨244, 245, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_23 :
    m9abb_06bb_odBoxOk 2
      ⟨245, 246, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_24 :
    m9abb_06bb_odBoxOk 2
      ⟨246, 247, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_25 :
    m9abb_06bb_odBoxOk 2
      ⟨247, 248, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_26 :
    m9abb_06bb_odBoxOk 2
      ⟨248, 249, 64, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_27 :
    m9abb_06bb_odBoxOk 2
      ⟨498, 499, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_28 :
    m9abb_06bb_odBoxOk 2
      ⟨499, 500, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_29 :
    m9abb_06bb_odBoxOk 2
      ⟨500, 501, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_30 :
    m9abb_06bb_odBoxOk 2
      ⟨501, 502, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_31 :
    m9abb_06bb_odBoxOk 2
      ⟨502, 503, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_32 :
    m9abb_06bb_odBoxOk 2
      ⟨503, 504, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_33 :
    m9abb_06bb_odBoxOk 2
      ⟨504, 505, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_34 :
    m9abb_06bb_odBoxOk 2
      ⟨505, 506, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_35 :
    m9abb_06bb_odBoxOk 2
      ⟨506, 507, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_36 :
    m9abb_06bb_odBoxOk 2
      ⟨507, 508, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_37 :
    m9abb_06bb_odBoxOk 2
      ⟨508, 509, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_38 :
    m9abb_06bb_odBoxOk 2
      ⟨509, 510, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_39 :
    m9abb_06bb_odBoxOk 2
      ⟨510, 511, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_40 :
    m9abb_06bb_odBoxOk 2
      ⟨511, 512, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_41 :
    m9abb_06bb_odBoxOk 2
      ⟨512, 513, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_42 :
    m9abb_06bb_odBoxOk 2
      ⟨513, 514, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_43 :
    m9abb_06bb_odBoxOk 2
      ⟨514, 515, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_44 :
    m9abb_06bb_odBoxOk 2
      ⟨515, 516, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_45 :
    m9abb_06bb_odBoxOk 2
      ⟨516, 517, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_46 :
    m9abb_06bb_odBoxOk 2
      ⟨517, 518, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_47 :
    m9abb_06bb_odBoxOk 2
      ⟨518, 519, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_48 :
    m9abb_06bb_odBoxOk 2
      ⟨519, 520, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_49 :
    m9abb_06bb_odBoxOk 2
      ⟨520, 521, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_50 :
    m9abb_06bb_odBoxOk 2
      ⟨521, 522, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_51 :
    m9abb_06bb_odBoxOk 2
      ⟨522, 523, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_52 :
    m9abb_06bb_odBoxOk 2
      ⟨523, 524, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_53 :
    m9abb_06bb_odBoxOk 2
      ⟨524, 525, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_54 :
    m9abb_06bb_odBoxOk 2
      ⟨525, 526, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_55 :
    m9abb_06bb_odBoxOk 2
      ⟨526, 527, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_56 :
    m9abb_06bb_odBoxOk 2
      ⟨527, 528, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_57 :
    m9abb_06bb_odBoxOk 2
      ⟨528, 529, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_58 :
    m9abb_06bb_odBoxOk 2
      ⟨529, 530, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_59 :
    m9abb_06bb_odBoxOk 2
      ⟨530, 531, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_60 :
    m9abb_06bb_odBoxOk 2
      ⟨531, 532, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_61 :
    m9abb_06bb_odBoxOk 2
      ⟨532, 533, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_62 :
    m9abb_06bb_odBoxOk 2
      ⟨533, 534, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_63 :
    m9abb_06bb_odBoxOk 2
      ⟨267, 268, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_64 :
    m9abb_06bb_odBoxOk 2
      ⟨268, 269, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_65 :
    m9abb_06bb_odBoxOk 2
      ⟨269, 270, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_66 :
    m9abb_06bb_odBoxOk 2
      ⟨270, 271, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_67 :
    m9abb_06bb_odBoxOk 2
      ⟨271, 272, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_68 :
    m9abb_06bb_odBoxOk 2
      ⟨272, 273, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_69 :
    m9abb_06bb_odBoxOk 2
      ⟨273, 274, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_70 :
    m9abb_06bb_odBoxOk 2
      ⟨274, 275, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_71 :
    m9abb_06bb_odBoxOk 2
      ⟨275, 276, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_72 :
    m9abb_06bb_odBoxOk 2
      ⟨276, 277, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_73 :
    m9abb_06bb_odBoxOk 2
      ⟨277, 278, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_74 :
    m9abb_06bb_odBoxOk 2
      ⟨278, 279, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_75 :
    m9abb_06bb_odBoxOk 2
      ⟨279, 280, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_76 :
    m9abb_06bb_odBoxOk 2
      ⟨280, 281, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_77 :
    m9abb_06bb_odBoxOk 2
      ⟨281, 282, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_78 :
    m9abb_06bb_odBoxOk 2
      ⟨282, 283, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_79 :
    m9abb_06bb_odBoxOk 2
      ⟨283, 284, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_80 :
    m9abb_06bb_odBoxOk 2
      ⟨284, 285, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_81 :
    m9abb_06bb_odBoxOk 2
      ⟨285, 286, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_82 :
    m9abb_06bb_odBoxOk 2
      ⟨286, 287, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_83 :
    m9abb_06bb_odBoxOk 2
      ⟨287, 288, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_84 :
    m9abb_06bb_odBoxOk 2
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_85 :
    m9abb_06bb_odBoxOk 2
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_86 :
    m9abb_06bb_odBoxOk 2
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_87 :
    m9abb_06bb_odBoxOk 2
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_88 :
    m9abb_06bb_odBoxOk 2
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_89 :
    m9abb_06bb_odBoxOk 2
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_90 :
    m9abb_06bb_odBoxOk 2
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_91 :
    m9abb_06bb_odBoxOk 2
      ⟨295, 296, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_92 :
    m9abb_06bb_odBoxOk 2
      ⟨296, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_93 :
    m9abb_06bb_odBoxOk 2
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_94 :
    m9abb_06bb_odBoxOk 2
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_95 :
    m9abb_06bb_odBoxOk 2
      ⟨299, 300, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_96 :
    m9abb_06bb_odBoxOk 2
      ⟨300, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_97 :
    m9abb_06bb_odBoxOk 2
      ⟨301, 302, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_98 :
    m9abb_06bb_odBoxOk 2
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_99 :
    m9abb_06bb_odBoxOk 2
      ⟨303, 304, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_100 :
    m9abb_06bb_odBoxOk 2
      ⟨304, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_101 :
    m9abb_06bb_odBoxOk 2
      ⟨305, 306, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_102 :
    m9abb_06bb_odBoxOk 2
      ⟨306, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_103 :
    m9abb_06bb_odBoxOk 2
      ⟨307, 308, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_104 :
    m9abb_06bb_odBoxOk 2
      ⟨308, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_105 :
    m9abb_06bb_odBoxOk 2
      ⟨309, 310, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_106 :
    m9abb_06bb_odBoxOk 2
      ⟨310, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_107 :
    m9abb_06bb_odBoxOk 2
      ⟨311, 312, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_108 :
    m9abb_06bb_odBoxOk 2
      ⟨312, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_109 :
    m9abb_06bb_odBoxOk 2
      ⟨313, 314, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_110 :
    m9abb_06bb_odBoxOk 2
      ⟨314, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_111 :
    m9abb_06bb_odBoxOk 2
      ⟨315, 316, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_112 :
    m9abb_06bb_odBoxOk 2
      ⟨316, 317, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_113 :
    m9abb_06bb_odBoxOk 2
      ⟨317, 318, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_114 :
    m9abb_06bb_odBoxOk 2
      ⟨318, 319, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_115 :
    m9abb_06bb_odBoxOk 2
      ⟨319, 320, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_116 :
    m9abb_06bb_odBoxOk 2
      ⟨320, 321, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_117 :
    m9abb_06bb_odBoxOk 2
      ⟨321, 322, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_118 :
    m9abb_06bb_odBoxOk 2
      ⟨322, 323, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_119 :
    m9abb_06bb_odBoxOk 2
      ⟨323, 324, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_120 :
    m9abb_06bb_odBoxOk 2
      ⟨324, 325, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_121 :
    m9abb_06bb_odBoxOk 2
      ⟨325, 326, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_122 :
    m9abb_06bb_odBoxOk 2
      ⟨326, 327, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_123 :
    m9abb_06bb_odBoxOk 2
      ⟨327, 328, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_124 :
    m9abb_06bb_odBoxOk 2
      ⟨328, 329, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_125 :
    m9abb_06bb_odBoxOk 2
      ⟨329, 330, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_126 :
    m9abb_06bb_odBoxOk 2
      ⟨330, 331, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_127 :
    m9abb_06bb_odBoxOk 2
      ⟨331, 332, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_128 :
    m9abb_06bb_odBoxOk 2
      ⟨332, 333, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_129 :
    m9abb_06bb_odBoxOk 2
      ⟨333, 334, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_130 :
    m9abb_06bb_odBoxOk 2
      ⟨334, 335, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_131 :
    m9abb_06bb_odBoxOk 2
      ⟨335, 336, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_132 :
    m9abb_06bb_odBoxOk 2
      ⟨336, 337, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_133 :
    m9abb_06bb_odBoxOk 2
      ⟨337, 338, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_134 :
    m9abb_06bb_odBoxOk 2
      ⟨338, 339, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_135 :
    m9abb_06bb_odBoxOk 2
      ⟨339, 340, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_136 :
    m9abb_06bb_odBoxOk 2
      ⟨340, 341, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_137 :
    m9abb_06bb_odBoxOk 2
      ⟨341, 342, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_138 :
    m9abb_06bb_odBoxOk 2
      ⟨342, 343, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_139 :
    m9abb_06bb_odBoxOk 2
      ⟨343, 344, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_140 :
    m9abb_06bb_odBoxOk 2
      ⟨344, 345, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_141 :
    m9abb_06bb_odBoxOk 2
      ⟨345, 346, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_142 :
    m9abb_06bb_odBoxOk 2
      ⟨346, 347, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_143 :
    m9abb_06bb_odBoxOk 2
      ⟨347, 348, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_144 :
    m9abb_06bb_odBoxOk 2
      ⟨348, 349, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_145 :
    m9abb_06bb_odBoxOk 2
      ⟨349, 350, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_146 :
    m9abb_06bb_odBoxOk 2
      ⟨350, 351, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_147 :
    m9abb_06bb_odBoxOk 2
      ⟨351, 352, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_148 :
    m9abb_06bb_odBoxOk 2
      ⟨352, 353, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_149 :
    m9abb_06bb_odBoxOk 2
      ⟨353, 354, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_150 :
    m9abb_06bb_odBoxOk 2
      ⟨354, 355, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_151 :
    m9abb_06bb_odBoxOk 2
      ⟨355, 356, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_152 :
    m9abb_06bb_odBoxOk 2
      ⟨356, 357, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_153 :
    m9abb_06bb_odBoxOk 2
      ⟨357, 358, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_154 :
    m9abb_06bb_odBoxOk 2
      ⟨358, 359, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_155 :
    m9abb_06bb_odBoxOk 2
      ⟨359, 360, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_156 :
    m9abb_06bb_odBoxOk 2
      ⟨360, 361, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_157 :
    m9abb_06bb_odBoxOk 2
      ⟨361, 362, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_158 :
    m9abb_06bb_odBoxOk 2
      ⟨362, 363, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_159 :
    m9abb_06bb_odBoxOk 2
      ⟨363, 364, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_160 :
    m9abb_06bb_odBoxOk 2
      ⟨364, 365, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_161 :
    m9abb_06bb_odBoxOk 2
      ⟨365, 366, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_162 :
    m9abb_06bb_odBoxOk 2
      ⟨366, 367, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_163 :
    m9abb_06bb_odBoxOk 2
      ⟨367, 368, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_164 :
    m9abb_06bb_odBoxOk 2
      ⟨368, 369, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_165 :
    m9abb_06bb_odBoxOk 2
      ⟨369, 370, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_166 :
    m9abb_06bb_odBoxOk 2
      ⟨370, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_167 :
    m9abb_06bb_odBoxOk 2
      ⟨371, 372, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_168 :
    m9abb_06bb_odBoxOk 2
      ⟨372, 373, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_169 :
    m9abb_06bb_odBoxOk 2
      ⟨373, 374, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_170 :
    m9abb_06bb_odBoxOk 2
      ⟨374, 375, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_171 :
    m9abb_06bb_odBoxOk 2
      ⟨375, 376, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_172 :
    m9abb_06bb_odBoxOk 2
      ⟨376, 377, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_173 :
    m9abb_06bb_odBoxOk 2
      ⟨377, 378, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_174 :
    m9abb_06bb_odBoxOk 2
      ⟨378, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_175 :
    m9abb_06bb_odBoxOk 2
      ⟨379, 380, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_176 :
    m9abb_06bb_odBoxOk 2
      ⟨380, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_177 :
    m9abb_06bb_odBoxOk 2
      ⟨381, 382, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_178 :
    m9abb_06bb_odBoxOk 2
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_179 :
    m9abb_06bb_odBoxOk 2
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_180 :
    m9abb_06bb_odBoxOk 2
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_181 :
    m9abb_06bb_odBoxOk 2
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_182 :
    m9abb_06bb_odBoxOk 2
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_183 :
    m9abb_06bb_odBoxOk 2
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_184 :
    m9abb_06bb_odBoxOk 2
      ⟨388, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_185 :
    m9abb_06bb_odBoxOk 2
      ⟨389, 390, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_186 :
    m9abb_06bb_odBoxOk 2
      ⟨390, 391, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_187 :
    m9abb_06bb_odBoxOk 2
      ⟨391, 393, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_188 :
    m9abb_06bb_odBoxOk 2
      ⟨393, 395, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_189 :
    m9abb_06bb_odBoxOk 2
      ⟨395, 397, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_190 :
    m9abb_06bb_odBoxOk 2
      ⟨397, 399, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_191 :
    m9abb_06bb_odBoxOk 2
      ⟨399, 401, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_192 :
    m9abb_06bb_odBoxOk 2
      ⟨401, 403, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_193 :
    m9abb_06bb_odBoxOk 2
      ⟨403, 405, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_194 :
    m9abb_06bb_odBoxOk 2
      ⟨405, 407, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_195 :
    m9abb_06bb_odBoxOk 2
      ⟨407, 409, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_196 :
    m9abb_06bb_odBoxOk 2
      ⟨409, 411, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_197 :
    m9abb_06bb_odBoxOk 2
      ⟨411, 413, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_198 :
    m9abb_06bb_odBoxOk 2
      ⟨413, 415, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_199 :
    m9abb_06bb_odBoxOk 2
      ⟨415, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_200 :
    m9abb_06bb_odBoxOk 2
      ⟨417, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_201 :
    m9abb_06bb_odBoxOk 2
      ⟨419, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_202 :
    m9abb_06bb_odBoxOk 2
      ⟨421, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_203 :
    m9abb_06bb_odBoxOk 2
      ⟨423, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_204 :
    m9abb_06bb_odBoxOk 2
      ⟨425, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_205 :
    m9abb_06bb_odBoxOk 2
      ⟨427, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_206 :
    m9abb_06bb_odBoxOk 2
      ⟨429, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_207 :
    m9abb_06bb_odBoxOk 2
      ⟨431, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_208 :
    m9abb_06bb_odBoxOk 2
      ⟨433, 435, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_209 :
    m9abb_06bb_odBoxOk 2
      ⟨435, 437, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_210 :
    m9abb_06bb_odBoxOk 2
      ⟨437, 439, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_211 :
    m9abb_06bb_odBoxOk 2
      ⟨439, 441, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_212 :
    m9abb_06bb_odBoxOk 2
      ⟨441, 443, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_213 :
    m9abb_06bb_odBoxOk 2
      ⟨443, 445, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_214 :
    m9abb_06bb_odBoxOk 2
      ⟨445, 447, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_215 :
    m9abb_06bb_odBoxOk 2
      ⟨447, 449, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_216 :
    m9abb_06bb_odBoxOk 2
      ⟨449, 451, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_217 :
    m9abb_06bb_odBoxOk 2
      ⟨451, 453, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_218 :
    m9abb_06bb_odBoxOk 2
      ⟨453, 455, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_219 :
    m9abb_06bb_odBoxOk 2
      ⟨455, 457, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_220 :
    m9abb_06bb_odBoxOk 2
      ⟨457, 459, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_221 :
    m9abb_06bb_odBoxOk 2
      ⟨459, 461, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_222 :
    m9abb_06bb_odBoxOk 2
      ⟨461, 465, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_223 :
    m9abb_06bb_odBoxOk 2
      ⟨465, 469, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_224 :
    m9abb_06bb_odBoxOk 2
      ⟨469, 473, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_225 :
    m9abb_06bb_odBoxOk 2
      ⟨473, 477, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_226 :
    m9abb_06bb_odBoxOk 2
      ⟨477, 481, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_227 :
    m9abb_06bb_odBoxOk 2
      ⟨481, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_228 :
    m9abb_06bb_odBoxOk 2
      ⟨485, 489, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_229 :
    m9abb_06bb_odBoxOk 2
      ⟨489, 493, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_230 :
    m9abb_06bb_odBoxOk 2
      ⟨493, 497, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_231 :
    m9abb_06bb_odBoxOk 2
      ⟨497, 501, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_232 :
    m9abb_06bb_odBoxOk 2
      ⟨501, 505, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_233 :
    m9abb_06bb_odBoxOk 2
      ⟨505, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_234 :
    m9abb_06bb_odBoxOk 2
      ⟨509, 513, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_235 :
    m9abb_06bb_odBoxOk 2
      ⟨513, 517, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_236 :
    m9abb_06bb_odBoxOk 2
      ⟨517, 521, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_237 :
    m9abb_06bb_odBoxOk 2
      ⟨521, 525, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_238 :
    m9abb_06bb_odBoxOk 2
      ⟨525, 529, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_239 :
    m9abb_06bb_odBoxOk 2
      ⟨529, 533, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_240 :
    m9abb_06bb_odBoxOk 2
      ⟨533, 537, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_241 :
    m9abb_06bb_odBoxOk 2
      ⟨537, 541, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_242 :
    m9abb_06bb_odBoxOk 2
      ⟨541, 549, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_243 :
    m9abb_06bb_odBoxOk 2
      ⟨549, 557, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_244 :
    m9abb_06bb_odBoxOk 2
      ⟨557, 565, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_245 :
    m9abb_06bb_odBoxOk 2
      ⟨565, 573, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_246 :
    m9abb_06bb_odBoxOk 2
      ⟨573, 581, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_247 :
    m9abb_06bb_odBoxOk 2
      ⟨581, 589, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_248 :
    m9abb_06bb_odBoxOk 2
      ⟨589, 597, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_249 :
    m9abb_06bb_odBoxOk 2
      ⟨597, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_250 :
    m9abb_06bb_odBoxOk 2
      ⟨605, 613, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_251 :
    m9abb_06bb_odBoxOk 2
      ⟨613, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_252 :
    m9abb_06bb_odBoxOk 2
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_253 :
    m9abb_06bb_odBoxOk 2
      ⟨629, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_254 :
    m9abb_06bb_odBoxOk 2
      ⟨637, 645, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_255 :
    m9abb_06bb_odBoxOk 2
      ⟨645, 653, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_256 :
    m9abb_06bb_odBoxOk 2
      ⟨653, 661, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_257 :
    m9abb_06bb_odBoxOk 2
      ⟨661, 669, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_258 :
    m9abb_06bb_odBoxOk 2
      ⟨669, 677, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_259 :
    m9abb_06bb_odBoxOk 2
      ⟨677, 693, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_260 :
    m9abb_06bb_odBoxOk 2
      ⟨693, 709, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_261 :
    m9abb_06bb_odBoxOk 2
      ⟨709, 725, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_262 :
    m9abb_06bb_odBoxOk 2
      ⟨725, 741, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_263 :
    m9abb_06bb_odBoxOk 2
      ⟨741, 757, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_264 :
    m9abb_06bb_odBoxOk 2
      ⟨757, 773, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_265 :
    m9abb_06bb_odBoxOk 2
      ⟨773, 789, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_266 :
    m9abb_06bb_odBoxOk 2
      ⟨789, 805, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_267 :
    m9abb_06bb_odBoxOk 2
      ⟨805, 821, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_268 :
    m9abb_06bb_odBoxOk 2
      ⟨821, 837, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_269 :
    m9abb_06bb_odBoxOk 2
      ⟨837, 853, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_270 :
    m9abb_06bb_odBoxOk 2
      ⟨853, 869, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_271 :
    m9abb_06bb_odBoxOk 2
      ⟨869, 885, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_272 :
    m9abb_06bb_odBoxOk 2
      ⟨885, 901, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_273 :
    m9abb_06bb_odBoxOk 2
      ⟨901, 917, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_274 :
    m9abb_06bb_odBoxOk 2
      ⟨917, 933, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_275 :
    m9abb_06bb_odBoxOk 2
      ⟨933, 949, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_276 :
    m9abb_06bb_odBoxOk 2
      ⟨949, 981, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_277 :
    m9abb_06bb_odBoxOk 2
      ⟨981, 1013, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_278 :
    m9abb_06bb_odBoxOk 2
      ⟨1013, 1045, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_279 :
    m9abb_06bb_odBoxOk 2
      ⟨1045, 1077, 64, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_280 :
    m9abb_06bb_odBoxOk 2
      ⟨1077, 1109, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_281 :
    m9abb_06bb_odBoxOk 2
      ⟨1109, 1141, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_282 :
    m9abb_06bb_odBoxOk 2
      ⟨1141, 1173, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_283 :
    m9abb_06bb_odBoxOk 2
      ⟨1173, 1205, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_284 :
    m9abb_06bb_odBoxOk 2
      ⟨1205, 1237, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_285 :
    m9abb_06bb_odBoxOk 2
      ⟨1237, 1269, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_286 :
    m9abb_06bb_odBoxOk 2
      ⟨1269, 1301, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_287 :
    m9abb_06bb_odBoxOk 2
      ⟨1301, 1333, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_288 :
    m9abb_06bb_odBoxOk 2
      ⟨1333, 1365, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_289 :
    m9abb_06bb_odBoxOk 2
      ⟨1365, 1397, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_290 :
    m9abb_06bb_odBoxOk 2
      ⟨1397, 1429, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_291 :
    m9abb_06bb_odBoxOk 2
      ⟨1429, 1493, 64, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_292 :
    m9abb_06bb_odBoxOk 2
      ⟨1493, 1557, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_293 :
    m9abb_06bb_odBoxOk 2
      ⟨1557, 1621, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_294 :
    m9abb_06bb_odBoxOk 2
      ⟨1621, 1685, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_295 :
    m9abb_06bb_odBoxOk 2
      ⟨1685, 1749, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_296 :
    m9abb_06bb_odBoxOk 2
      ⟨1749, 1813, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_297 :
    m9abb_06bb_odBoxOk 2
      ⟨1813, 1877, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_298 :
    m9abb_06bb_odBoxOk 2
      ⟨1877, 1941, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_299 :
    m9abb_06bb_odBoxOk 2
      ⟨1941, 2005, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_300 :
    m9abb_06bb_odBoxOk 2
      ⟨2005, 2069, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_301 :
    m9abb_06bb_odBoxOk 2
      ⟨2069, 2133, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_302 :
    m9abb_06bb_odBoxOk 2
      ⟨2133, 2197, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_303 :
    m9abb_06bb_odBoxOk 2
      ⟨2197, 2261, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_304 :
    m9abb_06bb_odBoxOk 2
      ⟨2261, 2389, 64, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_305 :
    m9abb_06bb_odBoxOk 2
      ⟨2389, 2517, 64, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_306 :
    m9abb_06bb_odBoxOk 2
      ⟨2517, 2645, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_307 :
    m9abb_06bb_odBoxOk 2
      ⟨2645, 2773, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_308 :
    m9abb_06bb_odBoxOk 2
      ⟨2773, 2901, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_309 :
    m9abb_06bb_odBoxOk 2
      ⟨2901, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 2
      48 1
      531 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 2
      48 1
      3 1 (m9abb_06bb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_59 <|
  hr
private theorem m9abb_06bb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 2
      48 1
      324 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 2
      48 1
      531 128 (m9abb_06bb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_119 <|
  hr
private theorem m9abb_06bb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 2
      48 1
      384 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 2
      48 1
      324 64 (m9abb_06bb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_179 <|
  hr
private theorem m9abb_06bb_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 2
      48 1
      533 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 2
      48 1
      384 64 (m9abb_06bb_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_239 <|
  hr
private theorem m9abb_06bb_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 2
      48 1
      2005 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 2
      48 1
      533 64 (m9abb_06bb_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_299 <|
  hr
private theorem m9abb_06bb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 2
      48 1
      2005 64 m9abb_06bb_od2_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od2_309 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9abb_06bb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 2
      48 1
      3 1 m9abb_06bb_od2_boxes = true :=
  m9abb_06bb_od2_ok_s0 <|
  m9abb_06bb_od2_ok_s1 <|
  m9abb_06bb_od2_ok_s2 <|
  m9abb_06bb_od2_ok_s3 <|
  m9abb_06bb_od2_ok_s4 <|
  m9abb_06bb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
