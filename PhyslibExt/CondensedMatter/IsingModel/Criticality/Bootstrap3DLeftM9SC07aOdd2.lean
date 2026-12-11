/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC07aCore

/-!
# Mixed Odd Chunk 2 for `[0.516,0.5165]x[1.3775,1.378]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9sc_07a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sc_07a_od2_0 :
    m9sc_07a_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_1 :
    m9sc_07a_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_2 :
    m9sc_07a_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_3 :
    m9sc_07a_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_4 :
    m9sc_07a_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_5 :
    m9sc_07a_odBoxOk 2
      ⟨54, 55, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_6 :
    m9sc_07a_odBoxOk 2
      ⟨55, 56, 16, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_7 :
    m9sc_07a_odBoxOk 2
      ⟨112, 113, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_8 :
    m9sc_07a_odBoxOk 2
      ⟨226, 227, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_9 :
    m9sc_07a_odBoxOk 2
      ⟨227, 228, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_10 :
    m9sc_07a_odBoxOk 2
      ⟨228, 229, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_11 :
    m9sc_07a_odBoxOk 2
      ⟨229, 230, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_12 :
    m9sc_07a_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_13 :
    m9sc_07a_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_14 :
    m9sc_07a_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_15 :
    m9sc_07a_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_16 :
    m9sc_07a_odBoxOk 2
      ⟨234, 235, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_17 :
    m9sc_07a_odBoxOk 2
      ⟨235, 236, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_18 :
    m9sc_07a_odBoxOk 2
      ⟨236, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_19 :
    m9sc_07a_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_20 :
    m9sc_07a_odBoxOk 2
      ⟨238, 239, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_21 :
    m9sc_07a_odBoxOk 2
      ⟨239, 240, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_22 :
    m9sc_07a_odBoxOk 2
      ⟨240, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_23 :
    m9sc_07a_odBoxOk 2
      ⟨241, 242, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_24 :
    m9sc_07a_odBoxOk 2
      ⟨242, 243, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_25 :
    m9sc_07a_odBoxOk 2
      ⟨243, 244, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_26 :
    m9sc_07a_odBoxOk 2
      ⟨244, 245, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_27 :
    m9sc_07a_odBoxOk 2
      ⟨245, 246, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_28 :
    m9sc_07a_odBoxOk 2
      ⟨246, 247, 64, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_29 :
    m9sc_07a_odBoxOk 2
      ⟨494, 495, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_30 :
    m9sc_07a_odBoxOk 2
      ⟨495, 496, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_31 :
    m9sc_07a_odBoxOk 2
      ⟨496, 497, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_32 :
    m9sc_07a_odBoxOk 2
      ⟨497, 498, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_33 :
    m9sc_07a_odBoxOk 2
      ⟨498, 499, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_34 :
    m9sc_07a_odBoxOk 2
      ⟨499, 500, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_35 :
    m9sc_07a_odBoxOk 2
      ⟨500, 501, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_36 :
    m9sc_07a_odBoxOk 2
      ⟨501, 502, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_37 :
    m9sc_07a_odBoxOk 2
      ⟨502, 503, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_38 :
    m9sc_07a_odBoxOk 2
      ⟨503, 504, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_39 :
    m9sc_07a_odBoxOk 2
      ⟨504, 505, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_40 :
    m9sc_07a_odBoxOk 2
      ⟨505, 506, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_41 :
    m9sc_07a_odBoxOk 2
      ⟨506, 507, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_42 :
    m9sc_07a_odBoxOk 2
      ⟨507, 508, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_43 :
    m9sc_07a_odBoxOk 2
      ⟨508, 509, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_44 :
    m9sc_07a_odBoxOk 2
      ⟨509, 510, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_45 :
    m9sc_07a_odBoxOk 2
      ⟨510, 511, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_46 :
    m9sc_07a_odBoxOk 2
      ⟨511, 512, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_47 :
    m9sc_07a_odBoxOk 2
      ⟨512, 513, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_48 :
    m9sc_07a_odBoxOk 2
      ⟨513, 514, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_49 :
    m9sc_07a_odBoxOk 2
      ⟨514, 515, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_50 :
    m9sc_07a_odBoxOk 2
      ⟨515, 516, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_51 :
    m9sc_07a_odBoxOk 2
      ⟨516, 517, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_52 :
    m9sc_07a_odBoxOk 2
      ⟨517, 518, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_53 :
    m9sc_07a_odBoxOk 2
      ⟨518, 519, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_54 :
    m9sc_07a_odBoxOk 2
      ⟨519, 520, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_55 :
    m9sc_07a_odBoxOk 2
      ⟨520, 521, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_56 :
    m9sc_07a_odBoxOk 2
      ⟨521, 522, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_57 :
    m9sc_07a_odBoxOk 2
      ⟨522, 523, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_58 :
    m9sc_07a_odBoxOk 2
      ⟨523, 524, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_59 :
    m9sc_07a_odBoxOk 2
      ⟨524, 525, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_60 :
    m9sc_07a_odBoxOk 2
      ⟨525, 526, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_61 :
    m9sc_07a_odBoxOk 2
      ⟨263, 264, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_62 :
    m9sc_07a_odBoxOk 2
      ⟨264, 265, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_63 :
    m9sc_07a_odBoxOk 2
      ⟨265, 266, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_64 :
    m9sc_07a_odBoxOk 2
      ⟨266, 267, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_65 :
    m9sc_07a_odBoxOk 2
      ⟨267, 268, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_66 :
    m9sc_07a_odBoxOk 2
      ⟨268, 269, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_67 :
    m9sc_07a_odBoxOk 2
      ⟨269, 270, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_68 :
    m9sc_07a_odBoxOk 2
      ⟨270, 271, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_69 :
    m9sc_07a_odBoxOk 2
      ⟨271, 272, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_70 :
    m9sc_07a_odBoxOk 2
      ⟨272, 273, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_71 :
    m9sc_07a_odBoxOk 2
      ⟨273, 274, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_72 :
    m9sc_07a_odBoxOk 2
      ⟨274, 275, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_73 :
    m9sc_07a_odBoxOk 2
      ⟨275, 276, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_74 :
    m9sc_07a_odBoxOk 2
      ⟨276, 277, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_75 :
    m9sc_07a_odBoxOk 2
      ⟨277, 278, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_76 :
    m9sc_07a_odBoxOk 2
      ⟨278, 279, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_77 :
    m9sc_07a_odBoxOk 2
      ⟨279, 280, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_78 :
    m9sc_07a_odBoxOk 2
      ⟨280, 281, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_79 :
    m9sc_07a_odBoxOk 2
      ⟨281, 282, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_80 :
    m9sc_07a_odBoxOk 2
      ⟨282, 283, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_81 :
    m9sc_07a_odBoxOk 2
      ⟨283, 284, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_82 :
    m9sc_07a_odBoxOk 2
      ⟨284, 285, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_83 :
    m9sc_07a_odBoxOk 2
      ⟨285, 286, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_84 :
    m9sc_07a_odBoxOk 2
      ⟨286, 287, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_85 :
    m9sc_07a_odBoxOk 2
      ⟨287, 288, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_86 :
    m9sc_07a_odBoxOk 2
      ⟨288, 289, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_87 :
    m9sc_07a_odBoxOk 2
      ⟨289, 290, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_88 :
    m9sc_07a_odBoxOk 2
      ⟨290, 291, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_89 :
    m9sc_07a_odBoxOk 2
      ⟨291, 292, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_90 :
    m9sc_07a_odBoxOk 2
      ⟨292, 293, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_91 :
    m9sc_07a_odBoxOk 2
      ⟨293, 294, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_92 :
    m9sc_07a_odBoxOk 2
      ⟨294, 295, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_93 :
    m9sc_07a_odBoxOk 2
      ⟨295, 296, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_94 :
    m9sc_07a_odBoxOk 2
      ⟨296, 297, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_95 :
    m9sc_07a_odBoxOk 2
      ⟨297, 298, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_96 :
    m9sc_07a_odBoxOk 2
      ⟨298, 299, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_97 :
    m9sc_07a_odBoxOk 2
      ⟨299, 300, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_98 :
    m9sc_07a_odBoxOk 2
      ⟨300, 301, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_99 :
    m9sc_07a_odBoxOk 2
      ⟨301, 302, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_100 :
    m9sc_07a_odBoxOk 2
      ⟨302, 303, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_101 :
    m9sc_07a_odBoxOk 2
      ⟨303, 304, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_102 :
    m9sc_07a_odBoxOk 2
      ⟨304, 305, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_103 :
    m9sc_07a_odBoxOk 2
      ⟨305, 306, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_104 :
    m9sc_07a_odBoxOk 2
      ⟨306, 307, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_105 :
    m9sc_07a_odBoxOk 2
      ⟨307, 308, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_106 :
    m9sc_07a_odBoxOk 2
      ⟨308, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_107 :
    m9sc_07a_odBoxOk 2
      ⟨309, 310, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_108 :
    m9sc_07a_odBoxOk 2
      ⟨310, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_109 :
    m9sc_07a_odBoxOk 2
      ⟨311, 312, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_110 :
    m9sc_07a_odBoxOk 2
      ⟨312, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_111 :
    m9sc_07a_odBoxOk 2
      ⟨313, 314, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_112 :
    m9sc_07a_odBoxOk 2
      ⟨314, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_113 :
    m9sc_07a_odBoxOk 2
      ⟨315, 316, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_114 :
    m9sc_07a_odBoxOk 2
      ⟨316, 317, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_115 :
    m9sc_07a_odBoxOk 2
      ⟨317, 318, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_116 :
    m9sc_07a_odBoxOk 2
      ⟨318, 319, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_117 :
    m9sc_07a_odBoxOk 2
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_118 :
    m9sc_07a_odBoxOk 2
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_119 :
    m9sc_07a_odBoxOk 2
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_120 :
    m9sc_07a_odBoxOk 2
      ⟨322, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_121 :
    m9sc_07a_odBoxOk 2
      ⟨323, 324, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_122 :
    m9sc_07a_odBoxOk 2
      ⟨324, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_123 :
    m9sc_07a_odBoxOk 2
      ⟨325, 326, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_124 :
    m9sc_07a_odBoxOk 2
      ⟨326, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_125 :
    m9sc_07a_odBoxOk 2
      ⟨327, 328, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_126 :
    m9sc_07a_odBoxOk 2
      ⟨328, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_127 :
    m9sc_07a_odBoxOk 2
      ⟨329, 330, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_128 :
    m9sc_07a_odBoxOk 2
      ⟨330, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_129 :
    m9sc_07a_odBoxOk 2
      ⟨331, 332, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_130 :
    m9sc_07a_odBoxOk 2
      ⟨332, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_131 :
    m9sc_07a_odBoxOk 2
      ⟨333, 334, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_132 :
    m9sc_07a_odBoxOk 2
      ⟨334, 335, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_133 :
    m9sc_07a_odBoxOk 2
      ⟨335, 336, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_134 :
    m9sc_07a_odBoxOk 2
      ⟨336, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_135 :
    m9sc_07a_odBoxOk 2
      ⟨337, 338, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_136 :
    m9sc_07a_odBoxOk 2
      ⟨169, 170, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_137 :
    m9sc_07a_odBoxOk 2
      ⟨170, 171, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_138 :
    m9sc_07a_odBoxOk 2
      ⟨171, 172, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_139 :
    m9sc_07a_odBoxOk 2
      ⟨172, 173, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_140 :
    m9sc_07a_odBoxOk 2
      ⟨173, 174, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_141 :
    m9sc_07a_odBoxOk 2
      ⟨174, 175, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_142 :
    m9sc_07a_odBoxOk 2
      ⟨175, 176, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_143 :
    m9sc_07a_odBoxOk 2
      ⟨176, 177, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_144 :
    m9sc_07a_odBoxOk 2
      ⟨177, 178, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_145 :
    m9sc_07a_odBoxOk 2
      ⟨178, 179, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_146 :
    m9sc_07a_odBoxOk 2
      ⟨179, 180, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_147 :
    m9sc_07a_odBoxOk 2
      ⟨180, 181, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_148 :
    m9sc_07a_odBoxOk 2
      ⟨181, 182, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_149 :
    m9sc_07a_odBoxOk 2
      ⟨182, 183, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_150 :
    m9sc_07a_odBoxOk 2
      ⟨183, 184, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_151 :
    m9sc_07a_odBoxOk 2
      ⟨184, 185, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_152 :
    m9sc_07a_odBoxOk 2
      ⟨185, 186, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_153 :
    m9sc_07a_odBoxOk 2
      ⟨186, 187, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_154 :
    m9sc_07a_odBoxOk 2
      ⟨187, 188, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_155 :
    m9sc_07a_odBoxOk 2
      ⟨188, 189, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_156 :
    m9sc_07a_odBoxOk 2
      ⟨189, 190, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_157 :
    m9sc_07a_odBoxOk 2
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_158 :
    m9sc_07a_odBoxOk 2
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_159 :
    m9sc_07a_odBoxOk 2
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_160 :
    m9sc_07a_odBoxOk 2
      ⟨193, 194, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_161 :
    m9sc_07a_odBoxOk 2
      ⟨194, 195, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_162 :
    m9sc_07a_odBoxOk 2
      ⟨195, 196, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_163 :
    m9sc_07a_odBoxOk 2
      ⟨196, 197, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_164 :
    m9sc_07a_odBoxOk 2
      ⟨197, 198, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_165 :
    m9sc_07a_odBoxOk 2
      ⟨198, 199, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_166 :
    m9sc_07a_odBoxOk 2
      ⟨199, 200, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_167 :
    m9sc_07a_odBoxOk 2
      ⟨200, 201, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_168 :
    m9sc_07a_odBoxOk 2
      ⟨201, 202, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_169 :
    m9sc_07a_odBoxOk 2
      ⟨202, 203, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_170 :
    m9sc_07a_odBoxOk 2
      ⟨203, 204, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_171 :
    m9sc_07a_odBoxOk 2
      ⟨204, 205, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_172 :
    m9sc_07a_odBoxOk 2
      ⟨205, 206, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_173 :
    m9sc_07a_odBoxOk 2
      ⟨206, 207, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_174 :
    m9sc_07a_odBoxOk 2
      ⟨207, 208, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_175 :
    m9sc_07a_odBoxOk 2
      ⟨208, 209, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_176 :
    m9sc_07a_odBoxOk 2
      ⟨209, 210, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_177 :
    m9sc_07a_odBoxOk 2
      ⟨210, 211, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_178 :
    m9sc_07a_odBoxOk 2
      ⟨211, 212, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_179 :
    m9sc_07a_odBoxOk 2
      ⟨212, 213, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_180 :
    m9sc_07a_odBoxOk 2
      ⟨213, 214, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_181 :
    m9sc_07a_odBoxOk 2
      ⟨214, 215, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_182 :
    m9sc_07a_odBoxOk 2
      ⟨215, 216, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_183 :
    m9sc_07a_odBoxOk 2
      ⟨216, 217, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_184 :
    m9sc_07a_odBoxOk 2
      ⟨217, 218, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_185 :
    m9sc_07a_odBoxOk 2
      ⟨218, 219, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_186 :
    m9sc_07a_odBoxOk 2
      ⟨219, 220, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_187 :
    m9sc_07a_odBoxOk 2
      ⟨220, 221, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_188 :
    m9sc_07a_odBoxOk 2
      ⟨221, 222, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_189 :
    m9sc_07a_odBoxOk 2
      ⟨222, 223, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_190 :
    m9sc_07a_odBoxOk 2
      ⟨223, 224, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_191 :
    m9sc_07a_odBoxOk 2
      ⟨224, 225, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_192 :
    m9sc_07a_odBoxOk 2
      ⟨225, 226, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_193 :
    m9sc_07a_odBoxOk 2
      ⟨226, 227, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_194 :
    m9sc_07a_odBoxOk 2
      ⟨227, 228, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_195 :
    m9sc_07a_odBoxOk 2
      ⟨228, 229, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_196 :
    m9sc_07a_odBoxOk 2
      ⟨229, 230, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_197 :
    m9sc_07a_odBoxOk 2
      ⟨230, 231, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_198 :
    m9sc_07a_odBoxOk 2
      ⟨231, 232, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_199 :
    m9sc_07a_odBoxOk 2
      ⟨232, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_200 :
    m9sc_07a_odBoxOk 2
      ⟨233, 234, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_201 :
    m9sc_07a_odBoxOk 2
      ⟨234, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_202 :
    m9sc_07a_odBoxOk 2
      ⟨235, 236, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_203 :
    m9sc_07a_odBoxOk 2
      ⟨236, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_204 :
    m9sc_07a_odBoxOk 2
      ⟨237, 239, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_205 :
    m9sc_07a_odBoxOk 2
      ⟨239, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_206 :
    m9sc_07a_odBoxOk 2
      ⟨241, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_207 :
    m9sc_07a_odBoxOk 2
      ⟨243, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_208 :
    m9sc_07a_odBoxOk 2
      ⟨245, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_209 :
    m9sc_07a_odBoxOk 2
      ⟨247, 249, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_210 :
    m9sc_07a_odBoxOk 2
      ⟨249, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_211 :
    m9sc_07a_odBoxOk 2
      ⟨251, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_212 :
    m9sc_07a_odBoxOk 2
      ⟨253, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_213 :
    m9sc_07a_odBoxOk 2
      ⟨255, 257, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_214 :
    m9sc_07a_odBoxOk 2
      ⟨257, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_215 :
    m9sc_07a_odBoxOk 2
      ⟨259, 261, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_216 :
    m9sc_07a_odBoxOk 2
      ⟨261, 263, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_217 :
    m9sc_07a_odBoxOk 2
      ⟨263, 265, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_218 :
    m9sc_07a_odBoxOk 2
      ⟨265, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_219 :
    m9sc_07a_odBoxOk 2
      ⟨267, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_220 :
    m9sc_07a_odBoxOk 2
      ⟨269, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_221 :
    m9sc_07a_odBoxOk 2
      ⟨271, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_222 :
    m9sc_07a_odBoxOk 2
      ⟨275, 279, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_223 :
    m9sc_07a_odBoxOk 2
      ⟨279, 283, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_224 :
    m9sc_07a_odBoxOk 2
      ⟨283, 287, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_225 :
    m9sc_07a_odBoxOk 2
      ⟨287, 291, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_226 :
    m9sc_07a_odBoxOk 2
      ⟨291, 295, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_227 :
    m9sc_07a_odBoxOk 2
      ⟨295, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_228 :
    m9sc_07a_odBoxOk 2
      ⟨299, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_229 :
    m9sc_07a_odBoxOk 2
      ⟨303, 307, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_230 :
    m9sc_07a_odBoxOk 2
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_231 :
    m9sc_07a_odBoxOk 2
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_232 :
    m9sc_07a_odBoxOk 2
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_233 :
    m9sc_07a_odBoxOk 2
      ⟨319, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_234 :
    m9sc_07a_odBoxOk 2
      ⟨323, 327, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_235 :
    m9sc_07a_odBoxOk 2
      ⟨327, 331, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_236 :
    m9sc_07a_odBoxOk 2
      ⟨331, 335, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_237 :
    m9sc_07a_odBoxOk 2
      ⟨335, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_238 :
    m9sc_07a_odBoxOk 2
      ⟨343, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_239 :
    m9sc_07a_odBoxOk 2
      ⟨351, 359, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_240 :
    m9sc_07a_odBoxOk 2
      ⟨359, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_241 :
    m9sc_07a_odBoxOk 2
      ⟨367, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_242 :
    m9sc_07a_odBoxOk 2
      ⟨375, 383, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_243 :
    m9sc_07a_odBoxOk 2
      ⟨383, 391, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_244 :
    m9sc_07a_odBoxOk 2
      ⟨391, 399, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_245 :
    m9sc_07a_odBoxOk 2
      ⟨399, 407, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_246 :
    m9sc_07a_odBoxOk 2
      ⟨407, 415, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_247 :
    m9sc_07a_odBoxOk 2
      ⟨415, 423, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_248 :
    m9sc_07a_odBoxOk 2
      ⟨423, 431, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_249 :
    m9sc_07a_odBoxOk 2
      ⟨431, 439, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_250 :
    m9sc_07a_odBoxOk 2
      ⟨439, 447, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_251 :
    m9sc_07a_odBoxOk 2
      ⟨447, 455, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_252 :
    m9sc_07a_odBoxOk 2
      ⟨455, 463, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_253 :
    m9sc_07a_odBoxOk 2
      ⟨463, 479, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_254 :
    m9sc_07a_odBoxOk 2
      ⟨479, 495, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_255 :
    m9sc_07a_odBoxOk 2
      ⟨495, 511, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_256 :
    m9sc_07a_odBoxOk 2
      ⟨511, 527, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_257 :
    m9sc_07a_odBoxOk 2
      ⟨527, 543, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_258 :
    m9sc_07a_odBoxOk 2
      ⟨543, 559, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_259 :
    m9sc_07a_odBoxOk 2
      ⟨559, 575, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_260 :
    m9sc_07a_odBoxOk 2
      ⟨575, 591, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_261 :
    m9sc_07a_odBoxOk 2
      ⟨591, 607, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_262 :
    m9sc_07a_odBoxOk 2
      ⟨607, 623, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_263 :
    m9sc_07a_odBoxOk 2
      ⟨623, 639, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_264 :
    m9sc_07a_odBoxOk 2
      ⟨639, 655, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_265 :
    m9sc_07a_odBoxOk 2
      ⟨655, 671, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_266 :
    m9sc_07a_odBoxOk 2
      ⟨671, 687, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_267 :
    m9sc_07a_odBoxOk 2
      ⟨687, 703, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_268 :
    m9sc_07a_odBoxOk 2
      ⟨703, 735, 32, 27, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_269 :
    m9sc_07a_odBoxOk 2
      ⟨735, 767, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_270 :
    m9sc_07a_odBoxOk 2
      ⟨767, 799, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_271 :
    m9sc_07a_odBoxOk 2
      ⟨799, 831, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_272 :
    m9sc_07a_odBoxOk 2
      ⟨831, 863, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_273 :
    m9sc_07a_odBoxOk 2
      ⟨863, 895, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_274 :
    m9sc_07a_odBoxOk 2
      ⟨895, 927, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_275 :
    m9sc_07a_odBoxOk 2
      ⟨927, 959, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_276 :
    m9sc_07a_odBoxOk 2
      ⟨959, 991, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_277 :
    m9sc_07a_odBoxOk 2
      ⟨991, 1023, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_278 :
    m9sc_07a_odBoxOk 2
      ⟨1023, 1055, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_279 :
    m9sc_07a_odBoxOk 2
      ⟨1055, 1087, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_280 :
    m9sc_07a_odBoxOk 2
      ⟨1087, 1119, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_281 :
    m9sc_07a_odBoxOk 2
      ⟨1119, 1151, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_282 :
    m9sc_07a_odBoxOk 2
      ⟨1151, 1183, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_283 :
    m9sc_07a_odBoxOk 2
      ⟨1183, 1247, 32, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_284 :
    m9sc_07a_odBoxOk 2
      ⟨1247, 1311, 32, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_285 :
    m9sc_07a_odBoxOk 2
      ⟨1311, 1375, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_286 :
    m9sc_07a_odBoxOk 2
      ⟨1375, 1439, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_287 :
    m9sc_07a_odBoxOk 2
      ⟨2878, 2975, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_288 :
    m9sc_07a_odBoxOk 2
      ⟨2975, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_07a_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_07a_pPos m9sc_07a_pNeg m9sc_07a_pPosCol m9sc_07a_pNegCol
      1032 1033 2755 2756 2000 2
      48 1
      525 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_07a_pPos m9sc_07a_pNeg m9sc_07a_pPosCol m9sc_07a_pNegCol
      1032 1033 2755 2756 2000 2
      48 1
      3 1 (m9sc_07a_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_59 <|
  hr
private theorem m9sc_07a_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_07a_pPos m9sc_07a_pNeg m9sc_07a_pPosCol m9sc_07a_pNegCol
      1032 1033 2755 2756 2000 2
      48 1
      322 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_07a_pPos m9sc_07a_pNeg m9sc_07a_pPosCol m9sc_07a_pNegCol
      1032 1033 2755 2756 2000 2
      48 1
      525 128 (m9sc_07a_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_119 <|
  hr
private theorem m9sc_07a_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_07a_pPos m9sc_07a_pNeg m9sc_07a_pPosCol m9sc_07a_pNegCol
      1032 1033 2755 2756 2000 2
      48 1
      213 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_07a_pPos m9sc_07a_pNeg m9sc_07a_pPosCol m9sc_07a_pNegCol
      1032 1033 2755 2756 2000 2
      48 1
      322 64 (m9sc_07a_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_179 <|
  hr
private theorem m9sc_07a_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_07a_pPos m9sc_07a_pNeg m9sc_07a_pPosCol m9sc_07a_pNegCol
      1032 1033 2755 2756 2000 2
      48 1
      359 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_07a_pPos m9sc_07a_pNeg m9sc_07a_pPosCol m9sc_07a_pNegCol
      1032 1033 2755 2756 2000 2
      48 1
      213 32 (m9sc_07a_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_239 <|
  hr
private theorem m9sc_07a_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_07a_pPos m9sc_07a_pNeg m9sc_07a_pPosCol m9sc_07a_pNegCol
      1032 1033 2755 2756 2000 2
      48 1
      359 32 m9sc_07a_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_07a_od2_288 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sc_07a_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_07a_pPos m9sc_07a_pNeg m9sc_07a_pPosCol m9sc_07a_pNegCol
      1032 1033 2755 2756 2000 2
      48 1
      3 1 m9sc_07a_od2_boxes = true :=
  m9sc_07a_od2_ok_s0 <|
  m9sc_07a_od2_ok_s1 <|
  m9sc_07a_od2_ok_s2 <|
  m9sc_07a_od2_ok_s3 <|
  m9sc_07a_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
