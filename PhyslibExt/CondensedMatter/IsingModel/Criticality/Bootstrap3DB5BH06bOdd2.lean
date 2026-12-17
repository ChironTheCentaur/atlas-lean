/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH06bCore

/-!
# Mixed Odd Chunk 2 for `[0.51805,0.5184]x[1.389875,1.390688]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b5bh_06b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bh_06b_od2_0 :
    b5bh_06b_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_1 :
    b5bh_06b_odBoxOk 2
      ⟨25, 26, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_2 :
    b5bh_06b_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_3 :
    b5bh_06b_odBoxOk 2
      ⟨53, 54, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_4 :
    b5bh_06b_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_5 :
    b5bh_06b_odBoxOk 2
      ⟨55, 56, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_6 :
    b5bh_06b_odBoxOk 2
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_7 :
    b5bh_06b_odBoxOk 2
      ⟨113, 114, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_8 :
    b5bh_06b_odBoxOk 2
      ⟨114, 115, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_9 :
    b5bh_06b_odBoxOk 2
      ⟨115, 116, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_10 :
    b5bh_06b_odBoxOk 2
      ⟨116, 117, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_11 :
    b5bh_06b_odBoxOk 2
      ⟨117, 118, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_12 :
    b5bh_06b_odBoxOk 2
      ⟨118, 119, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_13 :
    b5bh_06b_odBoxOk 2
      ⟨238, 239, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_14 :
    b5bh_06b_odBoxOk 2
      ⟨239, 240, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_15 :
    b5bh_06b_odBoxOk 2
      ⟨240, 241, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_16 :
    b5bh_06b_odBoxOk 2
      ⟨241, 242, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_17 :
    b5bh_06b_odBoxOk 2
      ⟨242, 243, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_18 :
    b5bh_06b_odBoxOk 2
      ⟨243, 244, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_19 :
    b5bh_06b_odBoxOk 2
      ⟨244, 245, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_20 :
    b5bh_06b_odBoxOk 2
      ⟨245, 246, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_21 :
    b5bh_06b_odBoxOk 2
      ⟨246, 247, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_22 :
    b5bh_06b_odBoxOk 2
      ⟨247, 248, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_23 :
    b5bh_06b_odBoxOk 2
      ⟨248, 249, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_24 :
    b5bh_06b_odBoxOk 2
      ⟨249, 250, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_25 :
    b5bh_06b_odBoxOk 2
      ⟨250, 251, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_26 :
    b5bh_06b_odBoxOk 2
      ⟨502, 503, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_27 :
    b5bh_06b_odBoxOk 2
      ⟨503, 504, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_28 :
    b5bh_06b_odBoxOk 2
      ⟨504, 505, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_29 :
    b5bh_06b_odBoxOk 2
      ⟨505, 506, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_30 :
    b5bh_06b_odBoxOk 2
      ⟨506, 507, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_31 :
    b5bh_06b_odBoxOk 2
      ⟨507, 508, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_32 :
    b5bh_06b_odBoxOk 2
      ⟨508, 509, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_33 :
    b5bh_06b_odBoxOk 2
      ⟨509, 510, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_34 :
    b5bh_06b_odBoxOk 2
      ⟨510, 511, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_35 :
    b5bh_06b_odBoxOk 2
      ⟨511, 512, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_36 :
    b5bh_06b_odBoxOk 2
      ⟨512, 513, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_37 :
    b5bh_06b_odBoxOk 2
      ⟨513, 514, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_38 :
    b5bh_06b_odBoxOk 2
      ⟨514, 515, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_39 :
    b5bh_06b_odBoxOk 2
      ⟨515, 516, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_40 :
    b5bh_06b_odBoxOk 2
      ⟨516, 517, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_41 :
    b5bh_06b_odBoxOk 2
      ⟨517, 518, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_42 :
    b5bh_06b_odBoxOk 2
      ⟨518, 519, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_43 :
    b5bh_06b_odBoxOk 2
      ⟨519, 520, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_44 :
    b5bh_06b_odBoxOk 2
      ⟨520, 521, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_45 :
    b5bh_06b_odBoxOk 2
      ⟨521, 522, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_46 :
    b5bh_06b_odBoxOk 2
      ⟨522, 523, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_47 :
    b5bh_06b_odBoxOk 2
      ⟨523, 524, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_48 :
    b5bh_06b_odBoxOk 2
      ⟨524, 525, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_49 :
    b5bh_06b_odBoxOk 2
      ⟨525, 526, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_50 :
    b5bh_06b_odBoxOk 2
      ⟨526, 527, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_51 :
    b5bh_06b_odBoxOk 2
      ⟨527, 528, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_52 :
    b5bh_06b_odBoxOk 2
      ⟨528, 529, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_53 :
    b5bh_06b_odBoxOk 2
      ⟨529, 530, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_54 :
    b5bh_06b_odBoxOk 2
      ⟨265, 266, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_55 :
    b5bh_06b_odBoxOk 2
      ⟨266, 267, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_56 :
    b5bh_06b_odBoxOk 2
      ⟨267, 268, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_57 :
    b5bh_06b_odBoxOk 2
      ⟨268, 269, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_58 :
    b5bh_06b_odBoxOk 2
      ⟨269, 270, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_59 :
    b5bh_06b_odBoxOk 2
      ⟨270, 271, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_60 :
    b5bh_06b_odBoxOk 2
      ⟨271, 272, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_61 :
    b5bh_06b_odBoxOk 2
      ⟨272, 273, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_62 :
    b5bh_06b_odBoxOk 2
      ⟨273, 274, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_63 :
    b5bh_06b_odBoxOk 2
      ⟨274, 275, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_64 :
    b5bh_06b_odBoxOk 2
      ⟨275, 276, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_65 :
    b5bh_06b_odBoxOk 2
      ⟨276, 277, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_66 :
    b5bh_06b_odBoxOk 2
      ⟨277, 278, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_67 :
    b5bh_06b_odBoxOk 2
      ⟨278, 279, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_68 :
    b5bh_06b_odBoxOk 2
      ⟨279, 280, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_69 :
    b5bh_06b_odBoxOk 2
      ⟨280, 281, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_70 :
    b5bh_06b_odBoxOk 2
      ⟨281, 282, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_71 :
    b5bh_06b_odBoxOk 2
      ⟨282, 283, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_72 :
    b5bh_06b_odBoxOk 2
      ⟨283, 284, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_73 :
    b5bh_06b_odBoxOk 2
      ⟨284, 285, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_74 :
    b5bh_06b_odBoxOk 2
      ⟨285, 286, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_75 :
    b5bh_06b_odBoxOk 2
      ⟨286, 287, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_76 :
    b5bh_06b_odBoxOk 2
      ⟨287, 288, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_77 :
    b5bh_06b_odBoxOk 2
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_78 :
    b5bh_06b_odBoxOk 2
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_79 :
    b5bh_06b_odBoxOk 2
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_80 :
    b5bh_06b_odBoxOk 2
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_81 :
    b5bh_06b_odBoxOk 2
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_82 :
    b5bh_06b_odBoxOk 2
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_83 :
    b5bh_06b_odBoxOk 2
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_84 :
    b5bh_06b_odBoxOk 2
      ⟨295, 296, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_85 :
    b5bh_06b_odBoxOk 2
      ⟨296, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_86 :
    b5bh_06b_odBoxOk 2
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_87 :
    b5bh_06b_odBoxOk 2
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_88 :
    b5bh_06b_odBoxOk 2
      ⟨299, 300, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_89 :
    b5bh_06b_odBoxOk 2
      ⟨300, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_90 :
    b5bh_06b_odBoxOk 2
      ⟨301, 302, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_91 :
    b5bh_06b_odBoxOk 2
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_92 :
    b5bh_06b_odBoxOk 2
      ⟨303, 304, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_93 :
    b5bh_06b_odBoxOk 2
      ⟨304, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_94 :
    b5bh_06b_odBoxOk 2
      ⟨305, 306, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_95 :
    b5bh_06b_odBoxOk 2
      ⟨306, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_96 :
    b5bh_06b_odBoxOk 2
      ⟨307, 308, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_97 :
    b5bh_06b_odBoxOk 2
      ⟨308, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_98 :
    b5bh_06b_odBoxOk 2
      ⟨309, 310, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_99 :
    b5bh_06b_odBoxOk 2
      ⟨310, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_100 :
    b5bh_06b_odBoxOk 2
      ⟨311, 312, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_101 :
    b5bh_06b_odBoxOk 2
      ⟨312, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_102 :
    b5bh_06b_odBoxOk 2
      ⟨313, 314, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_103 :
    b5bh_06b_odBoxOk 2
      ⟨314, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_104 :
    b5bh_06b_odBoxOk 2
      ⟨315, 316, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_105 :
    b5bh_06b_odBoxOk 2
      ⟨316, 317, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_106 :
    b5bh_06b_odBoxOk 2
      ⟨317, 318, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_107 :
    b5bh_06b_odBoxOk 2
      ⟨318, 319, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_108 :
    b5bh_06b_odBoxOk 2
      ⟨319, 320, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_109 :
    b5bh_06b_odBoxOk 2
      ⟨320, 321, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_110 :
    b5bh_06b_odBoxOk 2
      ⟨321, 322, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_111 :
    b5bh_06b_odBoxOk 2
      ⟨322, 323, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_112 :
    b5bh_06b_odBoxOk 2
      ⟨323, 324, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_113 :
    b5bh_06b_odBoxOk 2
      ⟨324, 325, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_114 :
    b5bh_06b_odBoxOk 2
      ⟨325, 326, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_115 :
    b5bh_06b_odBoxOk 2
      ⟨326, 327, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_116 :
    b5bh_06b_odBoxOk 2
      ⟨327, 328, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_117 :
    b5bh_06b_odBoxOk 2
      ⟨328, 329, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_118 :
    b5bh_06b_odBoxOk 2
      ⟨329, 330, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_119 :
    b5bh_06b_odBoxOk 2
      ⟨330, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_120 :
    b5bh_06b_odBoxOk 2
      ⟨331, 332, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_121 :
    b5bh_06b_odBoxOk 2
      ⟨332, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_122 :
    b5bh_06b_odBoxOk 2
      ⟨333, 334, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_123 :
    b5bh_06b_odBoxOk 2
      ⟨334, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_124 :
    b5bh_06b_odBoxOk 2
      ⟨335, 336, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_125 :
    b5bh_06b_odBoxOk 2
      ⟨336, 337, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_126 :
    b5bh_06b_odBoxOk 2
      ⟨337, 338, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_127 :
    b5bh_06b_odBoxOk 2
      ⟨338, 339, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_128 :
    b5bh_06b_odBoxOk 2
      ⟨339, 340, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_129 :
    b5bh_06b_odBoxOk 2
      ⟨340, 341, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_130 :
    b5bh_06b_odBoxOk 2
      ⟨341, 342, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_131 :
    b5bh_06b_odBoxOk 2
      ⟨342, 343, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_132 :
    b5bh_06b_odBoxOk 2
      ⟨343, 344, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_133 :
    b5bh_06b_odBoxOk 2
      ⟨344, 345, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_134 :
    b5bh_06b_odBoxOk 2
      ⟨345, 346, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_135 :
    b5bh_06b_odBoxOk 2
      ⟨346, 347, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_136 :
    b5bh_06b_odBoxOk 2
      ⟨347, 348, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_137 :
    b5bh_06b_odBoxOk 2
      ⟨348, 349, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_138 :
    b5bh_06b_odBoxOk 2
      ⟨349, 350, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_139 :
    b5bh_06b_odBoxOk 2
      ⟨350, 351, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_140 :
    b5bh_06b_odBoxOk 2
      ⟨351, 352, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_141 :
    b5bh_06b_odBoxOk 2
      ⟨352, 353, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_142 :
    b5bh_06b_odBoxOk 2
      ⟨353, 354, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_143 :
    b5bh_06b_odBoxOk 2
      ⟨354, 355, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_144 :
    b5bh_06b_odBoxOk 2
      ⟨355, 356, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_145 :
    b5bh_06b_odBoxOk 2
      ⟨356, 357, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_146 :
    b5bh_06b_odBoxOk 2
      ⟨357, 358, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_147 :
    b5bh_06b_odBoxOk 2
      ⟨358, 359, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_148 :
    b5bh_06b_odBoxOk 2
      ⟨359, 360, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_149 :
    b5bh_06b_odBoxOk 2
      ⟨360, 361, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_150 :
    b5bh_06b_odBoxOk 2
      ⟨361, 362, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_151 :
    b5bh_06b_odBoxOk 2
      ⟨181, 182, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_152 :
    b5bh_06b_odBoxOk 2
      ⟨182, 183, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_153 :
    b5bh_06b_odBoxOk 2
      ⟨183, 184, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_154 :
    b5bh_06b_odBoxOk 2
      ⟨184, 185, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_155 :
    b5bh_06b_odBoxOk 2
      ⟨185, 186, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_156 :
    b5bh_06b_odBoxOk 2
      ⟨186, 187, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_157 :
    b5bh_06b_odBoxOk 2
      ⟨187, 188, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_158 :
    b5bh_06b_odBoxOk 2
      ⟨188, 189, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_159 :
    b5bh_06b_odBoxOk 2
      ⟨189, 190, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_160 :
    b5bh_06b_odBoxOk 2
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_161 :
    b5bh_06b_odBoxOk 2
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_162 :
    b5bh_06b_odBoxOk 2
      ⟨192, 193, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_163 :
    b5bh_06b_odBoxOk 2
      ⟨193, 194, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_164 :
    b5bh_06b_odBoxOk 2
      ⟨194, 195, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_165 :
    b5bh_06b_odBoxOk 2
      ⟨195, 196, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_166 :
    b5bh_06b_odBoxOk 2
      ⟨196, 197, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_167 :
    b5bh_06b_odBoxOk 2
      ⟨197, 198, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_168 :
    b5bh_06b_odBoxOk 2
      ⟨198, 199, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_169 :
    b5bh_06b_odBoxOk 2
      ⟨199, 200, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_170 :
    b5bh_06b_odBoxOk 2
      ⟨200, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_171 :
    b5bh_06b_odBoxOk 2
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_172 :
    b5bh_06b_odBoxOk 2
      ⟨202, 203, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_173 :
    b5bh_06b_odBoxOk 2
      ⟨203, 204, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_174 :
    b5bh_06b_odBoxOk 2
      ⟨204, 205, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_175 :
    b5bh_06b_odBoxOk 2
      ⟨205, 206, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_176 :
    b5bh_06b_odBoxOk 2
      ⟨206, 207, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_177 :
    b5bh_06b_odBoxOk 2
      ⟨207, 208, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_178 :
    b5bh_06b_odBoxOk 2
      ⟨208, 209, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_179 :
    b5bh_06b_odBoxOk 2
      ⟨209, 210, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_180 :
    b5bh_06b_odBoxOk 2
      ⟨210, 211, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_181 :
    b5bh_06b_odBoxOk 2
      ⟨211, 212, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_182 :
    b5bh_06b_odBoxOk 2
      ⟨212, 213, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_183 :
    b5bh_06b_odBoxOk 2
      ⟨213, 214, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_184 :
    b5bh_06b_odBoxOk 2
      ⟨214, 215, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_185 :
    b5bh_06b_odBoxOk 2
      ⟨215, 216, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_186 :
    b5bh_06b_odBoxOk 2
      ⟨216, 217, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_187 :
    b5bh_06b_odBoxOk 2
      ⟨217, 218, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_188 :
    b5bh_06b_odBoxOk 2
      ⟨218, 219, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_189 :
    b5bh_06b_odBoxOk 2
      ⟨219, 220, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_190 :
    b5bh_06b_odBoxOk 2
      ⟨220, 221, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_191 :
    b5bh_06b_odBoxOk 2
      ⟨221, 222, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_192 :
    b5bh_06b_odBoxOk 2
      ⟨222, 223, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_193 :
    b5bh_06b_odBoxOk 2
      ⟨223, 224, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_194 :
    b5bh_06b_odBoxOk 2
      ⟨224, 225, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_195 :
    b5bh_06b_odBoxOk 2
      ⟨225, 226, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_196 :
    b5bh_06b_odBoxOk 2
      ⟨226, 227, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_197 :
    b5bh_06b_odBoxOk 2
      ⟨227, 228, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_198 :
    b5bh_06b_odBoxOk 2
      ⟨228, 229, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_199 :
    b5bh_06b_odBoxOk 2
      ⟨229, 230, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_200 :
    b5bh_06b_odBoxOk 2
      ⟨230, 231, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_201 :
    b5bh_06b_odBoxOk 2
      ⟨231, 232, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_202 :
    b5bh_06b_odBoxOk 2
      ⟨232, 233, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_203 :
    b5bh_06b_odBoxOk 2
      ⟨233, 234, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_204 :
    b5bh_06b_odBoxOk 2
      ⟨234, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_205 :
    b5bh_06b_odBoxOk 2
      ⟨235, 236, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_206 :
    b5bh_06b_odBoxOk 2
      ⟨236, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_207 :
    b5bh_06b_odBoxOk 2
      ⟨237, 238, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_208 :
    b5bh_06b_odBoxOk 2
      ⟨238, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_209 :
    b5bh_06b_odBoxOk 2
      ⟨239, 241, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_210 :
    b5bh_06b_odBoxOk 2
      ⟨241, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_211 :
    b5bh_06b_odBoxOk 2
      ⟨243, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_212 :
    b5bh_06b_odBoxOk 2
      ⟨245, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_213 :
    b5bh_06b_odBoxOk 2
      ⟨247, 249, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_214 :
    b5bh_06b_odBoxOk 2
      ⟨249, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_215 :
    b5bh_06b_odBoxOk 2
      ⟨251, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_216 :
    b5bh_06b_odBoxOk 2
      ⟨253, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_217 :
    b5bh_06b_odBoxOk 2
      ⟨255, 257, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_218 :
    b5bh_06b_odBoxOk 2
      ⟨257, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_219 :
    b5bh_06b_odBoxOk 2
      ⟨259, 261, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_220 :
    b5bh_06b_odBoxOk 2
      ⟨261, 263, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_221 :
    b5bh_06b_odBoxOk 2
      ⟨263, 265, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_222 :
    b5bh_06b_odBoxOk 2
      ⟨265, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_223 :
    b5bh_06b_odBoxOk 2
      ⟨267, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_224 :
    b5bh_06b_odBoxOk 2
      ⟨269, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_225 :
    b5bh_06b_odBoxOk 2
      ⟨271, 273, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_226 :
    b5bh_06b_odBoxOk 2
      ⟨273, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_227 :
    b5bh_06b_odBoxOk 2
      ⟨275, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_228 :
    b5bh_06b_odBoxOk 2
      ⟨277, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_229 :
    b5bh_06b_odBoxOk 2
      ⟨279, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_230 :
    b5bh_06b_odBoxOk 2
      ⟨281, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_231 :
    b5bh_06b_odBoxOk 2
      ⟨283, 287, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_232 :
    b5bh_06b_odBoxOk 2
      ⟨287, 291, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_233 :
    b5bh_06b_odBoxOk 2
      ⟨291, 295, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_234 :
    b5bh_06b_odBoxOk 2
      ⟨295, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_235 :
    b5bh_06b_odBoxOk 2
      ⟨299, 303, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_236 :
    b5bh_06b_odBoxOk 2
      ⟨303, 307, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_237 :
    b5bh_06b_odBoxOk 2
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_238 :
    b5bh_06b_odBoxOk 2
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_239 :
    b5bh_06b_odBoxOk 2
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_240 :
    b5bh_06b_odBoxOk 2
      ⟨319, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_241 :
    b5bh_06b_odBoxOk 2
      ⟨323, 327, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_242 :
    b5bh_06b_odBoxOk 2
      ⟨327, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_243 :
    b5bh_06b_odBoxOk 2
      ⟨331, 335, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_244 :
    b5bh_06b_odBoxOk 2
      ⟨335, 339, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_245 :
    b5bh_06b_odBoxOk 2
      ⟨339, 343, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_246 :
    b5bh_06b_odBoxOk 2
      ⟨343, 347, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_247 :
    b5bh_06b_odBoxOk 2
      ⟨347, 351, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_248 :
    b5bh_06b_odBoxOk 2
      ⟨351, 355, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_249 :
    b5bh_06b_odBoxOk 2
      ⟨355, 359, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_250 :
    b5bh_06b_odBoxOk 2
      ⟨359, 367, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_251 :
    b5bh_06b_odBoxOk 2
      ⟨367, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_252 :
    b5bh_06b_odBoxOk 2
      ⟨375, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_253 :
    b5bh_06b_odBoxOk 2
      ⟨383, 391, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_254 :
    b5bh_06b_odBoxOk 2
      ⟨391, 399, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_255 :
    b5bh_06b_odBoxOk 2
      ⟨399, 407, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_256 :
    b5bh_06b_odBoxOk 2
      ⟨407, 415, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_257 :
    b5bh_06b_odBoxOk 2
      ⟨415, 423, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_258 :
    b5bh_06b_odBoxOk 2
      ⟨423, 431, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_259 :
    b5bh_06b_odBoxOk 2
      ⟨431, 439, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_260 :
    b5bh_06b_odBoxOk 2
      ⟨439, 447, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_261 :
    b5bh_06b_odBoxOk 2
      ⟨447, 455, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_262 :
    b5bh_06b_odBoxOk 2
      ⟨455, 463, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_263 :
    b5bh_06b_odBoxOk 2
      ⟨463, 471, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_264 :
    b5bh_06b_odBoxOk 2
      ⟨471, 479, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_265 :
    b5bh_06b_odBoxOk 2
      ⟨479, 487, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_266 :
    b5bh_06b_odBoxOk 2
      ⟨487, 495, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_267 :
    b5bh_06b_odBoxOk 2
      ⟨495, 503, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_268 :
    b5bh_06b_odBoxOk 2
      ⟨503, 519, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_269 :
    b5bh_06b_odBoxOk 2
      ⟨519, 535, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_270 :
    b5bh_06b_odBoxOk 2
      ⟨535, 551, 32, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_271 :
    b5bh_06b_odBoxOk 2
      ⟨551, 567, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_272 :
    b5bh_06b_odBoxOk 2
      ⟨567, 583, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_273 :
    b5bh_06b_odBoxOk 2
      ⟨583, 599, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_274 :
    b5bh_06b_odBoxOk 2
      ⟨599, 615, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_275 :
    b5bh_06b_odBoxOk 2
      ⟨615, 631, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_276 :
    b5bh_06b_odBoxOk 2
      ⟨631, 647, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_277 :
    b5bh_06b_odBoxOk 2
      ⟨647, 663, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_278 :
    b5bh_06b_odBoxOk 2
      ⟨663, 679, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_279 :
    b5bh_06b_odBoxOk 2
      ⟨679, 695, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_280 :
    b5bh_06b_odBoxOk 2
      ⟨695, 711, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_281 :
    b5bh_06b_odBoxOk 2
      ⟨711, 727, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_282 :
    b5bh_06b_odBoxOk 2
      ⟨727, 743, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_283 :
    b5bh_06b_odBoxOk 2
      ⟨743, 759, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_284 :
    b5bh_06b_odBoxOk 2
      ⟨759, 775, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_285 :
    b5bh_06b_odBoxOk 2
      ⟨775, 807, 32, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_286 :
    b5bh_06b_odBoxOk 2
      ⟨807, 839, 32, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_287 :
    b5bh_06b_odBoxOk 2
      ⟨839, 871, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_288 :
    b5bh_06b_odBoxOk 2
      ⟨871, 903, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_289 :
    b5bh_06b_odBoxOk 2
      ⟨903, 935, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_290 :
    b5bh_06b_odBoxOk 2
      ⟨935, 967, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_291 :
    b5bh_06b_odBoxOk 2
      ⟨967, 999, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_292 :
    b5bh_06b_odBoxOk 2
      ⟨999, 1031, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_293 :
    b5bh_06b_odBoxOk 2
      ⟨1031, 1063, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_294 :
    b5bh_06b_odBoxOk 2
      ⟨1063, 1095, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_295 :
    b5bh_06b_odBoxOk 2
      ⟨1095, 1127, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_296 :
    b5bh_06b_odBoxOk 2
      ⟨1127, 1159, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_297 :
    b5bh_06b_odBoxOk 2
      ⟨1159, 1191, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_298 :
    b5bh_06b_odBoxOk 2
      ⟨1191, 1223, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_299 :
    b5bh_06b_odBoxOk 2
      ⟨1223, 1255, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_300 :
    b5bh_06b_odBoxOk 2
      ⟨1255, 1287, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_301 :
    b5bh_06b_odBoxOk 2
      ⟨1287, 1351, 32, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_302 :
    b5bh_06b_odBoxOk 2
      ⟨1351, 1415, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_303 :
    b5bh_06b_odBoxOk 2
      ⟨2830, 2951, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_304 :
    b5bh_06b_odBoxOk 2
      ⟨2951, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_06b_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 2
      48 1
      271 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 2
      48 1
      3 1 (b5bh_06b_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_59 <|
  hr
private theorem b5bh_06b_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 2
      48 1
      331 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 2
      48 1
      271 64 (b5bh_06b_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_119 <|
  hr
private theorem b5bh_06b_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 2
      48 1
      210 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 2
      48 1
      331 64 (b5bh_06b_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_179 <|
  hr
private theorem b5bh_06b_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 2
      48 1
      319 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 2
      48 1
      210 32 (b5bh_06b_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_239 <|
  hr
private theorem b5bh_06b_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 2
      48 1
      1255 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 2
      48 1
      319 32 (b5bh_06b_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_299 <|
  hr
private theorem b5bh_06b_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 2
      48 1
      1255 32 b5bh_06b_od2_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_06b_od2_304 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bh_06b_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_06b_pPos b5bh_06b_pNeg b5bh_06b_pPosCol b5bh_06b_pNegCol
      41444 41472 111190 111255 80000 2
      48 1
      3 1 b5bh_06b_od2_boxes = true :=
  b5bh_06b_od2_ok_s0 <|
  b5bh_06b_od2_ok_s1 <|
  b5bh_06b_od2_ok_s2 <|
  b5bh_06b_od2_ok_s3 <|
  b5bh_06b_od2_ok_s4 <|
  b5bh_06b_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
