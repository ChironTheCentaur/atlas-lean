/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B03bCore

/-!
# Mixed Odd Chunk 2 for `[0.518225,0.5184]x[1.398,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b6r2b_03b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2b_03b_od2_0 :
    b6r2b_03b_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_1 :
    b6r2b_03b_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_2 :
    b6r2b_03b_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_3 :
    b6r2b_03b_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_4 :
    b6r2b_03b_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_5 :
    b6r2b_03b_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_6 :
    b6r2b_03b_odBoxOk 2
      ⟨55, 56, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_7 :
    b6r2b_03b_odBoxOk 2
      ⟨112, 113, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_8 :
    b6r2b_03b_odBoxOk 2
      ⟨113, 114, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_9 :
    b6r2b_03b_odBoxOk 2
      ⟨114, 115, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_10 :
    b6r2b_03b_odBoxOk 2
      ⟨115, 116, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_11 :
    b6r2b_03b_odBoxOk 2
      ⟨116, 117, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_12 :
    b6r2b_03b_odBoxOk 2
      ⟨117, 118, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_13 :
    b6r2b_03b_odBoxOk 2
      ⟨118, 119, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_14 :
    b6r2b_03b_odBoxOk 2
      ⟨238, 239, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_15 :
    b6r2b_03b_odBoxOk 2
      ⟨239, 240, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_16 :
    b6r2b_03b_odBoxOk 2
      ⟨240, 241, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_17 :
    b6r2b_03b_odBoxOk 2
      ⟨241, 242, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_18 :
    b6r2b_03b_odBoxOk 2
      ⟨242, 243, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_19 :
    b6r2b_03b_odBoxOk 2
      ⟨243, 244, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_20 :
    b6r2b_03b_odBoxOk 2
      ⟨244, 245, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_21 :
    b6r2b_03b_odBoxOk 2
      ⟨245, 246, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_22 :
    b6r2b_03b_odBoxOk 2
      ⟨246, 247, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_23 :
    b6r2b_03b_odBoxOk 2
      ⟨247, 248, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_24 :
    b6r2b_03b_odBoxOk 2
      ⟨248, 249, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_25 :
    b6r2b_03b_odBoxOk 2
      ⟨249, 250, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_26 :
    b6r2b_03b_odBoxOk 2
      ⟨250, 251, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_27 :
    b6r2b_03b_odBoxOk 2
      ⟨502, 503, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_28 :
    b6r2b_03b_odBoxOk 2
      ⟨503, 504, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_29 :
    b6r2b_03b_odBoxOk 2
      ⟨504, 505, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_30 :
    b6r2b_03b_odBoxOk 2
      ⟨505, 506, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_31 :
    b6r2b_03b_odBoxOk 2
      ⟨506, 507, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_32 :
    b6r2b_03b_odBoxOk 2
      ⟨507, 508, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_33 :
    b6r2b_03b_odBoxOk 2
      ⟨508, 509, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_34 :
    b6r2b_03b_odBoxOk 2
      ⟨509, 510, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_35 :
    b6r2b_03b_odBoxOk 2
      ⟨510, 511, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_36 :
    b6r2b_03b_odBoxOk 2
      ⟨511, 512, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_37 :
    b6r2b_03b_odBoxOk 2
      ⟨512, 513, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_38 :
    b6r2b_03b_odBoxOk 2
      ⟨513, 514, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_39 :
    b6r2b_03b_odBoxOk 2
      ⟨514, 515, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_40 :
    b6r2b_03b_odBoxOk 2
      ⟨515, 516, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_41 :
    b6r2b_03b_odBoxOk 2
      ⟨516, 517, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_42 :
    b6r2b_03b_odBoxOk 2
      ⟨517, 518, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_43 :
    b6r2b_03b_odBoxOk 2
      ⟨518, 519, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_44 :
    b6r2b_03b_odBoxOk 2
      ⟨519, 520, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_45 :
    b6r2b_03b_odBoxOk 2
      ⟨520, 521, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_46 :
    b6r2b_03b_odBoxOk 2
      ⟨521, 522, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_47 :
    b6r2b_03b_odBoxOk 2
      ⟨522, 523, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_48 :
    b6r2b_03b_odBoxOk 2
      ⟨523, 524, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_49 :
    b6r2b_03b_odBoxOk 2
      ⟨524, 525, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_50 :
    b6r2b_03b_odBoxOk 2
      ⟨525, 526, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_51 :
    b6r2b_03b_odBoxOk 2
      ⟨526, 527, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_52 :
    b6r2b_03b_odBoxOk 2
      ⟨527, 528, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_53 :
    b6r2b_03b_odBoxOk 2
      ⟨528, 529, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_54 :
    b6r2b_03b_odBoxOk 2
      ⟨529, 530, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_55 :
    b6r2b_03b_odBoxOk 2
      ⟨530, 531, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_56 :
    b6r2b_03b_odBoxOk 2
      ⟨531, 532, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_57 :
    b6r2b_03b_odBoxOk 2
      ⟨532, 533, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_58 :
    b6r2b_03b_odBoxOk 2
      ⟨533, 534, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_59 :
    b6r2b_03b_odBoxOk 2
      ⟨534, 535, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_60 :
    b6r2b_03b_odBoxOk 2
      ⟨535, 536, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_61 :
    b6r2b_03b_odBoxOk 2
      ⟨536, 537, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_62 :
    b6r2b_03b_odBoxOk 2
      ⟨537, 538, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_63 :
    b6r2b_03b_odBoxOk 2
      ⟨269, 270, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_64 :
    b6r2b_03b_odBoxOk 2
      ⟨270, 271, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_65 :
    b6r2b_03b_odBoxOk 2
      ⟨271, 272, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_66 :
    b6r2b_03b_odBoxOk 2
      ⟨272, 273, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_67 :
    b6r2b_03b_odBoxOk 2
      ⟨273, 274, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_68 :
    b6r2b_03b_odBoxOk 2
      ⟨274, 275, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_69 :
    b6r2b_03b_odBoxOk 2
      ⟨275, 276, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_70 :
    b6r2b_03b_odBoxOk 2
      ⟨276, 277, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_71 :
    b6r2b_03b_odBoxOk 2
      ⟨277, 278, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_72 :
    b6r2b_03b_odBoxOk 2
      ⟨278, 279, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_73 :
    b6r2b_03b_odBoxOk 2
      ⟨279, 280, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_74 :
    b6r2b_03b_odBoxOk 2
      ⟨280, 281, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_75 :
    b6r2b_03b_odBoxOk 2
      ⟨281, 282, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_76 :
    b6r2b_03b_odBoxOk 2
      ⟨282, 283, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_77 :
    b6r2b_03b_odBoxOk 2
      ⟨283, 284, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_78 :
    b6r2b_03b_odBoxOk 2
      ⟨284, 285, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_79 :
    b6r2b_03b_odBoxOk 2
      ⟨285, 286, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_80 :
    b6r2b_03b_odBoxOk 2
      ⟨286, 287, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_81 :
    b6r2b_03b_odBoxOk 2
      ⟨287, 288, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_82 :
    b6r2b_03b_odBoxOk 2
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_83 :
    b6r2b_03b_odBoxOk 2
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_84 :
    b6r2b_03b_odBoxOk 2
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_85 :
    b6r2b_03b_odBoxOk 2
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_86 :
    b6r2b_03b_odBoxOk 2
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_87 :
    b6r2b_03b_odBoxOk 2
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_88 :
    b6r2b_03b_odBoxOk 2
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_89 :
    b6r2b_03b_odBoxOk 2
      ⟨295, 296, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_90 :
    b6r2b_03b_odBoxOk 2
      ⟨296, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_91 :
    b6r2b_03b_odBoxOk 2
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_92 :
    b6r2b_03b_odBoxOk 2
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_93 :
    b6r2b_03b_odBoxOk 2
      ⟨299, 300, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_94 :
    b6r2b_03b_odBoxOk 2
      ⟨300, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_95 :
    b6r2b_03b_odBoxOk 2
      ⟨301, 302, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_96 :
    b6r2b_03b_odBoxOk 2
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_97 :
    b6r2b_03b_odBoxOk 2
      ⟨303, 304, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_98 :
    b6r2b_03b_odBoxOk 2
      ⟨304, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_99 :
    b6r2b_03b_odBoxOk 2
      ⟨305, 306, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_100 :
    b6r2b_03b_odBoxOk 2
      ⟨306, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_101 :
    b6r2b_03b_odBoxOk 2
      ⟨307, 308, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_102 :
    b6r2b_03b_odBoxOk 2
      ⟨308, 309, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_103 :
    b6r2b_03b_odBoxOk 2
      ⟨309, 310, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_104 :
    b6r2b_03b_odBoxOk 2
      ⟨310, 311, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_105 :
    b6r2b_03b_odBoxOk 2
      ⟨311, 312, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_106 :
    b6r2b_03b_odBoxOk 2
      ⟨312, 313, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_107 :
    b6r2b_03b_odBoxOk 2
      ⟨313, 314, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_108 :
    b6r2b_03b_odBoxOk 2
      ⟨314, 315, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_109 :
    b6r2b_03b_odBoxOk 2
      ⟨315, 316, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_110 :
    b6r2b_03b_odBoxOk 2
      ⟨316, 317, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_111 :
    b6r2b_03b_odBoxOk 2
      ⟨317, 318, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_112 :
    b6r2b_03b_odBoxOk 2
      ⟨318, 319, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_113 :
    b6r2b_03b_odBoxOk 2
      ⟨319, 320, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_114 :
    b6r2b_03b_odBoxOk 2
      ⟨320, 321, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_115 :
    b6r2b_03b_odBoxOk 2
      ⟨321, 322, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_116 :
    b6r2b_03b_odBoxOk 2
      ⟨322, 323, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_117 :
    b6r2b_03b_odBoxOk 2
      ⟨323, 324, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_118 :
    b6r2b_03b_odBoxOk 2
      ⟨324, 325, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_119 :
    b6r2b_03b_odBoxOk 2
      ⟨325, 326, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_120 :
    b6r2b_03b_odBoxOk 2
      ⟨326, 327, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_121 :
    b6r2b_03b_odBoxOk 2
      ⟨327, 328, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_122 :
    b6r2b_03b_odBoxOk 2
      ⟨328, 329, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_123 :
    b6r2b_03b_odBoxOk 2
      ⟨329, 330, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_124 :
    b6r2b_03b_odBoxOk 2
      ⟨330, 331, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_125 :
    b6r2b_03b_odBoxOk 2
      ⟨331, 332, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_126 :
    b6r2b_03b_odBoxOk 2
      ⟨332, 333, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_127 :
    b6r2b_03b_odBoxOk 2
      ⟨333, 334, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_128 :
    b6r2b_03b_odBoxOk 2
      ⟨334, 335, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_129 :
    b6r2b_03b_odBoxOk 2
      ⟨335, 336, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_130 :
    b6r2b_03b_odBoxOk 2
      ⟨336, 337, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_131 :
    b6r2b_03b_odBoxOk 2
      ⟨337, 338, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_132 :
    b6r2b_03b_odBoxOk 2
      ⟨338, 339, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_133 :
    b6r2b_03b_odBoxOk 2
      ⟨339, 340, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_134 :
    b6r2b_03b_odBoxOk 2
      ⟨340, 341, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_135 :
    b6r2b_03b_odBoxOk 2
      ⟨341, 342, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_136 :
    b6r2b_03b_odBoxOk 2
      ⟨342, 343, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_137 :
    b6r2b_03b_odBoxOk 2
      ⟨343, 344, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_138 :
    b6r2b_03b_odBoxOk 2
      ⟨344, 345, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_139 :
    b6r2b_03b_odBoxOk 2
      ⟨345, 346, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_140 :
    b6r2b_03b_odBoxOk 2
      ⟨346, 347, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_141 :
    b6r2b_03b_odBoxOk 2
      ⟨347, 348, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_142 :
    b6r2b_03b_odBoxOk 2
      ⟨348, 349, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_143 :
    b6r2b_03b_odBoxOk 2
      ⟨349, 350, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_144 :
    b6r2b_03b_odBoxOk 2
      ⟨350, 351, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_145 :
    b6r2b_03b_odBoxOk 2
      ⟨351, 352, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_146 :
    b6r2b_03b_odBoxOk 2
      ⟨352, 353, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_147 :
    b6r2b_03b_odBoxOk 2
      ⟨353, 354, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_148 :
    b6r2b_03b_odBoxOk 2
      ⟨354, 355, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_149 :
    b6r2b_03b_odBoxOk 2
      ⟨355, 356, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_150 :
    b6r2b_03b_odBoxOk 2
      ⟨356, 357, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_151 :
    b6r2b_03b_odBoxOk 2
      ⟨357, 358, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_152 :
    b6r2b_03b_odBoxOk 2
      ⟨358, 359, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_153 :
    b6r2b_03b_odBoxOk 2
      ⟨359, 360, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_154 :
    b6r2b_03b_odBoxOk 2
      ⟨360, 361, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_155 :
    b6r2b_03b_odBoxOk 2
      ⟨361, 362, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_156 :
    b6r2b_03b_odBoxOk 2
      ⟨362, 363, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_157 :
    b6r2b_03b_odBoxOk 2
      ⟨363, 364, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_158 :
    b6r2b_03b_odBoxOk 2
      ⟨364, 365, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_159 :
    b6r2b_03b_odBoxOk 2
      ⟨365, 366, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_160 :
    b6r2b_03b_odBoxOk 2
      ⟨183, 184, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_161 :
    b6r2b_03b_odBoxOk 2
      ⟨184, 185, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_162 :
    b6r2b_03b_odBoxOk 2
      ⟨185, 186, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_163 :
    b6r2b_03b_odBoxOk 2
      ⟨186, 187, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_164 :
    b6r2b_03b_odBoxOk 2
      ⟨187, 188, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_165 :
    b6r2b_03b_odBoxOk 2
      ⟨188, 189, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_166 :
    b6r2b_03b_odBoxOk 2
      ⟨189, 190, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_167 :
    b6r2b_03b_odBoxOk 2
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_168 :
    b6r2b_03b_odBoxOk 2
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_169 :
    b6r2b_03b_odBoxOk 2
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_170 :
    b6r2b_03b_odBoxOk 2
      ⟨193, 194, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_171 :
    b6r2b_03b_odBoxOk 2
      ⟨194, 195, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_172 :
    b6r2b_03b_odBoxOk 2
      ⟨195, 196, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_173 :
    b6r2b_03b_odBoxOk 2
      ⟨196, 197, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_174 :
    b6r2b_03b_odBoxOk 2
      ⟨197, 198, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_175 :
    b6r2b_03b_odBoxOk 2
      ⟨198, 199, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_176 :
    b6r2b_03b_odBoxOk 2
      ⟨199, 200, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_177 :
    b6r2b_03b_odBoxOk 2
      ⟨200, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_178 :
    b6r2b_03b_odBoxOk 2
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_179 :
    b6r2b_03b_odBoxOk 2
      ⟨202, 203, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_180 :
    b6r2b_03b_odBoxOk 2
      ⟨203, 204, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_181 :
    b6r2b_03b_odBoxOk 2
      ⟨204, 205, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_182 :
    b6r2b_03b_odBoxOk 2
      ⟨205, 206, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_183 :
    b6r2b_03b_odBoxOk 2
      ⟨206, 207, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_184 :
    b6r2b_03b_odBoxOk 2
      ⟨207, 208, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_185 :
    b6r2b_03b_odBoxOk 2
      ⟨208, 209, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_186 :
    b6r2b_03b_odBoxOk 2
      ⟨209, 210, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_187 :
    b6r2b_03b_odBoxOk 2
      ⟨210, 211, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_188 :
    b6r2b_03b_odBoxOk 2
      ⟨211, 212, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_189 :
    b6r2b_03b_odBoxOk 2
      ⟨212, 213, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_190 :
    b6r2b_03b_odBoxOk 2
      ⟨213, 214, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_191 :
    b6r2b_03b_odBoxOk 2
      ⟨214, 215, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_192 :
    b6r2b_03b_odBoxOk 2
      ⟨215, 216, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_193 :
    b6r2b_03b_odBoxOk 2
      ⟨216, 217, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_194 :
    b6r2b_03b_odBoxOk 2
      ⟨217, 218, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_195 :
    b6r2b_03b_odBoxOk 2
      ⟨218, 219, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_196 :
    b6r2b_03b_odBoxOk 2
      ⟨219, 220, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_197 :
    b6r2b_03b_odBoxOk 2
      ⟨220, 221, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_198 :
    b6r2b_03b_odBoxOk 2
      ⟨221, 222, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_199 :
    b6r2b_03b_odBoxOk 2
      ⟨222, 223, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_200 :
    b6r2b_03b_odBoxOk 2
      ⟨223, 224, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_201 :
    b6r2b_03b_odBoxOk 2
      ⟨224, 225, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_202 :
    b6r2b_03b_odBoxOk 2
      ⟨225, 226, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_203 :
    b6r2b_03b_odBoxOk 2
      ⟨113, 114, 16, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_204 :
    b6r2b_03b_odBoxOk 2
      ⟨114, 115, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_205 :
    b6r2b_03b_odBoxOk 2
      ⟨115, 116, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_206 :
    b6r2b_03b_odBoxOk 2
      ⟨116, 117, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_207 :
    b6r2b_03b_odBoxOk 2
      ⟨117, 118, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_208 :
    b6r2b_03b_odBoxOk 2
      ⟨118, 119, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_209 :
    b6r2b_03b_odBoxOk 2
      ⟨119, 120, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_210 :
    b6r2b_03b_odBoxOk 2
      ⟨120, 121, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_211 :
    b6r2b_03b_odBoxOk 2
      ⟨121, 122, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_212 :
    b6r2b_03b_odBoxOk 2
      ⟨122, 123, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_213 :
    b6r2b_03b_odBoxOk 2
      ⟨123, 124, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_214 :
    b6r2b_03b_odBoxOk 2
      ⟨124, 125, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_215 :
    b6r2b_03b_odBoxOk 2
      ⟨125, 126, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_216 :
    b6r2b_03b_odBoxOk 2
      ⟨126, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_217 :
    b6r2b_03b_odBoxOk 2
      ⟨127, 128, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_218 :
    b6r2b_03b_odBoxOk 2
      ⟨128, 129, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_219 :
    b6r2b_03b_odBoxOk 2
      ⟨129, 130, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_220 :
    b6r2b_03b_odBoxOk 2
      ⟨130, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_221 :
    b6r2b_03b_odBoxOk 2
      ⟨131, 132, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_222 :
    b6r2b_03b_odBoxOk 2
      ⟨66, 67, 8, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_223 :
    b6r2b_03b_odBoxOk 2
      ⟨67, 68, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_224 :
    b6r2b_03b_odBoxOk 2
      ⟨68, 69, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_225 :
    b6r2b_03b_odBoxOk 2
      ⟨69, 70, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_226 :
    b6r2b_03b_odBoxOk 2
      ⟨70, 71, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_227 :
    b6r2b_03b_odBoxOk 2
      ⟨71, 72, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_228 :
    b6r2b_03b_odBoxOk 2
      ⟨72, 73, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_229 :
    b6r2b_03b_odBoxOk 2
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_230 :
    b6r2b_03b_odBoxOk 2
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_231 :
    b6r2b_03b_odBoxOk 2
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_232 :
    b6r2b_03b_odBoxOk 2
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_233 :
    b6r2b_03b_odBoxOk 2
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_234 :
    b6r2b_03b_odBoxOk 2
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_235 :
    b6r2b_03b_odBoxOk 2
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_236 :
    b6r2b_03b_odBoxOk 2
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_237 :
    b6r2b_03b_odBoxOk 2
      ⟨81, 83, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_238 :
    b6r2b_03b_odBoxOk 2
      ⟨83, 85, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_239 :
    b6r2b_03b_odBoxOk 2
      ⟨85, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_240 :
    b6r2b_03b_odBoxOk 2
      ⟨87, 89, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_241 :
    b6r2b_03b_odBoxOk 2
      ⟨89, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_242 :
    b6r2b_03b_odBoxOk 2
      ⟨91, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_243 :
    b6r2b_03b_odBoxOk 2
      ⟨93, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_244 :
    b6r2b_03b_odBoxOk 2
      ⟨95, 97, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_245 :
    b6r2b_03b_odBoxOk 2
      ⟨97, 99, 8, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_246 :
    b6r2b_03b_odBoxOk 2
      ⟨99, 101, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_247 :
    b6r2b_03b_odBoxOk 2
      ⟨101, 103, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_248 :
    b6r2b_03b_odBoxOk 2
      ⟨103, 105, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_249 :
    b6r2b_03b_odBoxOk 2
      ⟨105, 109, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_250 :
    b6r2b_03b_odBoxOk 2
      ⟨109, 113, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_251 :
    b6r2b_03b_odBoxOk 2
      ⟨113, 117, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_252 :
    b6r2b_03b_odBoxOk 2
      ⟨117, 121, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_253 :
    b6r2b_03b_odBoxOk 2
      ⟨121, 125, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_254 :
    b6r2b_03b_odBoxOk 2
      ⟨125, 129, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_255 :
    b6r2b_03b_odBoxOk 2
      ⟨129, 133, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_256 :
    b6r2b_03b_odBoxOk 2
      ⟨133, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_257 :
    b6r2b_03b_odBoxOk 2
      ⟨137, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_258 :
    b6r2b_03b_odBoxOk 2
      ⟨141, 145, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_259 :
    b6r2b_03b_odBoxOk 2
      ⟨145, 149, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_260 :
    b6r2b_03b_odBoxOk 2
      ⟨149, 157, 8, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_261 :
    b6r2b_03b_odBoxOk 2
      ⟨157, 165, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_262 :
    b6r2b_03b_odBoxOk 2
      ⟨165, 173, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_263 :
    b6r2b_03b_odBoxOk 2
      ⟨173, 181, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_264 :
    b6r2b_03b_odBoxOk 2
      ⟨181, 189, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_265 :
    b6r2b_03b_odBoxOk 2
      ⟨189, 197, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_266 :
    b6r2b_03b_odBoxOk 2
      ⟨197, 205, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_267 :
    b6r2b_03b_odBoxOk 2
      ⟨205, 213, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_268 :
    b6r2b_03b_odBoxOk 2
      ⟨213, 221, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_269 :
    b6r2b_03b_odBoxOk 2
      ⟨221, 229, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_270 :
    b6r2b_03b_odBoxOk 2
      ⟨229, 237, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_271 :
    b6r2b_03b_odBoxOk 2
      ⟨237, 253, 8, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_272 :
    b6r2b_03b_odBoxOk 2
      ⟨253, 269, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_273 :
    b6r2b_03b_odBoxOk 2
      ⟨269, 285, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_274 :
    b6r2b_03b_odBoxOk 2
      ⟨285, 301, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_275 :
    b6r2b_03b_odBoxOk 2
      ⟨301, 317, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_276 :
    b6r2b_03b_odBoxOk 2
      ⟨317, 333, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_277 :
    b6r2b_03b_odBoxOk 2
      ⟨333, 349, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_278 :
    b6r2b_03b_odBoxOk 2
      ⟨349, 365, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_279 :
    b6r2b_03b_odBoxOk 2
      ⟨365, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_03b_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_03b_pPos b6r2b_03b_pNeg b6r2b_03b_pPosCol b6r2b_03b_pNegCol
      20729 20736 55920 55940 40000 2
      48 1
      535 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_03b_pPos b6r2b_03b_pNeg b6r2b_03b_pPosCol b6r2b_03b_pNegCol
      20729 20736 55920 55940 40000 2
      48 1
      3 1 (b6r2b_03b_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_59 <|
  hr
private theorem b6r2b_03b_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_03b_pPos b6r2b_03b_pNeg b6r2b_03b_pPosCol b6r2b_03b_pNegCol
      20729 20736 55920 55940 40000 2
      48 1
      326 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_03b_pPos b6r2b_03b_pNeg b6r2b_03b_pPosCol b6r2b_03b_pNegCol
      20729 20736 55920 55940 40000 2
      48 1
      535 128 (b6r2b_03b_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_119 <|
  hr
private theorem b6r2b_03b_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_03b_pPos b6r2b_03b_pNeg b6r2b_03b_pPosCol b6r2b_03b_pNegCol
      20729 20736 55920 55940 40000 2
      48 1
      203 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_03b_pPos b6r2b_03b_pNeg b6r2b_03b_pPosCol b6r2b_03b_pNegCol
      20729 20736 55920 55940 40000 2
      48 1
      326 64 (b6r2b_03b_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_179 <|
  hr
private theorem b6r2b_03b_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_03b_pPos b6r2b_03b_pNeg b6r2b_03b_pPosCol b6r2b_03b_pNegCol
      20729 20736 55920 55940 40000 2
      48 1
      87 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_03b_pPos b6r2b_03b_pNeg b6r2b_03b_pPosCol b6r2b_03b_pNegCol
      20729 20736 55920 55940 40000 2
      48 1
      203 32 (b6r2b_03b_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_239 <|
  hr
private theorem b6r2b_03b_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_03b_pPos b6r2b_03b_pNeg b6r2b_03b_pPosCol b6r2b_03b_pNegCol
      20729 20736 55920 55940 40000 2
      48 1
      87 8 b6r2b_03b_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_03b_od2_279 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r2b_03b_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_03b_pPos b6r2b_03b_pNeg b6r2b_03b_pPosCol b6r2b_03b_pNegCol
      20729 20736 55920 55940 40000 2
      48 1
      3 1 b6r2b_03b_od2_boxes = true :=
  b6r2b_03b_od2_ok_s0 <|
  b6r2b_03b_od2_ok_s1 <|
  b6r2b_03b_od2_ok_s2 <|
  b6r2b_03b_od2_ok_s3 <|
  b6r2b_03b_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
