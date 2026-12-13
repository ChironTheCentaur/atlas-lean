/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500baCore

/-!
# Mixed Odd Chunk 2 for `[0.5177,0.51805]x[1.382792,1.3835]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b5art5_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5art5_00ba_od2_0 :
    b5art5_00ba_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_1 :
    b5art5_00ba_odBoxOk 2
      ⟨50, 51, 16, 45, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_2 :
    b5art5_00ba_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_3 :
    b5art5_00ba_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_4 :
    b5art5_00ba_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_5 :
    b5art5_00ba_odBoxOk 2
      ⟨54, 55, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_6 :
    b5art5_00ba_odBoxOk 2
      ⟨110, 111, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_7 :
    b5art5_00ba_odBoxOk 2
      ⟨111, 112, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_8 :
    b5art5_00ba_odBoxOk 2
      ⟨112, 113, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_9 :
    b5art5_00ba_odBoxOk 2
      ⟨113, 114, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_10 :
    b5art5_00ba_odBoxOk 2
      ⟨228, 229, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_11 :
    b5art5_00ba_odBoxOk 2
      ⟨229, 230, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_12 :
    b5art5_00ba_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_13 :
    b5art5_00ba_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_14 :
    b5art5_00ba_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_15 :
    b5art5_00ba_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_16 :
    b5art5_00ba_odBoxOk 2
      ⟨234, 235, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_17 :
    b5art5_00ba_odBoxOk 2
      ⟨235, 236, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_18 :
    b5art5_00ba_odBoxOk 2
      ⟨236, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_19 :
    b5art5_00ba_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_20 :
    b5art5_00ba_odBoxOk 2
      ⟨238, 239, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_21 :
    b5art5_00ba_odBoxOk 2
      ⟨239, 240, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_22 :
    b5art5_00ba_odBoxOk 2
      ⟨240, 241, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_23 :
    b5art5_00ba_odBoxOk 2
      ⟨241, 242, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_24 :
    b5art5_00ba_odBoxOk 2
      ⟨242, 243, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_25 :
    b5art5_00ba_odBoxOk 2
      ⟨243, 244, 64, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_26 :
    b5art5_00ba_odBoxOk 2
      ⟨244, 245, 64, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_27 :
    b5art5_00ba_odBoxOk 2
      ⟨245, 246, 64, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_28 :
    b5art5_00ba_odBoxOk 2
      ⟨246, 247, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_29 :
    b5art5_00ba_odBoxOk 2
      ⟨247, 248, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_30 :
    b5art5_00ba_odBoxOk 2
      ⟨248, 249, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_31 :
    b5art5_00ba_odBoxOk 2
      ⟨249, 250, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_32 :
    b5art5_00ba_odBoxOk 2
      ⟨250, 251, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_33 :
    b5art5_00ba_odBoxOk 2
      ⟨251, 252, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_34 :
    b5art5_00ba_odBoxOk 2
      ⟨252, 253, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_35 :
    b5art5_00ba_odBoxOk 2
      ⟨253, 254, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_36 :
    b5art5_00ba_odBoxOk 2
      ⟨254, 255, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_37 :
    b5art5_00ba_odBoxOk 2
      ⟨255, 256, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_38 :
    b5art5_00ba_odBoxOk 2
      ⟨256, 257, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_39 :
    b5art5_00ba_odBoxOk 2
      ⟨257, 258, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_40 :
    b5art5_00ba_odBoxOk 2
      ⟨258, 259, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_41 :
    b5art5_00ba_odBoxOk 2
      ⟨259, 260, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_42 :
    b5art5_00ba_odBoxOk 2
      ⟨260, 261, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_43 :
    b5art5_00ba_odBoxOk 2
      ⟨261, 262, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_44 :
    b5art5_00ba_odBoxOk 2
      ⟨262, 263, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_45 :
    b5art5_00ba_odBoxOk 2
      ⟨263, 264, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_46 :
    b5art5_00ba_odBoxOk 2
      ⟨264, 265, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_47 :
    b5art5_00ba_odBoxOk 2
      ⟨265, 266, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_48 :
    b5art5_00ba_odBoxOk 2
      ⟨266, 267, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_49 :
    b5art5_00ba_odBoxOk 2
      ⟨267, 268, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_50 :
    b5art5_00ba_odBoxOk 2
      ⟨268, 269, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_51 :
    b5art5_00ba_odBoxOk 2
      ⟨269, 270, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_52 :
    b5art5_00ba_odBoxOk 2
      ⟨270, 271, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_53 :
    b5art5_00ba_odBoxOk 2
      ⟨271, 272, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_54 :
    b5art5_00ba_odBoxOk 2
      ⟨272, 273, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_55 :
    b5art5_00ba_odBoxOk 2
      ⟨273, 274, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_56 :
    b5art5_00ba_odBoxOk 2
      ⟨274, 275, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_57 :
    b5art5_00ba_odBoxOk 2
      ⟨550, 551, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_58 :
    b5art5_00ba_odBoxOk 2
      ⟨551, 552, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_59 :
    b5art5_00ba_odBoxOk 2
      ⟨552, 553, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_60 :
    b5art5_00ba_odBoxOk 2
      ⟨553, 554, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_61 :
    b5art5_00ba_odBoxOk 2
      ⟨554, 555, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_62 :
    b5art5_00ba_odBoxOk 2
      ⟨555, 556, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_63 :
    b5art5_00ba_odBoxOk 2
      ⟨556, 557, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_64 :
    b5art5_00ba_odBoxOk 2
      ⟨557, 558, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_65 :
    b5art5_00ba_odBoxOk 2
      ⟨558, 559, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_66 :
    b5art5_00ba_odBoxOk 2
      ⟨559, 560, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_67 :
    b5art5_00ba_odBoxOk 2
      ⟨560, 561, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_68 :
    b5art5_00ba_odBoxOk 2
      ⟨561, 562, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_69 :
    b5art5_00ba_odBoxOk 2
      ⟨562, 563, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_70 :
    b5art5_00ba_odBoxOk 2
      ⟨563, 564, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_71 :
    b5art5_00ba_odBoxOk 2
      ⟨564, 565, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_72 :
    b5art5_00ba_odBoxOk 2
      ⟨565, 566, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_73 :
    b5art5_00ba_odBoxOk 2
      ⟨566, 567, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_74 :
    b5art5_00ba_odBoxOk 2
      ⟨567, 568, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_75 :
    b5art5_00ba_odBoxOk 2
      ⟨568, 569, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_76 :
    b5art5_00ba_odBoxOk 2
      ⟨569, 570, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_77 :
    b5art5_00ba_odBoxOk 2
      ⟨570, 571, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_78 :
    b5art5_00ba_odBoxOk 2
      ⟨571, 572, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_79 :
    b5art5_00ba_odBoxOk 2
      ⟨572, 573, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_80 :
    b5art5_00ba_odBoxOk 2
      ⟨573, 574, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_81 :
    b5art5_00ba_odBoxOk 2
      ⟨287, 288, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_82 :
    b5art5_00ba_odBoxOk 2
      ⟨288, 289, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_83 :
    b5art5_00ba_odBoxOk 2
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_84 :
    b5art5_00ba_odBoxOk 2
      ⟨290, 291, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_85 :
    b5art5_00ba_odBoxOk 2
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_86 :
    b5art5_00ba_odBoxOk 2
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_87 :
    b5art5_00ba_odBoxOk 2
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_88 :
    b5art5_00ba_odBoxOk 2
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_89 :
    b5art5_00ba_odBoxOk 2
      ⟨295, 296, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_90 :
    b5art5_00ba_odBoxOk 2
      ⟨296, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_91 :
    b5art5_00ba_odBoxOk 2
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_92 :
    b5art5_00ba_odBoxOk 2
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_93 :
    b5art5_00ba_odBoxOk 2
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_94 :
    b5art5_00ba_odBoxOk 2
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_95 :
    b5art5_00ba_odBoxOk 2
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_96 :
    b5art5_00ba_odBoxOk 2
      ⟨302, 303, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_97 :
    b5art5_00ba_odBoxOk 2
      ⟨303, 304, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_98 :
    b5art5_00ba_odBoxOk 2
      ⟨304, 305, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_99 :
    b5art5_00ba_odBoxOk 2
      ⟨305, 306, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_100 :
    b5art5_00ba_odBoxOk 2
      ⟨306, 307, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_101 :
    b5art5_00ba_odBoxOk 2
      ⟨307, 308, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_102 :
    b5art5_00ba_odBoxOk 2
      ⟨308, 309, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_103 :
    b5art5_00ba_odBoxOk 2
      ⟨309, 310, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_104 :
    b5art5_00ba_odBoxOk 2
      ⟨310, 311, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_105 :
    b5art5_00ba_odBoxOk 2
      ⟨311, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_106 :
    b5art5_00ba_odBoxOk 2
      ⟨313, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_107 :
    b5art5_00ba_odBoxOk 2
      ⟨315, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_108 :
    b5art5_00ba_odBoxOk 2
      ⟨317, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_109 :
    b5art5_00ba_odBoxOk 2
      ⟨319, 321, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_110 :
    b5art5_00ba_odBoxOk 2
      ⟨321, 323, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_111 :
    b5art5_00ba_odBoxOk 2
      ⟨323, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_112 :
    b5art5_00ba_odBoxOk 2
      ⟨325, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_113 :
    b5art5_00ba_odBoxOk 2
      ⟨327, 329, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_114 :
    b5art5_00ba_odBoxOk 2
      ⟨329, 331, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_115 :
    b5art5_00ba_odBoxOk 2
      ⟨331, 333, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_116 :
    b5art5_00ba_odBoxOk 2
      ⟨333, 335, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_117 :
    b5art5_00ba_odBoxOk 2
      ⟨335, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_118 :
    b5art5_00ba_odBoxOk 2
      ⟨337, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_119 :
    b5art5_00ba_odBoxOk 2
      ⟨339, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_120 :
    b5art5_00ba_odBoxOk 2
      ⟨341, 343, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_121 :
    b5art5_00ba_odBoxOk 2
      ⟨343, 345, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_122 :
    b5art5_00ba_odBoxOk 2
      ⟨345, 347, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_123 :
    b5art5_00ba_odBoxOk 2
      ⟨347, 349, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_124 :
    b5art5_00ba_odBoxOk 2
      ⟨349, 351, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_125 :
    b5art5_00ba_odBoxOk 2
      ⟨351, 353, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_126 :
    b5art5_00ba_odBoxOk 2
      ⟨353, 355, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_127 :
    b5art5_00ba_odBoxOk 2
      ⟨355, 357, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_128 :
    b5art5_00ba_odBoxOk 2
      ⟨357, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_129 :
    b5art5_00ba_odBoxOk 2
      ⟨359, 361, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_130 :
    b5art5_00ba_odBoxOk 2
      ⟨361, 363, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_131 :
    b5art5_00ba_odBoxOk 2
      ⟨363, 365, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_132 :
    b5art5_00ba_odBoxOk 2
      ⟨365, 367, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_133 :
    b5art5_00ba_odBoxOk 2
      ⟨367, 369, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_134 :
    b5art5_00ba_odBoxOk 2
      ⟨369, 371, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_135 :
    b5art5_00ba_odBoxOk 2
      ⟨371, 373, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_136 :
    b5art5_00ba_odBoxOk 2
      ⟨373, 375, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_137 :
    b5art5_00ba_odBoxOk 2
      ⟨375, 377, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_138 :
    b5art5_00ba_odBoxOk 2
      ⟨377, 379, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_139 :
    b5art5_00ba_odBoxOk 2
      ⟨379, 381, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_140 :
    b5art5_00ba_odBoxOk 2
      ⟨381, 383, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_141 :
    b5art5_00ba_odBoxOk 2
      ⟨383, 385, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_142 :
    b5art5_00ba_odBoxOk 2
      ⟨385, 387, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_143 :
    b5art5_00ba_odBoxOk 2
      ⟨387, 389, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_144 :
    b5art5_00ba_odBoxOk 2
      ⟨389, 391, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_145 :
    b5art5_00ba_odBoxOk 2
      ⟨391, 393, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_146 :
    b5art5_00ba_odBoxOk 2
      ⟨393, 395, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_147 :
    b5art5_00ba_odBoxOk 2
      ⟨395, 397, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_148 :
    b5art5_00ba_odBoxOk 2
      ⟨397, 399, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_149 :
    b5art5_00ba_odBoxOk 2
      ⟨399, 401, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_150 :
    b5art5_00ba_odBoxOk 2
      ⟨401, 403, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_151 :
    b5art5_00ba_odBoxOk 2
      ⟨403, 405, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_152 :
    b5art5_00ba_odBoxOk 2
      ⟨405, 407, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_153 :
    b5art5_00ba_odBoxOk 2
      ⟨407, 409, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_154 :
    b5art5_00ba_odBoxOk 2
      ⟨409, 411, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_155 :
    b5art5_00ba_odBoxOk 2
      ⟨411, 413, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_156 :
    b5art5_00ba_odBoxOk 2
      ⟨413, 415, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_157 :
    b5art5_00ba_odBoxOk 2
      ⟨415, 417, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_158 :
    b5art5_00ba_odBoxOk 2
      ⟨417, 419, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_159 :
    b5art5_00ba_odBoxOk 2
      ⟨419, 421, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_160 :
    b5art5_00ba_odBoxOk 2
      ⟨421, 423, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_161 :
    b5art5_00ba_odBoxOk 2
      ⟨423, 425, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_162 :
    b5art5_00ba_odBoxOk 2
      ⟨425, 427, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_163 :
    b5art5_00ba_odBoxOk 2
      ⟨427, 429, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_164 :
    b5art5_00ba_odBoxOk 2
      ⟨429, 431, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_165 :
    b5art5_00ba_odBoxOk 2
      ⟨431, 433, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_166 :
    b5art5_00ba_odBoxOk 2
      ⟨433, 435, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_167 :
    b5art5_00ba_odBoxOk 2
      ⟨435, 437, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_168 :
    b5art5_00ba_odBoxOk 2
      ⟨437, 439, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_169 :
    b5art5_00ba_odBoxOk 2
      ⟨439, 441, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_170 :
    b5art5_00ba_odBoxOk 2
      ⟨441, 443, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_171 :
    b5art5_00ba_odBoxOk 2
      ⟨443, 445, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_172 :
    b5art5_00ba_odBoxOk 2
      ⟨445, 447, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_173 :
    b5art5_00ba_odBoxOk 2
      ⟨447, 449, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_174 :
    b5art5_00ba_odBoxOk 2
      ⟨449, 451, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_175 :
    b5art5_00ba_odBoxOk 2
      ⟨451, 453, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_176 :
    b5art5_00ba_odBoxOk 2
      ⟨453, 455, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_177 :
    b5art5_00ba_odBoxOk 2
      ⟨455, 457, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_178 :
    b5art5_00ba_odBoxOk 2
      ⟨457, 459, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_179 :
    b5art5_00ba_odBoxOk 2
      ⟨459, 461, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_180 :
    b5art5_00ba_odBoxOk 2
      ⟨461, 463, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_181 :
    b5art5_00ba_odBoxOk 2
      ⟨463, 465, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_182 :
    b5art5_00ba_odBoxOk 2
      ⟨465, 467, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_183 :
    b5art5_00ba_odBoxOk 2
      ⟨467, 469, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_184 :
    b5art5_00ba_odBoxOk 2
      ⟨469, 473, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_185 :
    b5art5_00ba_odBoxOk 2
      ⟨473, 477, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_186 :
    b5art5_00ba_odBoxOk 2
      ⟨477, 481, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_187 :
    b5art5_00ba_odBoxOk 2
      ⟨481, 485, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_188 :
    b5art5_00ba_odBoxOk 2
      ⟨485, 489, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_189 :
    b5art5_00ba_odBoxOk 2
      ⟨489, 493, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_190 :
    b5art5_00ba_odBoxOk 2
      ⟨493, 497, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_191 :
    b5art5_00ba_odBoxOk 2
      ⟨497, 501, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_192 :
    b5art5_00ba_odBoxOk 2
      ⟨501, 505, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_193 :
    b5art5_00ba_odBoxOk 2
      ⟨505, 509, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_194 :
    b5art5_00ba_odBoxOk 2
      ⟨509, 513, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_195 :
    b5art5_00ba_odBoxOk 2
      ⟨513, 517, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_196 :
    b5art5_00ba_odBoxOk 2
      ⟨517, 521, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_197 :
    b5art5_00ba_odBoxOk 2
      ⟨521, 525, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_198 :
    b5art5_00ba_odBoxOk 2
      ⟨525, 529, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_199 :
    b5art5_00ba_odBoxOk 2
      ⟨529, 533, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_200 :
    b5art5_00ba_odBoxOk 2
      ⟨533, 537, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_201 :
    b5art5_00ba_odBoxOk 2
      ⟨537, 541, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_202 :
    b5art5_00ba_odBoxOk 2
      ⟨541, 545, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_203 :
    b5art5_00ba_odBoxOk 2
      ⟨545, 549, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_204 :
    b5art5_00ba_odBoxOk 2
      ⟨549, 557, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_205 :
    b5art5_00ba_odBoxOk 2
      ⟨557, 565, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_206 :
    b5art5_00ba_odBoxOk 2
      ⟨565, 573, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_207 :
    b5art5_00ba_odBoxOk 2
      ⟨573, 581, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_208 :
    b5art5_00ba_odBoxOk 2
      ⟨581, 589, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_209 :
    b5art5_00ba_odBoxOk 2
      ⟨589, 597, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_210 :
    b5art5_00ba_odBoxOk 2
      ⟨597, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_211 :
    b5art5_00ba_odBoxOk 2
      ⟨605, 613, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_212 :
    b5art5_00ba_odBoxOk 2
      ⟨613, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_213 :
    b5art5_00ba_odBoxOk 2
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_214 :
    b5art5_00ba_odBoxOk 2
      ⟨629, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_215 :
    b5art5_00ba_odBoxOk 2
      ⟨637, 645, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_216 :
    b5art5_00ba_odBoxOk 2
      ⟨645, 653, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_217 :
    b5art5_00ba_odBoxOk 2
      ⟨653, 661, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_218 :
    b5art5_00ba_odBoxOk 2
      ⟨661, 669, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_219 :
    b5art5_00ba_odBoxOk 2
      ⟨669, 677, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_220 :
    b5art5_00ba_odBoxOk 2
      ⟨677, 685, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_221 :
    b5art5_00ba_odBoxOk 2
      ⟨685, 693, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_222 :
    b5art5_00ba_odBoxOk 2
      ⟨693, 701, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_223 :
    b5art5_00ba_odBoxOk 2
      ⟨701, 717, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_224 :
    b5art5_00ba_odBoxOk 2
      ⟨717, 733, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_225 :
    b5art5_00ba_odBoxOk 2
      ⟨733, 749, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_226 :
    b5art5_00ba_odBoxOk 2
      ⟨749, 765, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_227 :
    b5art5_00ba_odBoxOk 2
      ⟨765, 781, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_228 :
    b5art5_00ba_odBoxOk 2
      ⟨781, 797, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_229 :
    b5art5_00ba_odBoxOk 2
      ⟨797, 813, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_230 :
    b5art5_00ba_odBoxOk 2
      ⟨813, 829, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_231 :
    b5art5_00ba_odBoxOk 2
      ⟨829, 845, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_232 :
    b5art5_00ba_odBoxOk 2
      ⟨845, 861, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_233 :
    b5art5_00ba_odBoxOk 2
      ⟨861, 877, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_234 :
    b5art5_00ba_odBoxOk 2
      ⟨877, 893, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_235 :
    b5art5_00ba_odBoxOk 2
      ⟨893, 909, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_236 :
    b5art5_00ba_odBoxOk 2
      ⟨909, 925, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_237 :
    b5art5_00ba_odBoxOk 2
      ⟨925, 941, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_238 :
    b5art5_00ba_odBoxOk 2
      ⟨941, 957, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_239 :
    b5art5_00ba_odBoxOk 2
      ⟨957, 973, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_240 :
    b5art5_00ba_odBoxOk 2
      ⟨973, 989, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_241 :
    b5art5_00ba_odBoxOk 2
      ⟨989, 1005, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_242 :
    b5art5_00ba_odBoxOk 2
      ⟨1005, 1037, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_243 :
    b5art5_00ba_odBoxOk 2
      ⟨1037, 1069, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_244 :
    b5art5_00ba_odBoxOk 2
      ⟨1069, 1101, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_245 :
    b5art5_00ba_odBoxOk 2
      ⟨1101, 1133, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_246 :
    b5art5_00ba_odBoxOk 2
      ⟨1133, 1165, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_247 :
    b5art5_00ba_odBoxOk 2
      ⟨1165, 1197, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_248 :
    b5art5_00ba_odBoxOk 2
      ⟨1197, 1229, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_249 :
    b5art5_00ba_odBoxOk 2
      ⟨1229, 1261, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_250 :
    b5art5_00ba_odBoxOk 2
      ⟨1261, 1293, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_251 :
    b5art5_00ba_odBoxOk 2
      ⟨1293, 1325, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_252 :
    b5art5_00ba_odBoxOk 2
      ⟨1325, 1357, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_253 :
    b5art5_00ba_odBoxOk 2
      ⟨1357, 1389, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_254 :
    b5art5_00ba_odBoxOk 2
      ⟨1389, 1421, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_255 :
    b5art5_00ba_odBoxOk 2
      ⟨1421, 1453, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_256 :
    b5art5_00ba_odBoxOk 2
      ⟨1453, 1485, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_257 :
    b5art5_00ba_odBoxOk 2
      ⟨1485, 1517, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_258 :
    b5art5_00ba_odBoxOk 2
      ⟨1517, 1549, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_259 :
    b5art5_00ba_odBoxOk 2
      ⟨1549, 1581, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_260 :
    b5art5_00ba_odBoxOk 2
      ⟨1581, 1645, 64, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_261 :
    b5art5_00ba_odBoxOk 2
      ⟨1645, 1709, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_262 :
    b5art5_00ba_odBoxOk 2
      ⟨1709, 1773, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_263 :
    b5art5_00ba_odBoxOk 2
      ⟨1773, 1837, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_264 :
    b5art5_00ba_odBoxOk 2
      ⟨1837, 1901, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_265 :
    b5art5_00ba_odBoxOk 2
      ⟨1901, 1965, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_266 :
    b5art5_00ba_odBoxOk 2
      ⟨1965, 2029, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_267 :
    b5art5_00ba_odBoxOk 2
      ⟨2029, 2093, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_268 :
    b5art5_00ba_odBoxOk 2
      ⟨2093, 2157, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_269 :
    b5art5_00ba_odBoxOk 2
      ⟨2157, 2221, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_270 :
    b5art5_00ba_odBoxOk 2
      ⟨2221, 2285, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_271 :
    b5art5_00ba_odBoxOk 2
      ⟨2285, 2349, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_272 :
    b5art5_00ba_odBoxOk 2
      ⟨2349, 2413, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_273 :
    b5art5_00ba_odBoxOk 2
      ⟨2413, 2477, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_274 :
    b5art5_00ba_odBoxOk 2
      ⟨2477, 2541, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_275 :
    b5art5_00ba_odBoxOk 2
      ⟨2541, 2605, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_276 :
    b5art5_00ba_odBoxOk 2
      ⟨2605, 2669, 64, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_277 :
    b5art5_00ba_odBoxOk 2
      ⟨2669, 2797, 64, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_278 :
    b5art5_00ba_odBoxOk 2
      ⟨2797, 2925, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_279 :
    b5art5_00ba_odBoxOk 2
      ⟨5850, 5997, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_280 :
    b5art5_00ba_odBoxOk 2
      ⟨5997, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00ba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00ba_pPos b5art5_00ba_pNeg b5art5_00ba_pPosCol b5art5_00ba_pNegCol
      62124 62166 165935 166020 120000 2
      48 1
      553 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00ba_pPos b5art5_00ba_pNeg b5art5_00ba_pPosCol b5art5_00ba_pNegCol
      62124 62166 165935 166020 120000 2
      48 1
      3 1 (b5art5_00ba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_59 <|
  hr
private theorem b5art5_00ba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00ba_pPos b5art5_00ba_pNeg b5art5_00ba_pPosCol b5art5_00ba_pNegCol
      62124 62166 165935 166020 120000 2
      48 1
      341 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00ba_pPos b5art5_00ba_pNeg b5art5_00ba_pPosCol b5art5_00ba_pNegCol
      62124 62166 165935 166020 120000 2
      48 1
      553 128 (b5art5_00ba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_119 <|
  hr
private theorem b5art5_00ba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00ba_pPos b5art5_00ba_pNeg b5art5_00ba_pPosCol b5art5_00ba_pNegCol
      62124 62166 165935 166020 120000 2
      48 1
      461 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00ba_pPos b5art5_00ba_pNeg b5art5_00ba_pPosCol b5art5_00ba_pNegCol
      62124 62166 165935 166020 120000 2
      48 1
      341 64 (b5art5_00ba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_179 <|
  hr
private theorem b5art5_00ba_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00ba_pPos b5art5_00ba_pNeg b5art5_00ba_pPosCol b5art5_00ba_pNegCol
      62124 62166 165935 166020 120000 2
      48 1
      973 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00ba_pPos b5art5_00ba_pNeg b5art5_00ba_pPosCol b5art5_00ba_pNegCol
      62124 62166 165935 166020 120000 2
      48 1
      461 64 (b5art5_00ba_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_239 <|
  hr
private theorem b5art5_00ba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00ba_pPos b5art5_00ba_pNeg b5art5_00ba_pPosCol b5art5_00ba_pNegCol
      62124 62166 165935 166020 120000 2
      48 1
      973 64 b5art5_00ba_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00ba_od2_280 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5art5_00ba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00ba_pPos b5art5_00ba_pNeg b5art5_00ba_pPosCol b5art5_00ba_pNegCol
      62124 62166 165935 166020 120000 2
      48 1
      3 1 b5art5_00ba_od2_boxes = true :=
  b5art5_00ba_od2_ok_s0 <|
  b5art5_00ba_od2_ok_s1 <|
  b5art5_00ba_od2_ok_s2 <|
  b5art5_00ba_od2_ok_s3 <|
  b5art5_00ba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
