/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM7HiR2T600aCore

/-!
# Mixed Odd Chunk 2 for `[0.51425,0.514625]x[1.372,1.37325]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7hr2t6_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr2t6_00a_od2_0 :
    m7hr2t6_00a_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_1 :
    m7hr2t6_00a_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_2 :
    m7hr2t6_00a_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_3 :
    m7hr2t6_00a_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_4 :
    m7hr2t6_00a_odBoxOk 2
      ⟨52, 53, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_5 :
    m7hr2t6_00a_odBoxOk 2
      ⟨106, 107, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_6 :
    m7hr2t6_00a_odBoxOk 2
      ⟨107, 108, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_7 :
    m7hr2t6_00a_odBoxOk 2
      ⟨108, 109, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_8 :
    m7hr2t6_00a_odBoxOk 2
      ⟨109, 110, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_9 :
    m7hr2t6_00a_odBoxOk 2
      ⟨110, 111, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_10 :
    m7hr2t6_00a_odBoxOk 2
      ⟨111, 112, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_11 :
    m7hr2t6_00a_odBoxOk 2
      ⟨224, 225, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_12 :
    m7hr2t6_00a_odBoxOk 2
      ⟨225, 226, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_13 :
    m7hr2t6_00a_odBoxOk 2
      ⟨226, 227, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_14 :
    m7hr2t6_00a_odBoxOk 2
      ⟨227, 228, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_15 :
    m7hr2t6_00a_odBoxOk 2
      ⟨228, 229, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_16 :
    m7hr2t6_00a_odBoxOk 2
      ⟨229, 230, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_17 :
    m7hr2t6_00a_odBoxOk 2
      ⟨230, 231, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_18 :
    m7hr2t6_00a_odBoxOk 2
      ⟨231, 232, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_19 :
    m7hr2t6_00a_odBoxOk 2
      ⟨464, 465, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_20 :
    m7hr2t6_00a_odBoxOk 2
      ⟨465, 466, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_21 :
    m7hr2t6_00a_odBoxOk 2
      ⟨466, 467, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_22 :
    m7hr2t6_00a_odBoxOk 2
      ⟨467, 468, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_23 :
    m7hr2t6_00a_odBoxOk 2
      ⟨468, 469, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_24 :
    m7hr2t6_00a_odBoxOk 2
      ⟨469, 470, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_25 :
    m7hr2t6_00a_odBoxOk 2
      ⟨470, 471, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_26 :
    m7hr2t6_00a_odBoxOk 2
      ⟨471, 472, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_27 :
    m7hr2t6_00a_odBoxOk 2
      ⟨472, 473, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_28 :
    m7hr2t6_00a_odBoxOk 2
      ⟨473, 474, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_29 :
    m7hr2t6_00a_odBoxOk 2
      ⟨474, 475, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_30 :
    m7hr2t6_00a_odBoxOk 2
      ⟨475, 476, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_31 :
    m7hr2t6_00a_odBoxOk 2
      ⟨476, 477, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_32 :
    m7hr2t6_00a_odBoxOk 2
      ⟨477, 478, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_33 :
    m7hr2t6_00a_odBoxOk 2
      ⟨478, 479, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_34 :
    m7hr2t6_00a_odBoxOk 2
      ⟨479, 480, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_35 :
    m7hr2t6_00a_odBoxOk 2
      ⟨480, 481, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_36 :
    m7hr2t6_00a_odBoxOk 2
      ⟨481, 482, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_37 :
    m7hr2t6_00a_odBoxOk 2
      ⟨482, 483, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_38 :
    m7hr2t6_00a_odBoxOk 2
      ⟨483, 484, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_39 :
    m7hr2t6_00a_odBoxOk 2
      ⟨484, 485, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_40 :
    m7hr2t6_00a_odBoxOk 2
      ⟨485, 486, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_41 :
    m7hr2t6_00a_odBoxOk 2
      ⟨486, 487, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_42 :
    m7hr2t6_00a_odBoxOk 2
      ⟨487, 488, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_43 :
    m7hr2t6_00a_odBoxOk 2
      ⟨488, 489, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_44 :
    m7hr2t6_00a_odBoxOk 2
      ⟨489, 490, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_45 :
    m7hr2t6_00a_odBoxOk 2
      ⟨490, 491, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_46 :
    m7hr2t6_00a_odBoxOk 2
      ⟨491, 492, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_47 :
    m7hr2t6_00a_odBoxOk 2
      ⟨492, 493, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_48 :
    m7hr2t6_00a_odBoxOk 2
      ⟨493, 494, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_49 :
    m7hr2t6_00a_odBoxOk 2
      ⟨494, 495, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_50 :
    m7hr2t6_00a_odBoxOk 2
      ⟨495, 496, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_51 :
    m7hr2t6_00a_odBoxOk 2
      ⟨496, 497, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_52 :
    m7hr2t6_00a_odBoxOk 2
      ⟨497, 498, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_53 :
    m7hr2t6_00a_odBoxOk 2
      ⟨498, 499, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_54 :
    m7hr2t6_00a_odBoxOk 2
      ⟨499, 500, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_55 :
    m7hr2t6_00a_odBoxOk 2
      ⟨500, 501, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_56 :
    m7hr2t6_00a_odBoxOk 2
      ⟨501, 502, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_57 :
    m7hr2t6_00a_odBoxOk 2
      ⟨502, 503, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_58 :
    m7hr2t6_00a_odBoxOk 2
      ⟨503, 504, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_59 :
    m7hr2t6_00a_odBoxOk 2
      ⟨252, 253, 64, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_60 :
    m7hr2t6_00a_odBoxOk 2
      ⟨253, 254, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_61 :
    m7hr2t6_00a_odBoxOk 2
      ⟨254, 255, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_62 :
    m7hr2t6_00a_odBoxOk 2
      ⟨255, 256, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_63 :
    m7hr2t6_00a_odBoxOk 2
      ⟨256, 257, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_64 :
    m7hr2t6_00a_odBoxOk 2
      ⟨257, 258, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_65 :
    m7hr2t6_00a_odBoxOk 2
      ⟨258, 259, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_66 :
    m7hr2t6_00a_odBoxOk 2
      ⟨259, 260, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_67 :
    m7hr2t6_00a_odBoxOk 2
      ⟨260, 261, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_68 :
    m7hr2t6_00a_odBoxOk 2
      ⟨261, 262, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_69 :
    m7hr2t6_00a_odBoxOk 2
      ⟨262, 263, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_70 :
    m7hr2t6_00a_odBoxOk 2
      ⟨263, 264, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_71 :
    m7hr2t6_00a_odBoxOk 2
      ⟨264, 265, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_72 :
    m7hr2t6_00a_odBoxOk 2
      ⟨265, 266, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_73 :
    m7hr2t6_00a_odBoxOk 2
      ⟨266, 267, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_74 :
    m7hr2t6_00a_odBoxOk 2
      ⟨267, 268, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_75 :
    m7hr2t6_00a_odBoxOk 2
      ⟨268, 269, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_76 :
    m7hr2t6_00a_odBoxOk 2
      ⟨269, 270, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_77 :
    m7hr2t6_00a_odBoxOk 2
      ⟨270, 271, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_78 :
    m7hr2t6_00a_odBoxOk 2
      ⟨271, 272, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_79 :
    m7hr2t6_00a_odBoxOk 2
      ⟨272, 273, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_80 :
    m7hr2t6_00a_odBoxOk 2
      ⟨273, 274, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_81 :
    m7hr2t6_00a_odBoxOk 2
      ⟨274, 275, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_82 :
    m7hr2t6_00a_odBoxOk 2
      ⟨275, 276, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_83 :
    m7hr2t6_00a_odBoxOk 2
      ⟨276, 277, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_84 :
    m7hr2t6_00a_odBoxOk 2
      ⟨277, 278, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_85 :
    m7hr2t6_00a_odBoxOk 2
      ⟨278, 279, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_86 :
    m7hr2t6_00a_odBoxOk 2
      ⟨279, 280, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_87 :
    m7hr2t6_00a_odBoxOk 2
      ⟨280, 281, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_88 :
    m7hr2t6_00a_odBoxOk 2
      ⟨281, 282, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_89 :
    m7hr2t6_00a_odBoxOk 2
      ⟨282, 283, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_90 :
    m7hr2t6_00a_odBoxOk 2
      ⟨283, 284, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_91 :
    m7hr2t6_00a_odBoxOk 2
      ⟨284, 285, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_92 :
    m7hr2t6_00a_odBoxOk 2
      ⟨285, 286, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_93 :
    m7hr2t6_00a_odBoxOk 2
      ⟨286, 287, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_94 :
    m7hr2t6_00a_odBoxOk 2
      ⟨287, 288, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_95 :
    m7hr2t6_00a_odBoxOk 2
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_96 :
    m7hr2t6_00a_odBoxOk 2
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_97 :
    m7hr2t6_00a_odBoxOk 2
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_98 :
    m7hr2t6_00a_odBoxOk 2
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_99 :
    m7hr2t6_00a_odBoxOk 2
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_100 :
    m7hr2t6_00a_odBoxOk 2
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_101 :
    m7hr2t6_00a_odBoxOk 2
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_102 :
    m7hr2t6_00a_odBoxOk 2
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_103 :
    m7hr2t6_00a_odBoxOk 2
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_104 :
    m7hr2t6_00a_odBoxOk 2
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_105 :
    m7hr2t6_00a_odBoxOk 2
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_106 :
    m7hr2t6_00a_odBoxOk 2
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_107 :
    m7hr2t6_00a_odBoxOk 2
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_108 :
    m7hr2t6_00a_odBoxOk 2
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_109 :
    m7hr2t6_00a_odBoxOk 2
      ⟨151, 152, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_110 :
    m7hr2t6_00a_odBoxOk 2
      ⟨152, 153, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_111 :
    m7hr2t6_00a_odBoxOk 2
      ⟨153, 154, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_112 :
    m7hr2t6_00a_odBoxOk 2
      ⟨154, 155, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_113 :
    m7hr2t6_00a_odBoxOk 2
      ⟨155, 156, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_114 :
    m7hr2t6_00a_odBoxOk 2
      ⟨156, 157, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_115 :
    m7hr2t6_00a_odBoxOk 2
      ⟨157, 158, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_116 :
    m7hr2t6_00a_odBoxOk 2
      ⟨158, 159, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_117 :
    m7hr2t6_00a_odBoxOk 2
      ⟨159, 160, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_118 :
    m7hr2t6_00a_odBoxOk 2
      ⟨160, 161, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_119 :
    m7hr2t6_00a_odBoxOk 2
      ⟨161, 162, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_120 :
    m7hr2t6_00a_odBoxOk 2
      ⟨162, 163, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_121 :
    m7hr2t6_00a_odBoxOk 2
      ⟨163, 164, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_122 :
    m7hr2t6_00a_odBoxOk 2
      ⟨164, 165, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_123 :
    m7hr2t6_00a_odBoxOk 2
      ⟨165, 166, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_124 :
    m7hr2t6_00a_odBoxOk 2
      ⟨166, 167, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_125 :
    m7hr2t6_00a_odBoxOk 2
      ⟨167, 168, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_126 :
    m7hr2t6_00a_odBoxOk 2
      ⟨168, 169, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_127 :
    m7hr2t6_00a_odBoxOk 2
      ⟨169, 170, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_128 :
    m7hr2t6_00a_odBoxOk 2
      ⟨170, 171, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_129 :
    m7hr2t6_00a_odBoxOk 2
      ⟨171, 172, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_130 :
    m7hr2t6_00a_odBoxOk 2
      ⟨172, 173, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_131 :
    m7hr2t6_00a_odBoxOk 2
      ⟨173, 174, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_132 :
    m7hr2t6_00a_odBoxOk 2
      ⟨174, 175, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_133 :
    m7hr2t6_00a_odBoxOk 2
      ⟨175, 176, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_134 :
    m7hr2t6_00a_odBoxOk 2
      ⟨176, 177, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_135 :
    m7hr2t6_00a_odBoxOk 2
      ⟨177, 178, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_136 :
    m7hr2t6_00a_odBoxOk 2
      ⟨178, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_137 :
    m7hr2t6_00a_odBoxOk 2
      ⟨179, 180, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_138 :
    m7hr2t6_00a_odBoxOk 2
      ⟨180, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_139 :
    m7hr2t6_00a_odBoxOk 2
      ⟨181, 182, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_140 :
    m7hr2t6_00a_odBoxOk 2
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_141 :
    m7hr2t6_00a_odBoxOk 2
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_142 :
    m7hr2t6_00a_odBoxOk 2
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_143 :
    m7hr2t6_00a_odBoxOk 2
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_144 :
    m7hr2t6_00a_odBoxOk 2
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_145 :
    m7hr2t6_00a_odBoxOk 2
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_146 :
    m7hr2t6_00a_odBoxOk 2
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_147 :
    m7hr2t6_00a_odBoxOk 2
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_148 :
    m7hr2t6_00a_odBoxOk 2
      ⟨190, 191, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_149 :
    m7hr2t6_00a_odBoxOk 2
      ⟨191, 192, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_150 :
    m7hr2t6_00a_odBoxOk 2
      ⟨192, 193, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_151 :
    m7hr2t6_00a_odBoxOk 2
      ⟨193, 194, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_152 :
    m7hr2t6_00a_odBoxOk 2
      ⟨194, 195, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_153 :
    m7hr2t6_00a_odBoxOk 2
      ⟨195, 196, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_154 :
    m7hr2t6_00a_odBoxOk 2
      ⟨196, 197, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_155 :
    m7hr2t6_00a_odBoxOk 2
      ⟨197, 198, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_156 :
    m7hr2t6_00a_odBoxOk 2
      ⟨198, 199, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_157 :
    m7hr2t6_00a_odBoxOk 2
      ⟨199, 200, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_158 :
    m7hr2t6_00a_odBoxOk 2
      ⟨200, 201, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_159 :
    m7hr2t6_00a_odBoxOk 2
      ⟨201, 202, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_160 :
    m7hr2t6_00a_odBoxOk 2
      ⟨202, 203, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_161 :
    m7hr2t6_00a_odBoxOk 2
      ⟨203, 204, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_162 :
    m7hr2t6_00a_odBoxOk 2
      ⟨204, 205, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_163 :
    m7hr2t6_00a_odBoxOk 2
      ⟨205, 206, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_164 :
    m7hr2t6_00a_odBoxOk 2
      ⟨206, 207, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_165 :
    m7hr2t6_00a_odBoxOk 2
      ⟨207, 208, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_166 :
    m7hr2t6_00a_odBoxOk 2
      ⟨208, 209, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_167 :
    m7hr2t6_00a_odBoxOk 2
      ⟨209, 210, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_168 :
    m7hr2t6_00a_odBoxOk 2
      ⟨210, 211, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_169 :
    m7hr2t6_00a_odBoxOk 2
      ⟨211, 212, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_170 :
    m7hr2t6_00a_odBoxOk 2
      ⟨212, 213, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_171 :
    m7hr2t6_00a_odBoxOk 2
      ⟨213, 214, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_172 :
    m7hr2t6_00a_odBoxOk 2
      ⟨214, 215, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_173 :
    m7hr2t6_00a_odBoxOk 2
      ⟨215, 216, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_174 :
    m7hr2t6_00a_odBoxOk 2
      ⟨216, 217, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_175 :
    m7hr2t6_00a_odBoxOk 2
      ⟨217, 218, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_176 :
    m7hr2t6_00a_odBoxOk 2
      ⟨218, 219, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_177 :
    m7hr2t6_00a_odBoxOk 2
      ⟨219, 220, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_178 :
    m7hr2t6_00a_odBoxOk 2
      ⟨220, 221, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_179 :
    m7hr2t6_00a_odBoxOk 2
      ⟨221, 222, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_180 :
    m7hr2t6_00a_odBoxOk 2
      ⟨222, 223, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_181 :
    m7hr2t6_00a_odBoxOk 2
      ⟨223, 224, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_182 :
    m7hr2t6_00a_odBoxOk 2
      ⟨224, 225, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_183 :
    m7hr2t6_00a_odBoxOk 2
      ⟨225, 226, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_184 :
    m7hr2t6_00a_odBoxOk 2
      ⟨226, 227, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_185 :
    m7hr2t6_00a_odBoxOk 2
      ⟨227, 228, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_186 :
    m7hr2t6_00a_odBoxOk 2
      ⟨228, 229, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_187 :
    m7hr2t6_00a_odBoxOk 2
      ⟨229, 230, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_188 :
    m7hr2t6_00a_odBoxOk 2
      ⟨230, 231, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_189 :
    m7hr2t6_00a_odBoxOk 2
      ⟨231, 232, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_190 :
    m7hr2t6_00a_odBoxOk 2
      ⟨232, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_191 :
    m7hr2t6_00a_odBoxOk 2
      ⟨233, 234, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_192 :
    m7hr2t6_00a_odBoxOk 2
      ⟨234, 235, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_193 :
    m7hr2t6_00a_odBoxOk 2
      ⟨235, 236, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_194 :
    m7hr2t6_00a_odBoxOk 2
      ⟨236, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_195 :
    m7hr2t6_00a_odBoxOk 2
      ⟨237, 238, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_196 :
    m7hr2t6_00a_odBoxOk 2
      ⟨238, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_197 :
    m7hr2t6_00a_odBoxOk 2
      ⟨239, 240, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_198 :
    m7hr2t6_00a_odBoxOk 2
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_199 :
    m7hr2t6_00a_odBoxOk 2
      ⟨241, 243, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_200 :
    m7hr2t6_00a_odBoxOk 2
      ⟨243, 245, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_201 :
    m7hr2t6_00a_odBoxOk 2
      ⟨245, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_202 :
    m7hr2t6_00a_odBoxOk 2
      ⟨247, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_203 :
    m7hr2t6_00a_odBoxOk 2
      ⟨249, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_204 :
    m7hr2t6_00a_odBoxOk 2
      ⟨251, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_205 :
    m7hr2t6_00a_odBoxOk 2
      ⟨253, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_206 :
    m7hr2t6_00a_odBoxOk 2
      ⟨255, 257, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_207 :
    m7hr2t6_00a_odBoxOk 2
      ⟨257, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_208 :
    m7hr2t6_00a_odBoxOk 2
      ⟨259, 261, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_209 :
    m7hr2t6_00a_odBoxOk 2
      ⟨261, 263, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_210 :
    m7hr2t6_00a_odBoxOk 2
      ⟨263, 265, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_211 :
    m7hr2t6_00a_odBoxOk 2
      ⟨265, 267, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_212 :
    m7hr2t6_00a_odBoxOk 2
      ⟨267, 269, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_213 :
    m7hr2t6_00a_odBoxOk 2
      ⟨269, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_214 :
    m7hr2t6_00a_odBoxOk 2
      ⟨271, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_215 :
    m7hr2t6_00a_odBoxOk 2
      ⟨275, 279, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_216 :
    m7hr2t6_00a_odBoxOk 2
      ⟨279, 283, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_217 :
    m7hr2t6_00a_odBoxOk 2
      ⟨283, 287, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_218 :
    m7hr2t6_00a_odBoxOk 2
      ⟨287, 291, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_219 :
    m7hr2t6_00a_odBoxOk 2
      ⟨291, 295, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_220 :
    m7hr2t6_00a_odBoxOk 2
      ⟨295, 299, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_221 :
    m7hr2t6_00a_odBoxOk 2
      ⟨299, 303, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_222 :
    m7hr2t6_00a_odBoxOk 2
      ⟨303, 307, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_223 :
    m7hr2t6_00a_odBoxOk 2
      ⟨307, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_224 :
    m7hr2t6_00a_odBoxOk 2
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_225 :
    m7hr2t6_00a_odBoxOk 2
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_226 :
    m7hr2t6_00a_odBoxOk 2
      ⟨319, 323, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_227 :
    m7hr2t6_00a_odBoxOk 2
      ⟨323, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_228 :
    m7hr2t6_00a_odBoxOk 2
      ⟨331, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_229 :
    m7hr2t6_00a_odBoxOk 2
      ⟨339, 347, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_230 :
    m7hr2t6_00a_odBoxOk 2
      ⟨347, 355, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_231 :
    m7hr2t6_00a_odBoxOk 2
      ⟨355, 363, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_232 :
    m7hr2t6_00a_odBoxOk 2
      ⟨363, 371, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_233 :
    m7hr2t6_00a_odBoxOk 2
      ⟨371, 379, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_234 :
    m7hr2t6_00a_odBoxOk 2
      ⟨379, 387, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_235 :
    m7hr2t6_00a_odBoxOk 2
      ⟨387, 395, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_236 :
    m7hr2t6_00a_odBoxOk 2
      ⟨395, 403, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_237 :
    m7hr2t6_00a_odBoxOk 2
      ⟨403, 411, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_238 :
    m7hr2t6_00a_odBoxOk 2
      ⟨411, 419, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_239 :
    m7hr2t6_00a_odBoxOk 2
      ⟨419, 435, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_240 :
    m7hr2t6_00a_odBoxOk 2
      ⟨435, 451, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_241 :
    m7hr2t6_00a_odBoxOk 2
      ⟨451, 467, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_242 :
    m7hr2t6_00a_odBoxOk 2
      ⟨467, 483, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_243 :
    m7hr2t6_00a_odBoxOk 2
      ⟨483, 499, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_244 :
    m7hr2t6_00a_odBoxOk 2
      ⟨499, 515, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_245 :
    m7hr2t6_00a_odBoxOk 2
      ⟨515, 531, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_246 :
    m7hr2t6_00a_odBoxOk 2
      ⟨531, 547, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_247 :
    m7hr2t6_00a_odBoxOk 2
      ⟨547, 563, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_248 :
    m7hr2t6_00a_odBoxOk 2
      ⟨563, 579, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_249 :
    m7hr2t6_00a_odBoxOk 2
      ⟨579, 611, 32, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_250 :
    m7hr2t6_00a_odBoxOk 2
      ⟨611, 643, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_251 :
    m7hr2t6_00a_odBoxOk 2
      ⟨643, 675, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_252 :
    m7hr2t6_00a_odBoxOk 2
      ⟨675, 707, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_253 :
    m7hr2t6_00a_odBoxOk 2
      ⟨707, 739, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_254 :
    m7hr2t6_00a_odBoxOk 2
      ⟨739, 771, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_255 :
    m7hr2t6_00a_odBoxOk 2
      ⟨771, 803, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_256 :
    m7hr2t6_00a_odBoxOk 2
      ⟨803, 835, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_257 :
    m7hr2t6_00a_odBoxOk 2
      ⟨835, 867, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_258 :
    m7hr2t6_00a_odBoxOk 2
      ⟨867, 899, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_259 :
    m7hr2t6_00a_odBoxOk 2
      ⟨899, 963, 32, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_260 :
    m7hr2t6_00a_odBoxOk 2
      ⟨963, 1027, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_261 :
    m7hr2t6_00a_odBoxOk 2
      ⟨1027, 1091, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_262 :
    m7hr2t6_00a_odBoxOk 2
      ⟨1091, 1155, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_263 :
    m7hr2t6_00a_odBoxOk 2
      ⟨1155, 1219, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_264 :
    m7hr2t6_00a_odBoxOk 2
      ⟨1219, 1283, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_265 :
    m7hr2t6_00a_odBoxOk 2
      ⟨1283, 1347, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_266 :
    m7hr2t6_00a_odBoxOk 2
      ⟨1347, 1411, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_267 :
    m7hr2t6_00a_odBoxOk 2
      ⟨2822, 2947, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_268 :
    m7hr2t6_00a_odBoxOk 2
      ⟨2947, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00a_pPos m7hr2t6_00a_pNeg m7hr2t6_00a_pPosCol m7hr2t6_00a_pNegCol
      4114 4117 10976 10986 8000 2
      48 1
      253 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00a_pPos m7hr2t6_00a_pNeg m7hr2t6_00a_pPosCol m7hr2t6_00a_pNegCol
      4114 4117 10976 10986 8000 2
      48 1
      3 1 (m7hr2t6_00a_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_59 <|
  hr
private theorem m7hr2t6_00a_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00a_pPos m7hr2t6_00a_pNeg m7hr2t6_00a_pPosCol m7hr2t6_00a_pNegCol
      4114 4117 10976 10986 8000 2
      48 1
      162 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00a_pPos m7hr2t6_00a_pNeg m7hr2t6_00a_pPosCol m7hr2t6_00a_pNegCol
      4114 4117 10976 10986 8000 2
      48 1
      253 64 (m7hr2t6_00a_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_119 <|
  hr
private theorem m7hr2t6_00a_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00a_pPos m7hr2t6_00a_pNeg m7hr2t6_00a_pPosCol m7hr2t6_00a_pNegCol
      4114 4117 10976 10986 8000 2
      48 1
      222 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00a_pPos m7hr2t6_00a_pNeg m7hr2t6_00a_pPosCol m7hr2t6_00a_pNegCol
      4114 4117 10976 10986 8000 2
      48 1
      162 32 (m7hr2t6_00a_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_179 <|
  hr
private theorem m7hr2t6_00a_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00a_pPos m7hr2t6_00a_pNeg m7hr2t6_00a_pPosCol m7hr2t6_00a_pNegCol
      4114 4117 10976 10986 8000 2
      48 1
      435 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00a_pPos m7hr2t6_00a_pNeg m7hr2t6_00a_pPosCol m7hr2t6_00a_pNegCol
      4114 4117 10976 10986 8000 2
      48 1
      222 32 (m7hr2t6_00a_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_239 <|
  hr
private theorem m7hr2t6_00a_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00a_pPos m7hr2t6_00a_pNeg m7hr2t6_00a_pPosCol m7hr2t6_00a_pNegCol
      4114 4117 10976 10986 8000 2
      48 1
      435 32 m7hr2t6_00a_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od2_268 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hr2t6_00a_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00a_pPos m7hr2t6_00a_pNeg m7hr2t6_00a_pPosCol m7hr2t6_00a_pNegCol
      4114 4117 10976 10986 8000 2
      48 1
      3 1 m7hr2t6_00a_od2_boxes = true :=
  m7hr2t6_00a_od2_ok_s0 <|
  m7hr2t6_00a_od2_ok_s1 <|
  m7hr2t6_00a_od2_ok_s2 <|
  m7hr2t6_00a_od2_ok_s3 <|
  m7hr2t6_00a_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
