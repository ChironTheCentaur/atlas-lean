/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Core

/-!
# Mixed Odd Chunk 2 for `[0.51425,0.5145]x[1.368,1.3695]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `hr1l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr1l_00_od2_0 :
    hr1l_00_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_1 :
    hr1l_00_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_2 :
    hr1l_00_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_3 :
    hr1l_00_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_4 :
    hr1l_00_odBoxOk 2
      ⟨52, 53, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_5 :
    hr1l_00_odBoxOk 2
      ⟨106, 107, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_6 :
    hr1l_00_odBoxOk 2
      ⟨107, 108, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_7 :
    hr1l_00_odBoxOk 2
      ⟨108, 109, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_8 :
    hr1l_00_odBoxOk 2
      ⟨109, 110, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_9 :
    hr1l_00_odBoxOk 2
      ⟨110, 111, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_10 :
    hr1l_00_odBoxOk 2
      ⟨111, 112, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_11 :
    hr1l_00_odBoxOk 2
      ⟨224, 225, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_12 :
    hr1l_00_odBoxOk 2
      ⟨225, 226, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_13 :
    hr1l_00_odBoxOk 2
      ⟨226, 227, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_14 :
    hr1l_00_odBoxOk 2
      ⟨227, 228, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_15 :
    hr1l_00_odBoxOk 2
      ⟨228, 229, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_16 :
    hr1l_00_odBoxOk 2
      ⟨229, 230, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_17 :
    hr1l_00_odBoxOk 2
      ⟨230, 231, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_18 :
    hr1l_00_odBoxOk 2
      ⟨462, 463, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_19 :
    hr1l_00_odBoxOk 2
      ⟨463, 464, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_20 :
    hr1l_00_odBoxOk 2
      ⟨464, 465, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_21 :
    hr1l_00_odBoxOk 2
      ⟨465, 466, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_22 :
    hr1l_00_odBoxOk 2
      ⟨466, 467, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_23 :
    hr1l_00_odBoxOk 2
      ⟨467, 468, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_24 :
    hr1l_00_odBoxOk 2
      ⟨468, 469, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_25 :
    hr1l_00_odBoxOk 2
      ⟨469, 470, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_26 :
    hr1l_00_odBoxOk 2
      ⟨470, 471, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_27 :
    hr1l_00_odBoxOk 2
      ⟨471, 472, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_28 :
    hr1l_00_odBoxOk 2
      ⟨472, 473, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_29 :
    hr1l_00_odBoxOk 2
      ⟨473, 474, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_30 :
    hr1l_00_odBoxOk 2
      ⟨474, 475, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_31 :
    hr1l_00_odBoxOk 2
      ⟨475, 476, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_32 :
    hr1l_00_odBoxOk 2
      ⟨476, 477, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_33 :
    hr1l_00_odBoxOk 2
      ⟨477, 478, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_34 :
    hr1l_00_odBoxOk 2
      ⟨478, 479, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_35 :
    hr1l_00_odBoxOk 2
      ⟨479, 480, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_36 :
    hr1l_00_odBoxOk 2
      ⟨480, 481, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_37 :
    hr1l_00_odBoxOk 2
      ⟨481, 482, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_38 :
    hr1l_00_odBoxOk 2
      ⟨482, 483, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_39 :
    hr1l_00_odBoxOk 2
      ⟨483, 484, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_40 :
    hr1l_00_odBoxOk 2
      ⟨484, 485, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_41 :
    hr1l_00_odBoxOk 2
      ⟨485, 486, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_42 :
    hr1l_00_odBoxOk 2
      ⟨486, 487, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_43 :
    hr1l_00_odBoxOk 2
      ⟨487, 488, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_44 :
    hr1l_00_odBoxOk 2
      ⟨488, 489, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_45 :
    hr1l_00_odBoxOk 2
      ⟨489, 490, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_46 :
    hr1l_00_odBoxOk 2
      ⟨490, 491, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_47 :
    hr1l_00_odBoxOk 2
      ⟨491, 492, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_48 :
    hr1l_00_odBoxOk 2
      ⟨492, 493, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_49 :
    hr1l_00_odBoxOk 2
      ⟨493, 494, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_50 :
    hr1l_00_odBoxOk 2
      ⟨494, 495, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_51 :
    hr1l_00_odBoxOk 2
      ⟨495, 496, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_52 :
    hr1l_00_odBoxOk 2
      ⟨496, 497, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_53 :
    hr1l_00_odBoxOk 2
      ⟨497, 498, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_54 :
    hr1l_00_odBoxOk 2
      ⟨498, 499, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_55 :
    hr1l_00_odBoxOk 2
      ⟨499, 500, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_56 :
    hr1l_00_odBoxOk 2
      ⟨500, 501, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_57 :
    hr1l_00_odBoxOk 2
      ⟨501, 502, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_58 :
    hr1l_00_odBoxOk 2
      ⟨251, 252, 64, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_59 :
    hr1l_00_odBoxOk 2
      ⟨252, 253, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_60 :
    hr1l_00_odBoxOk 2
      ⟨253, 254, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_61 :
    hr1l_00_odBoxOk 2
      ⟨254, 255, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_62 :
    hr1l_00_odBoxOk 2
      ⟨255, 256, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_63 :
    hr1l_00_odBoxOk 2
      ⟨256, 257, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_64 :
    hr1l_00_odBoxOk 2
      ⟨257, 258, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_65 :
    hr1l_00_odBoxOk 2
      ⟨258, 259, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_66 :
    hr1l_00_odBoxOk 2
      ⟨259, 260, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_67 :
    hr1l_00_odBoxOk 2
      ⟨260, 261, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_68 :
    hr1l_00_odBoxOk 2
      ⟨261, 262, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_69 :
    hr1l_00_odBoxOk 2
      ⟨262, 263, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_70 :
    hr1l_00_odBoxOk 2
      ⟨263, 264, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_71 :
    hr1l_00_odBoxOk 2
      ⟨264, 265, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_72 :
    hr1l_00_odBoxOk 2
      ⟨265, 266, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_73 :
    hr1l_00_odBoxOk 2
      ⟨266, 267, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_74 :
    hr1l_00_odBoxOk 2
      ⟨267, 268, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_75 :
    hr1l_00_odBoxOk 2
      ⟨268, 269, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_76 :
    hr1l_00_odBoxOk 2
      ⟨269, 270, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_77 :
    hr1l_00_odBoxOk 2
      ⟨270, 271, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_78 :
    hr1l_00_odBoxOk 2
      ⟨271, 272, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_79 :
    hr1l_00_odBoxOk 2
      ⟨272, 273, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_80 :
    hr1l_00_odBoxOk 2
      ⟨273, 274, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_81 :
    hr1l_00_odBoxOk 2
      ⟨274, 275, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_82 :
    hr1l_00_odBoxOk 2
      ⟨275, 276, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_83 :
    hr1l_00_odBoxOk 2
      ⟨276, 277, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_84 :
    hr1l_00_odBoxOk 2
      ⟨277, 278, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_85 :
    hr1l_00_odBoxOk 2
      ⟨278, 279, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_86 :
    hr1l_00_odBoxOk 2
      ⟨279, 280, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_87 :
    hr1l_00_odBoxOk 2
      ⟨280, 281, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_88 :
    hr1l_00_odBoxOk 2
      ⟨281, 282, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_89 :
    hr1l_00_odBoxOk 2
      ⟨282, 283, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_90 :
    hr1l_00_odBoxOk 2
      ⟨283, 284, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_91 :
    hr1l_00_odBoxOk 2
      ⟨284, 285, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_92 :
    hr1l_00_odBoxOk 2
      ⟨285, 286, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_93 :
    hr1l_00_odBoxOk 2
      ⟨286, 287, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_94 :
    hr1l_00_odBoxOk 2
      ⟨287, 288, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_95 :
    hr1l_00_odBoxOk 2
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_96 :
    hr1l_00_odBoxOk 2
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_97 :
    hr1l_00_odBoxOk 2
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_98 :
    hr1l_00_odBoxOk 2
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_99 :
    hr1l_00_odBoxOk 2
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_100 :
    hr1l_00_odBoxOk 2
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_101 :
    hr1l_00_odBoxOk 2
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_102 :
    hr1l_00_odBoxOk 2
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_103 :
    hr1l_00_odBoxOk 2
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_104 :
    hr1l_00_odBoxOk 2
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_105 :
    hr1l_00_odBoxOk 2
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_106 :
    hr1l_00_odBoxOk 2
      ⟨299, 301, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_107 :
    hr1l_00_odBoxOk 2
      ⟨301, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_108 :
    hr1l_00_odBoxOk 2
      ⟨303, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_109 :
    hr1l_00_odBoxOk 2
      ⟨305, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_110 :
    hr1l_00_odBoxOk 2
      ⟨307, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_111 :
    hr1l_00_odBoxOk 2
      ⟨309, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_112 :
    hr1l_00_odBoxOk 2
      ⟨311, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_113 :
    hr1l_00_odBoxOk 2
      ⟨313, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_114 :
    hr1l_00_odBoxOk 2
      ⟨315, 317, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_115 :
    hr1l_00_odBoxOk 2
      ⟨317, 319, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_116 :
    hr1l_00_odBoxOk 2
      ⟨319, 321, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_117 :
    hr1l_00_odBoxOk 2
      ⟨321, 323, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_118 :
    hr1l_00_odBoxOk 2
      ⟨323, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_119 :
    hr1l_00_odBoxOk 2
      ⟨325, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_120 :
    hr1l_00_odBoxOk 2
      ⟨327, 329, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_121 :
    hr1l_00_odBoxOk 2
      ⟨329, 331, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_122 :
    hr1l_00_odBoxOk 2
      ⟨331, 333, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_123 :
    hr1l_00_odBoxOk 2
      ⟨333, 335, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_124 :
    hr1l_00_odBoxOk 2
      ⟨335, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_125 :
    hr1l_00_odBoxOk 2
      ⟨337, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_126 :
    hr1l_00_odBoxOk 2
      ⟨339, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_127 :
    hr1l_00_odBoxOk 2
      ⟨341, 343, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_128 :
    hr1l_00_odBoxOk 2
      ⟨343, 345, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_129 :
    hr1l_00_odBoxOk 2
      ⟨345, 347, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_130 :
    hr1l_00_odBoxOk 2
      ⟨347, 349, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_131 :
    hr1l_00_odBoxOk 2
      ⟨349, 351, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_132 :
    hr1l_00_odBoxOk 2
      ⟨351, 353, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_133 :
    hr1l_00_odBoxOk 2
      ⟨353, 355, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_134 :
    hr1l_00_odBoxOk 2
      ⟨355, 357, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_135 :
    hr1l_00_odBoxOk 2
      ⟨357, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_136 :
    hr1l_00_odBoxOk 2
      ⟨359, 361, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_137 :
    hr1l_00_odBoxOk 2
      ⟨361, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_138 :
    hr1l_00_odBoxOk 2
      ⟨363, 365, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_139 :
    hr1l_00_odBoxOk 2
      ⟨365, 367, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_140 :
    hr1l_00_odBoxOk 2
      ⟨367, 369, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_141 :
    hr1l_00_odBoxOk 2
      ⟨369, 371, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_142 :
    hr1l_00_odBoxOk 2
      ⟨371, 373, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_143 :
    hr1l_00_odBoxOk 2
      ⟨373, 375, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_144 :
    hr1l_00_odBoxOk 2
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_145 :
    hr1l_00_odBoxOk 2
      ⟨377, 379, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_146 :
    hr1l_00_odBoxOk 2
      ⟨379, 381, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_147 :
    hr1l_00_odBoxOk 2
      ⟨381, 383, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_148 :
    hr1l_00_odBoxOk 2
      ⟨383, 385, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_149 :
    hr1l_00_odBoxOk 2
      ⟨385, 387, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_150 :
    hr1l_00_odBoxOk 2
      ⟨387, 389, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_151 :
    hr1l_00_odBoxOk 2
      ⟨389, 391, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_152 :
    hr1l_00_odBoxOk 2
      ⟨391, 393, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_153 :
    hr1l_00_odBoxOk 2
      ⟨393, 395, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_154 :
    hr1l_00_odBoxOk 2
      ⟨395, 397, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_155 :
    hr1l_00_odBoxOk 2
      ⟨397, 399, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_156 :
    hr1l_00_odBoxOk 2
      ⟨399, 401, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_157 :
    hr1l_00_odBoxOk 2
      ⟨401, 403, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_158 :
    hr1l_00_odBoxOk 2
      ⟨403, 405, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_159 :
    hr1l_00_odBoxOk 2
      ⟨405, 407, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_160 :
    hr1l_00_odBoxOk 2
      ⟨407, 409, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_161 :
    hr1l_00_odBoxOk 2
      ⟨409, 411, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_162 :
    hr1l_00_odBoxOk 2
      ⟨411, 413, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_163 :
    hr1l_00_odBoxOk 2
      ⟨413, 415, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_164 :
    hr1l_00_odBoxOk 2
      ⟨415, 417, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_165 :
    hr1l_00_odBoxOk 2
      ⟨417, 419, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_166 :
    hr1l_00_odBoxOk 2
      ⟨419, 421, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_167 :
    hr1l_00_odBoxOk 2
      ⟨421, 423, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_168 :
    hr1l_00_odBoxOk 2
      ⟨423, 425, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_169 :
    hr1l_00_odBoxOk 2
      ⟨425, 427, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_170 :
    hr1l_00_odBoxOk 2
      ⟨427, 429, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_171 :
    hr1l_00_odBoxOk 2
      ⟨429, 431, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_172 :
    hr1l_00_odBoxOk 2
      ⟨431, 433, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_173 :
    hr1l_00_odBoxOk 2
      ⟨433, 435, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_174 :
    hr1l_00_odBoxOk 2
      ⟨435, 437, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_175 :
    hr1l_00_odBoxOk 2
      ⟨437, 439, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_176 :
    hr1l_00_odBoxOk 2
      ⟨439, 441, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_177 :
    hr1l_00_odBoxOk 2
      ⟨441, 443, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_178 :
    hr1l_00_odBoxOk 2
      ⟨443, 445, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_179 :
    hr1l_00_odBoxOk 2
      ⟨445, 447, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_180 :
    hr1l_00_odBoxOk 2
      ⟨447, 449, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_181 :
    hr1l_00_odBoxOk 2
      ⟨449, 451, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_182 :
    hr1l_00_odBoxOk 2
      ⟨451, 453, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_183 :
    hr1l_00_odBoxOk 2
      ⟨453, 455, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_184 :
    hr1l_00_odBoxOk 2
      ⟨455, 457, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_185 :
    hr1l_00_odBoxOk 2
      ⟨457, 459, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_186 :
    hr1l_00_odBoxOk 2
      ⟨459, 461, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_187 :
    hr1l_00_odBoxOk 2
      ⟨461, 463, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_188 :
    hr1l_00_odBoxOk 2
      ⟨463, 465, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_189 :
    hr1l_00_odBoxOk 2
      ⟨465, 467, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_190 :
    hr1l_00_odBoxOk 2
      ⟨467, 471, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_191 :
    hr1l_00_odBoxOk 2
      ⟨471, 475, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_192 :
    hr1l_00_odBoxOk 2
      ⟨475, 479, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_193 :
    hr1l_00_odBoxOk 2
      ⟨479, 483, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_194 :
    hr1l_00_odBoxOk 2
      ⟨483, 487, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_195 :
    hr1l_00_odBoxOk 2
      ⟨487, 491, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_196 :
    hr1l_00_odBoxOk 2
      ⟨491, 495, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_197 :
    hr1l_00_odBoxOk 2
      ⟨495, 499, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_198 :
    hr1l_00_odBoxOk 2
      ⟨499, 503, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_199 :
    hr1l_00_odBoxOk 2
      ⟨503, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_200 :
    hr1l_00_odBoxOk 2
      ⟨507, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_201 :
    hr1l_00_odBoxOk 2
      ⟨511, 515, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_202 :
    hr1l_00_odBoxOk 2
      ⟨515, 519, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_203 :
    hr1l_00_odBoxOk 2
      ⟨519, 523, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_204 :
    hr1l_00_odBoxOk 2
      ⟨523, 527, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_205 :
    hr1l_00_odBoxOk 2
      ⟨527, 535, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_206 :
    hr1l_00_odBoxOk 2
      ⟨535, 543, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_207 :
    hr1l_00_odBoxOk 2
      ⟨543, 551, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_208 :
    hr1l_00_odBoxOk 2
      ⟨551, 559, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_209 :
    hr1l_00_odBoxOk 2
      ⟨559, 567, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_210 :
    hr1l_00_odBoxOk 2
      ⟨567, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_211 :
    hr1l_00_odBoxOk 2
      ⟨575, 583, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_212 :
    hr1l_00_odBoxOk 2
      ⟨583, 591, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_213 :
    hr1l_00_odBoxOk 2
      ⟨591, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_214 :
    hr1l_00_odBoxOk 2
      ⟨599, 607, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_215 :
    hr1l_00_odBoxOk 2
      ⟨607, 615, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_216 :
    hr1l_00_odBoxOk 2
      ⟨615, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_217 :
    hr1l_00_odBoxOk 2
      ⟨623, 631, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_218 :
    hr1l_00_odBoxOk 2
      ⟨631, 647, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_219 :
    hr1l_00_odBoxOk 2
      ⟨647, 663, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_220 :
    hr1l_00_odBoxOk 2
      ⟨663, 679, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_221 :
    hr1l_00_odBoxOk 2
      ⟨679, 695, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_222 :
    hr1l_00_odBoxOk 2
      ⟨695, 711, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_223 :
    hr1l_00_odBoxOk 2
      ⟨711, 727, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_224 :
    hr1l_00_odBoxOk 2
      ⟨727, 743, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_225 :
    hr1l_00_odBoxOk 2
      ⟨743, 759, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_226 :
    hr1l_00_odBoxOk 2
      ⟨759, 775, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_227 :
    hr1l_00_odBoxOk 2
      ⟨775, 791, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_228 :
    hr1l_00_odBoxOk 2
      ⟨791, 807, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_229 :
    hr1l_00_odBoxOk 2
      ⟨807, 823, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_230 :
    hr1l_00_odBoxOk 2
      ⟨823, 855, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_231 :
    hr1l_00_odBoxOk 2
      ⟨855, 887, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_232 :
    hr1l_00_odBoxOk 2
      ⟨887, 919, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_233 :
    hr1l_00_odBoxOk 2
      ⟨919, 951, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_234 :
    hr1l_00_odBoxOk 2
      ⟨951, 983, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_235 :
    hr1l_00_odBoxOk 2
      ⟨983, 1015, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_236 :
    hr1l_00_odBoxOk 2
      ⟨1015, 1047, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_237 :
    hr1l_00_odBoxOk 2
      ⟨1047, 1079, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_238 :
    hr1l_00_odBoxOk 2
      ⟨1079, 1111, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_239 :
    hr1l_00_odBoxOk 2
      ⟨1111, 1143, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_240 :
    hr1l_00_odBoxOk 2
      ⟨1143, 1175, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_241 :
    hr1l_00_odBoxOk 2
      ⟨1175, 1239, 64, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_242 :
    hr1l_00_odBoxOk 2
      ⟨1239, 1303, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_243 :
    hr1l_00_odBoxOk 2
      ⟨1303, 1367, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_244 :
    hr1l_00_odBoxOk 2
      ⟨1367, 1431, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_245 :
    hr1l_00_odBoxOk 2
      ⟨1431, 1495, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_246 :
    hr1l_00_odBoxOk 2
      ⟨1495, 1559, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_247 :
    hr1l_00_odBoxOk 2
      ⟨1559, 1623, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_248 :
    hr1l_00_odBoxOk 2
      ⟨1623, 1687, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_249 :
    hr1l_00_odBoxOk 2
      ⟨1687, 1751, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_250 :
    hr1l_00_odBoxOk 2
      ⟨1751, 1815, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_251 :
    hr1l_00_odBoxOk 2
      ⟨1815, 1943, 64, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_252 :
    hr1l_00_odBoxOk 2
      ⟨1943, 2071, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_253 :
    hr1l_00_odBoxOk 2
      ⟨2071, 2199, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_254 :
    hr1l_00_odBoxOk 2
      ⟨2199, 2327, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_255 :
    hr1l_00_odBoxOk 2
      ⟨2327, 2455, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_256 :
    hr1l_00_odBoxOk 2
      ⟨2455, 2583, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_257 :
    hr1l_00_odBoxOk 2
      ⟨2583, 2711, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_258 :
    hr1l_00_odBoxOk 2
      ⟨2711, 2839, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_259 :
    hr1l_00_odBoxOk 2
      ⟨2839, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 2
      48 1
      253 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 2
      48 1
      3 1 (hr1l_00_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_59 <|
  hr
private theorem hr1l_00_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 2
      48 1
      327 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 2
      48 1
      253 64 (hr1l_00_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_119 <|
  hr
private theorem hr1l_00_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 2
      48 1
      447 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 2
      48 1
      327 64 (hr1l_00_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_179 <|
  hr
private theorem hr1l_00_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 2
      48 1
      1143 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 2
      48 1
      447 64 (hr1l_00_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_239 <|
  hr
private theorem hr1l_00_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 2
      48 1
      1143 64 hr1l_00_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od2_259 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem hr1l_00_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 2
      48 1
      3 1 hr1l_00_od2_boxes = true :=
  hr1l_00_od2_ok_s0 <|
  hr1l_00_od2_ok_s1 <|
  hr1l_00_od2_ok_s2 <|
  hr1l_00_od2_ok_s3 <|
  hr1l_00_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
