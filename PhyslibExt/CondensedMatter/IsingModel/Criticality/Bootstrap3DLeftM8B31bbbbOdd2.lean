/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B31bbbbCore

/-!
# Mixed Odd Chunk 2 for `[0.5165,0.517]x[1.359375,1.36]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m8b_31bbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_31bbbb_od2_0 :
    m8b_31bbbb_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_1 :
    m8b_31bbbb_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_2 :
    m8b_31bbbb_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_3 :
    m8b_31bbbb_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_4 :
    m8b_31bbbb_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_5 :
    m8b_31bbbb_odBoxOk 2
      ⟨54, 55, 16, 45, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_6 :
    m8b_31bbbb_odBoxOk 2
      ⟨110, 111, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_7 :
    m8b_31bbbb_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_8 :
    m8b_31bbbb_odBoxOk 2
      ⟨224, 225, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_9 :
    m8b_31bbbb_odBoxOk 2
      ⟨225, 226, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_10 :
    m8b_31bbbb_odBoxOk 2
      ⟨226, 227, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_11 :
    m8b_31bbbb_odBoxOk 2
      ⟨227, 228, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_12 :
    m8b_31bbbb_odBoxOk 2
      ⟨228, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_13 :
    m8b_31bbbb_odBoxOk 2
      ⟨229, 230, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_14 :
    m8b_31bbbb_odBoxOk 2
      ⟨230, 231, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_15 :
    m8b_31bbbb_odBoxOk 2
      ⟨231, 232, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_16 :
    m8b_31bbbb_odBoxOk 2
      ⟨232, 233, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_17 :
    m8b_31bbbb_odBoxOk 2
      ⟨233, 234, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_18 :
    m8b_31bbbb_odBoxOk 2
      ⟨234, 235, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_19 :
    m8b_31bbbb_odBoxOk 2
      ⟨235, 236, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_20 :
    m8b_31bbbb_odBoxOk 2
      ⟨472, 473, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_21 :
    m8b_31bbbb_odBoxOk 2
      ⟨473, 474, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_22 :
    m8b_31bbbb_odBoxOk 2
      ⟨474, 475, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_23 :
    m8b_31bbbb_odBoxOk 2
      ⟨475, 476, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_24 :
    m8b_31bbbb_odBoxOk 2
      ⟨476, 477, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_25 :
    m8b_31bbbb_odBoxOk 2
      ⟨477, 478, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_26 :
    m8b_31bbbb_odBoxOk 2
      ⟨478, 479, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_27 :
    m8b_31bbbb_odBoxOk 2
      ⟨479, 480, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_28 :
    m8b_31bbbb_odBoxOk 2
      ⟨480, 481, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_29 :
    m8b_31bbbb_odBoxOk 2
      ⟨481, 482, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_30 :
    m8b_31bbbb_odBoxOk 2
      ⟨482, 483, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_31 :
    m8b_31bbbb_odBoxOk 2
      ⟨483, 484, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_32 :
    m8b_31bbbb_odBoxOk 2
      ⟨484, 485, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_33 :
    m8b_31bbbb_odBoxOk 2
      ⟨485, 486, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_34 :
    m8b_31bbbb_odBoxOk 2
      ⟨486, 487, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_35 :
    m8b_31bbbb_odBoxOk 2
      ⟨487, 488, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_36 :
    m8b_31bbbb_odBoxOk 2
      ⟨488, 489, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_37 :
    m8b_31bbbb_odBoxOk 2
      ⟨489, 490, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_38 :
    m8b_31bbbb_odBoxOk 2
      ⟨490, 491, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_39 :
    m8b_31bbbb_odBoxOk 2
      ⟨491, 492, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_40 :
    m8b_31bbbb_odBoxOk 2
      ⟨492, 493, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_41 :
    m8b_31bbbb_odBoxOk 2
      ⟨493, 494, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_42 :
    m8b_31bbbb_odBoxOk 2
      ⟨494, 495, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_43 :
    m8b_31bbbb_odBoxOk 2
      ⟨495, 496, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_44 :
    m8b_31bbbb_odBoxOk 2
      ⟨496, 497, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_45 :
    m8b_31bbbb_odBoxOk 2
      ⟨497, 498, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_46 :
    m8b_31bbbb_odBoxOk 2
      ⟨498, 499, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_47 :
    m8b_31bbbb_odBoxOk 2
      ⟨499, 500, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_48 :
    m8b_31bbbb_odBoxOk 2
      ⟨500, 501, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_49 :
    m8b_31bbbb_odBoxOk 2
      ⟨501, 502, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_50 :
    m8b_31bbbb_odBoxOk 2
      ⟨251, 252, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_51 :
    m8b_31bbbb_odBoxOk 2
      ⟨252, 253, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_52 :
    m8b_31bbbb_odBoxOk 2
      ⟨253, 254, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_53 :
    m8b_31bbbb_odBoxOk 2
      ⟨254, 255, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_54 :
    m8b_31bbbb_odBoxOk 2
      ⟨255, 256, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_55 :
    m8b_31bbbb_odBoxOk 2
      ⟨256, 257, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_56 :
    m8b_31bbbb_odBoxOk 2
      ⟨257, 258, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_57 :
    m8b_31bbbb_odBoxOk 2
      ⟨258, 259, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_58 :
    m8b_31bbbb_odBoxOk 2
      ⟨259, 260, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_59 :
    m8b_31bbbb_odBoxOk 2
      ⟨260, 261, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_60 :
    m8b_31bbbb_odBoxOk 2
      ⟨261, 262, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_61 :
    m8b_31bbbb_odBoxOk 2
      ⟨262, 263, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_62 :
    m8b_31bbbb_odBoxOk 2
      ⟨263, 264, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_63 :
    m8b_31bbbb_odBoxOk 2
      ⟨264, 265, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_64 :
    m8b_31bbbb_odBoxOk 2
      ⟨265, 266, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_65 :
    m8b_31bbbb_odBoxOk 2
      ⟨266, 267, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_66 :
    m8b_31bbbb_odBoxOk 2
      ⟨267, 268, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_67 :
    m8b_31bbbb_odBoxOk 2
      ⟨268, 269, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_68 :
    m8b_31bbbb_odBoxOk 2
      ⟨269, 270, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_69 :
    m8b_31bbbb_odBoxOk 2
      ⟨270, 271, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_70 :
    m8b_31bbbb_odBoxOk 2
      ⟨271, 272, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_71 :
    m8b_31bbbb_odBoxOk 2
      ⟨272, 273, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_72 :
    m8b_31bbbb_odBoxOk 2
      ⟨273, 274, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_73 :
    m8b_31bbbb_odBoxOk 2
      ⟨274, 275, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_74 :
    m8b_31bbbb_odBoxOk 2
      ⟨550, 551, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_75 :
    m8b_31bbbb_odBoxOk 2
      ⟨551, 552, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_76 :
    m8b_31bbbb_odBoxOk 2
      ⟨552, 553, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_77 :
    m8b_31bbbb_odBoxOk 2
      ⟨553, 554, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_78 :
    m8b_31bbbb_odBoxOk 2
      ⟨554, 555, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_79 :
    m8b_31bbbb_odBoxOk 2
      ⟨555, 556, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_80 :
    m8b_31bbbb_odBoxOk 2
      ⟨556, 557, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_81 :
    m8b_31bbbb_odBoxOk 2
      ⟨557, 558, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_82 :
    m8b_31bbbb_odBoxOk 2
      ⟨558, 559, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_83 :
    m8b_31bbbb_odBoxOk 2
      ⟨559, 560, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_84 :
    m8b_31bbbb_odBoxOk 2
      ⟨560, 561, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_85 :
    m8b_31bbbb_odBoxOk 2
      ⟨561, 562, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_86 :
    m8b_31bbbb_odBoxOk 2
      ⟨562, 563, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_87 :
    m8b_31bbbb_odBoxOk 2
      ⟨563, 564, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_88 :
    m8b_31bbbb_odBoxOk 2
      ⟨564, 565, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_89 :
    m8b_31bbbb_odBoxOk 2
      ⟨565, 566, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_90 :
    m8b_31bbbb_odBoxOk 2
      ⟨566, 567, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_91 :
    m8b_31bbbb_odBoxOk 2
      ⟨567, 568, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_92 :
    m8b_31bbbb_odBoxOk 2
      ⟨568, 569, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_93 :
    m8b_31bbbb_odBoxOk 2
      ⟨569, 570, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_94 :
    m8b_31bbbb_odBoxOk 2
      ⟨570, 571, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_95 :
    m8b_31bbbb_odBoxOk 2
      ⟨571, 572, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_96 :
    m8b_31bbbb_odBoxOk 2
      ⟨572, 573, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_97 :
    m8b_31bbbb_odBoxOk 2
      ⟨573, 574, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_98 :
    m8b_31bbbb_odBoxOk 2
      ⟨574, 575, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_99 :
    m8b_31bbbb_odBoxOk 2
      ⟨575, 576, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_100 :
    m8b_31bbbb_odBoxOk 2
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_101 :
    m8b_31bbbb_odBoxOk 2
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_102 :
    m8b_31bbbb_odBoxOk 2
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_103 :
    m8b_31bbbb_odBoxOk 2
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_104 :
    m8b_31bbbb_odBoxOk 2
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_105 :
    m8b_31bbbb_odBoxOk 2
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_106 :
    m8b_31bbbb_odBoxOk 2
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_107 :
    m8b_31bbbb_odBoxOk 2
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_108 :
    m8b_31bbbb_odBoxOk 2
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_109 :
    m8b_31bbbb_odBoxOk 2
      ⟨585, 587, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_110 :
    m8b_31bbbb_odBoxOk 2
      ⟨587, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_111 :
    m8b_31bbbb_odBoxOk 2
      ⟨589, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_112 :
    m8b_31bbbb_odBoxOk 2
      ⟨591, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_113 :
    m8b_31bbbb_odBoxOk 2
      ⟨593, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_114 :
    m8b_31bbbb_odBoxOk 2
      ⟨595, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_115 :
    m8b_31bbbb_odBoxOk 2
      ⟨597, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_116 :
    m8b_31bbbb_odBoxOk 2
      ⟨599, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_117 :
    m8b_31bbbb_odBoxOk 2
      ⟨601, 603, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_118 :
    m8b_31bbbb_odBoxOk 2
      ⟨603, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_119 :
    m8b_31bbbb_odBoxOk 2
      ⟨605, 607, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_120 :
    m8b_31bbbb_odBoxOk 2
      ⟨607, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_121 :
    m8b_31bbbb_odBoxOk 2
      ⟨609, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_122 :
    m8b_31bbbb_odBoxOk 2
      ⟨611, 613, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_123 :
    m8b_31bbbb_odBoxOk 2
      ⟨613, 615, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_124 :
    m8b_31bbbb_odBoxOk 2
      ⟨615, 617, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_125 :
    m8b_31bbbb_odBoxOk 2
      ⟨617, 619, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_126 :
    m8b_31bbbb_odBoxOk 2
      ⟨619, 623, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_127 :
    m8b_31bbbb_odBoxOk 2
      ⟨623, 627, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_128 :
    m8b_31bbbb_odBoxOk 2
      ⟨627, 631, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_129 :
    m8b_31bbbb_odBoxOk 2
      ⟨631, 635, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_130 :
    m8b_31bbbb_odBoxOk 2
      ⟨635, 639, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_131 :
    m8b_31bbbb_odBoxOk 2
      ⟨639, 643, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_132 :
    m8b_31bbbb_odBoxOk 2
      ⟨643, 647, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_133 :
    m8b_31bbbb_odBoxOk 2
      ⟨647, 651, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_134 :
    m8b_31bbbb_odBoxOk 2
      ⟨651, 655, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_135 :
    m8b_31bbbb_odBoxOk 2
      ⟨655, 659, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_136 :
    m8b_31bbbb_odBoxOk 2
      ⟨659, 663, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_137 :
    m8b_31bbbb_odBoxOk 2
      ⟨663, 667, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_138 :
    m8b_31bbbb_odBoxOk 2
      ⟨667, 671, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_139 :
    m8b_31bbbb_odBoxOk 2
      ⟨671, 675, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_140 :
    m8b_31bbbb_odBoxOk 2
      ⟨675, 679, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_141 :
    m8b_31bbbb_odBoxOk 2
      ⟨679, 683, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_142 :
    m8b_31bbbb_odBoxOk 2
      ⟨683, 687, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_143 :
    m8b_31bbbb_odBoxOk 2
      ⟨687, 691, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_144 :
    m8b_31bbbb_odBoxOk 2
      ⟨691, 695, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_145 :
    m8b_31bbbb_odBoxOk 2
      ⟨695, 699, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_146 :
    m8b_31bbbb_odBoxOk 2
      ⟨699, 703, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_147 :
    m8b_31bbbb_odBoxOk 2
      ⟨703, 707, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_148 :
    m8b_31bbbb_odBoxOk 2
      ⟨707, 711, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_149 :
    m8b_31bbbb_odBoxOk 2
      ⟨711, 719, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_150 :
    m8b_31bbbb_odBoxOk 2
      ⟨719, 727, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_151 :
    m8b_31bbbb_odBoxOk 2
      ⟨727, 735, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_152 :
    m8b_31bbbb_odBoxOk 2
      ⟨735, 743, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_153 :
    m8b_31bbbb_odBoxOk 2
      ⟨743, 751, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_154 :
    m8b_31bbbb_odBoxOk 2
      ⟨751, 759, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_155 :
    m8b_31bbbb_odBoxOk 2
      ⟨759, 767, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_156 :
    m8b_31bbbb_odBoxOk 2
      ⟨767, 775, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_157 :
    m8b_31bbbb_odBoxOk 2
      ⟨775, 783, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_158 :
    m8b_31bbbb_odBoxOk 2
      ⟨783, 791, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_159 :
    m8b_31bbbb_odBoxOk 2
      ⟨791, 799, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_160 :
    m8b_31bbbb_odBoxOk 2
      ⟨799, 807, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_161 :
    m8b_31bbbb_odBoxOk 2
      ⟨807, 815, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_162 :
    m8b_31bbbb_odBoxOk 2
      ⟨815, 823, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_163 :
    m8b_31bbbb_odBoxOk 2
      ⟨823, 831, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_164 :
    m8b_31bbbb_odBoxOk 2
      ⟨831, 839, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_165 :
    m8b_31bbbb_odBoxOk 2
      ⟨839, 847, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_166 :
    m8b_31bbbb_odBoxOk 2
      ⟨847, 855, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_167 :
    m8b_31bbbb_odBoxOk 2
      ⟨855, 863, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_168 :
    m8b_31bbbb_odBoxOk 2
      ⟨863, 871, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_169 :
    m8b_31bbbb_odBoxOk 2
      ⟨871, 879, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_170 :
    m8b_31bbbb_odBoxOk 2
      ⟨879, 887, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_171 :
    m8b_31bbbb_odBoxOk 2
      ⟨887, 895, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_172 :
    m8b_31bbbb_odBoxOk 2
      ⟨895, 903, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_173 :
    m8b_31bbbb_odBoxOk 2
      ⟨903, 911, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_174 :
    m8b_31bbbb_odBoxOk 2
      ⟨911, 919, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_175 :
    m8b_31bbbb_odBoxOk 2
      ⟨919, 927, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_176 :
    m8b_31bbbb_odBoxOk 2
      ⟨927, 935, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_177 :
    m8b_31bbbb_odBoxOk 2
      ⟨935, 943, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_178 :
    m8b_31bbbb_odBoxOk 2
      ⟨943, 951, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_179 :
    m8b_31bbbb_odBoxOk 2
      ⟨951, 959, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_180 :
    m8b_31bbbb_odBoxOk 2
      ⟨959, 967, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_181 :
    m8b_31bbbb_odBoxOk 2
      ⟨967, 975, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_182 :
    m8b_31bbbb_odBoxOk 2
      ⟨975, 983, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_183 :
    m8b_31bbbb_odBoxOk 2
      ⟨983, 991, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_184 :
    m8b_31bbbb_odBoxOk 2
      ⟨991, 999, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_185 :
    m8b_31bbbb_odBoxOk 2
      ⟨999, 1007, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_186 :
    m8b_31bbbb_odBoxOk 2
      ⟨1007, 1015, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_187 :
    m8b_31bbbb_odBoxOk 2
      ⟨1015, 1023, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_188 :
    m8b_31bbbb_odBoxOk 2
      ⟨1023, 1031, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_189 :
    m8b_31bbbb_odBoxOk 2
      ⟨1031, 1039, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_190 :
    m8b_31bbbb_odBoxOk 2
      ⟨1039, 1047, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_191 :
    m8b_31bbbb_odBoxOk 2
      ⟨1047, 1055, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_192 :
    m8b_31bbbb_odBoxOk 2
      ⟨1055, 1063, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_193 :
    m8b_31bbbb_odBoxOk 2
      ⟨1063, 1071, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_194 :
    m8b_31bbbb_odBoxOk 2
      ⟨1071, 1079, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_195 :
    m8b_31bbbb_odBoxOk 2
      ⟨1079, 1087, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_196 :
    m8b_31bbbb_odBoxOk 2
      ⟨1087, 1095, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_197 :
    m8b_31bbbb_odBoxOk 2
      ⟨1095, 1103, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_198 :
    m8b_31bbbb_odBoxOk 2
      ⟨1103, 1111, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_199 :
    m8b_31bbbb_odBoxOk 2
      ⟨1111, 1119, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_200 :
    m8b_31bbbb_odBoxOk 2
      ⟨1119, 1127, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_201 :
    m8b_31bbbb_odBoxOk 2
      ⟨1127, 1143, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_202 :
    m8b_31bbbb_odBoxOk 2
      ⟨1143, 1159, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_203 :
    m8b_31bbbb_odBoxOk 2
      ⟨1159, 1175, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_204 :
    m8b_31bbbb_odBoxOk 2
      ⟨1175, 1191, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_205 :
    m8b_31bbbb_odBoxOk 2
      ⟨1191, 1207, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_206 :
    m8b_31bbbb_odBoxOk 2
      ⟨1207, 1223, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_207 :
    m8b_31bbbb_odBoxOk 2
      ⟨1223, 1239, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_208 :
    m8b_31bbbb_odBoxOk 2
      ⟨1239, 1255, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_209 :
    m8b_31bbbb_odBoxOk 2
      ⟨1255, 1271, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_210 :
    m8b_31bbbb_odBoxOk 2
      ⟨1271, 1287, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_211 :
    m8b_31bbbb_odBoxOk 2
      ⟨1287, 1303, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_212 :
    m8b_31bbbb_odBoxOk 2
      ⟨1303, 1319, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_213 :
    m8b_31bbbb_odBoxOk 2
      ⟨1319, 1335, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_214 :
    m8b_31bbbb_odBoxOk 2
      ⟨1335, 1351, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_215 :
    m8b_31bbbb_odBoxOk 2
      ⟨1351, 1367, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_216 :
    m8b_31bbbb_odBoxOk 2
      ⟨1367, 1383, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_217 :
    m8b_31bbbb_odBoxOk 2
      ⟨1383, 1399, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_218 :
    m8b_31bbbb_odBoxOk 2
      ⟨1399, 1415, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_219 :
    m8b_31bbbb_odBoxOk 2
      ⟨1415, 1431, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_220 :
    m8b_31bbbb_odBoxOk 2
      ⟨1431, 1447, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_221 :
    m8b_31bbbb_odBoxOk 2
      ⟨1447, 1463, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_222 :
    m8b_31bbbb_odBoxOk 2
      ⟨1463, 1479, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_223 :
    m8b_31bbbb_odBoxOk 2
      ⟨1479, 1511, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_224 :
    m8b_31bbbb_odBoxOk 2
      ⟨1511, 1543, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_225 :
    m8b_31bbbb_odBoxOk 2
      ⟨1543, 1575, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_226 :
    m8b_31bbbb_odBoxOk 2
      ⟨1575, 1607, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_227 :
    m8b_31bbbb_odBoxOk 2
      ⟨1607, 1639, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_228 :
    m8b_31bbbb_odBoxOk 2
      ⟨1639, 1671, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_229 :
    m8b_31bbbb_odBoxOk 2
      ⟨1671, 1703, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_230 :
    m8b_31bbbb_odBoxOk 2
      ⟨1703, 1735, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_231 :
    m8b_31bbbb_odBoxOk 2
      ⟨1735, 1767, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_232 :
    m8b_31bbbb_odBoxOk 2
      ⟨1767, 1799, 128, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_233 :
    m8b_31bbbb_odBoxOk 2
      ⟨1799, 1831, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_234 :
    m8b_31bbbb_odBoxOk 2
      ⟨1831, 1863, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_235 :
    m8b_31bbbb_odBoxOk 2
      ⟨1863, 1895, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_236 :
    m8b_31bbbb_odBoxOk 2
      ⟨1895, 1927, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_237 :
    m8b_31bbbb_odBoxOk 2
      ⟨1927, 1959, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_238 :
    m8b_31bbbb_odBoxOk 2
      ⟨1959, 1991, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_239 :
    m8b_31bbbb_odBoxOk 2
      ⟨1991, 2023, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_240 :
    m8b_31bbbb_odBoxOk 2
      ⟨2023, 2087, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_241 :
    m8b_31bbbb_odBoxOk 2
      ⟨2087, 2151, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_242 :
    m8b_31bbbb_odBoxOk 2
      ⟨2151, 2215, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_243 :
    m8b_31bbbb_odBoxOk 2
      ⟨2215, 2279, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_244 :
    m8b_31bbbb_odBoxOk 2
      ⟨2279, 2343, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_245 :
    m8b_31bbbb_odBoxOk 2
      ⟨2343, 2407, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_246 :
    m8b_31bbbb_odBoxOk 2
      ⟨2407, 2471, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_247 :
    m8b_31bbbb_odBoxOk 2
      ⟨2471, 2535, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_248 :
    m8b_31bbbb_odBoxOk 2
      ⟨2535, 2599, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_249 :
    m8b_31bbbb_odBoxOk 2
      ⟨2599, 2663, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_250 :
    m8b_31bbbb_odBoxOk 2
      ⟨2663, 2727, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_251 :
    m8b_31bbbb_odBoxOk 2
      ⟨2727, 2791, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_252 :
    m8b_31bbbb_odBoxOk 2
      ⟨2791, 2855, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_253 :
    m8b_31bbbb_odBoxOk 2
      ⟨2855, 2919, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_254 :
    m8b_31bbbb_odBoxOk 2
      ⟨2919, 2983, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_255 :
    m8b_31bbbb_odBoxOk 2
      ⟨2983, 3047, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_256 :
    m8b_31bbbb_odBoxOk 2
      ⟨3047, 3175, 128, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_257 :
    m8b_31bbbb_odBoxOk 2
      ⟨3175, 3303, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_258 :
    m8b_31bbbb_odBoxOk 2
      ⟨3303, 3431, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_259 :
    m8b_31bbbb_odBoxOk 2
      ⟨3431, 3559, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_260 :
    m8b_31bbbb_odBoxOk 2
      ⟨3559, 3687, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_261 :
    m8b_31bbbb_odBoxOk 2
      ⟨3687, 3815, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_262 :
    m8b_31bbbb_odBoxOk 2
      ⟨3815, 3943, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_263 :
    m8b_31bbbb_odBoxOk 2
      ⟨3943, 4071, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_264 :
    m8b_31bbbb_odBoxOk 2
      ⟨4071, 4199, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_265 :
    m8b_31bbbb_odBoxOk 2
      ⟨4199, 4327, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_266 :
    m8b_31bbbb_odBoxOk 2
      ⟨4327, 4455, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_267 :
    m8b_31bbbb_odBoxOk 2
      ⟨4455, 4583, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_268 :
    m8b_31bbbb_odBoxOk 2
      ⟨4583, 4711, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_269 :
    m8b_31bbbb_odBoxOk 2
      ⟨4711, 4839, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_270 :
    m8b_31bbbb_odBoxOk 2
      ⟨4839, 4967, 128, 11, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_271 :
    m8b_31bbbb_odBoxOk 2
      ⟨4967, 5223, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_272 :
    m8b_31bbbb_odBoxOk 2
      ⟨5223, 5479, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_273 :
    m8b_31bbbb_odBoxOk 2
      ⟨5479, 5735, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_274 :
    m8b_31bbbb_odBoxOk 2
      ⟨11470, 11879, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_275 :
    m8b_31bbbb_odBoxOk 2
      ⟨11879, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_31bbbb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bbbb_pPos m8b_31bbbb_pNeg m8b_31bbbb_pPosCol m8b_31bbbb_pNegCol
      4132 4136 10875 10880 8000 2
      48 1
      261 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bbbb_pPos m8b_31bbbb_pNeg m8b_31bbbb_pPosCol m8b_31bbbb_pNegCol
      4132 4136 10875 10880 8000 2
      48 1
      3 1 (m8b_31bbbb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_59 <|
  hr
private theorem m8b_31bbbb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bbbb_pPos m8b_31bbbb_pNeg m8b_31bbbb_pPosCol m8b_31bbbb_pNegCol
      4132 4136 10875 10880 8000 2
      48 1
      607 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bbbb_pPos m8b_31bbbb_pNeg m8b_31bbbb_pPosCol m8b_31bbbb_pNegCol
      4132 4136 10875 10880 8000 2
      48 1
      261 64 (m8b_31bbbb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_119 <|
  hr
private theorem m8b_31bbbb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bbbb_pPos m8b_31bbbb_pNeg m8b_31bbbb_pPosCol m8b_31bbbb_pNegCol
      4132 4136 10875 10880 8000 2
      48 1
      959 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bbbb_pPos m8b_31bbbb_pNeg m8b_31bbbb_pPosCol m8b_31bbbb_pNegCol
      4132 4136 10875 10880 8000 2
      48 1
      607 128 (m8b_31bbbb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_179 <|
  hr
private theorem m8b_31bbbb_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bbbb_pPos m8b_31bbbb_pNeg m8b_31bbbb_pPosCol m8b_31bbbb_pNegCol
      4132 4136 10875 10880 8000 2
      48 1
      2023 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bbbb_pPos m8b_31bbbb_pNeg m8b_31bbbb_pPosCol m8b_31bbbb_pNegCol
      4132 4136 10875 10880 8000 2
      48 1
      959 128 (m8b_31bbbb_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_239 <|
  hr
private theorem m8b_31bbbb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bbbb_pPos m8b_31bbbb_pNeg m8b_31bbbb_pPosCol m8b_31bbbb_pNegCol
      4132 4136 10875 10880 8000 2
      48 1
      2023 128 m8b_31bbbb_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_31bbbb_od2_275 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_31bbbb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_31bbbb_pPos m8b_31bbbb_pNeg m8b_31bbbb_pPosCol m8b_31bbbb_pNegCol
      4132 4136 10875 10880 8000 2
      48 1
      3 1 m8b_31bbbb_od2_boxes = true :=
  m8b_31bbbb_od2_ok_s0 <|
  m8b_31bbbb_od2_ok_s1 <|
  m8b_31bbbb_od2_ok_s2 <|
  m8b_31bbbb_od2_ok_s3 <|
  m8b_31bbbb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
