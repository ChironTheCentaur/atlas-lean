/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500bbbCore

/-!
# Mixed Odd Chunk 2 for `[0.51805,0.5184]x[1.383146,1.3835]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b5art5_00bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5art5_00bbb_od2_0 :
    b5art5_00bbb_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_1 :
    b5art5_00bbb_odBoxOk 2
      ⟨50, 51, 16, 45, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_2 :
    b5art5_00bbb_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_3 :
    b5art5_00bbb_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_4 :
    b5art5_00bbb_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_5 :
    b5art5_00bbb_odBoxOk 2
      ⟨54, 55, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_6 :
    b5art5_00bbb_odBoxOk 2
      ⟨110, 111, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_7 :
    b5art5_00bbb_odBoxOk 2
      ⟨111, 112, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_8 :
    b5art5_00bbb_odBoxOk 2
      ⟨112, 113, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_9 :
    b5art5_00bbb_odBoxOk 2
      ⟨226, 227, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_10 :
    b5art5_00bbb_odBoxOk 2
      ⟨227, 228, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_11 :
    b5art5_00bbb_odBoxOk 2
      ⟨228, 229, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_12 :
    b5art5_00bbb_odBoxOk 2
      ⟨229, 230, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_13 :
    b5art5_00bbb_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_14 :
    b5art5_00bbb_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_15 :
    b5art5_00bbb_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_16 :
    b5art5_00bbb_odBoxOk 2
      ⟨233, 234, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_17 :
    b5art5_00bbb_odBoxOk 2
      ⟨234, 235, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_18 :
    b5art5_00bbb_odBoxOk 2
      ⟨235, 236, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_19 :
    b5art5_00bbb_odBoxOk 2
      ⟨236, 237, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_20 :
    b5art5_00bbb_odBoxOk 2
      ⟨237, 238, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_21 :
    b5art5_00bbb_odBoxOk 2
      ⟨476, 477, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_22 :
    b5art5_00bbb_odBoxOk 2
      ⟨477, 478, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_23 :
    b5art5_00bbb_odBoxOk 2
      ⟨478, 479, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_24 :
    b5art5_00bbb_odBoxOk 2
      ⟨479, 480, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_25 :
    b5art5_00bbb_odBoxOk 2
      ⟨480, 481, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_26 :
    b5art5_00bbb_odBoxOk 2
      ⟨481, 482, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_27 :
    b5art5_00bbb_odBoxOk 2
      ⟨482, 483, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_28 :
    b5art5_00bbb_odBoxOk 2
      ⟨483, 484, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_29 :
    b5art5_00bbb_odBoxOk 2
      ⟨484, 485, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_30 :
    b5art5_00bbb_odBoxOk 2
      ⟨485, 486, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_31 :
    b5art5_00bbb_odBoxOk 2
      ⟨486, 487, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_32 :
    b5art5_00bbb_odBoxOk 2
      ⟨487, 488, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_33 :
    b5art5_00bbb_odBoxOk 2
      ⟨488, 489, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_34 :
    b5art5_00bbb_odBoxOk 2
      ⟨489, 490, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_35 :
    b5art5_00bbb_odBoxOk 2
      ⟨490, 491, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_36 :
    b5art5_00bbb_odBoxOk 2
      ⟨491, 492, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_37 :
    b5art5_00bbb_odBoxOk 2
      ⟨492, 493, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_38 :
    b5art5_00bbb_odBoxOk 2
      ⟨493, 494, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_39 :
    b5art5_00bbb_odBoxOk 2
      ⟨494, 495, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_40 :
    b5art5_00bbb_odBoxOk 2
      ⟨495, 496, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_41 :
    b5art5_00bbb_odBoxOk 2
      ⟨496, 497, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_42 :
    b5art5_00bbb_odBoxOk 2
      ⟨497, 498, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_43 :
    b5art5_00bbb_odBoxOk 2
      ⟨498, 499, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_44 :
    b5art5_00bbb_odBoxOk 2
      ⟨499, 500, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_45 :
    b5art5_00bbb_odBoxOk 2
      ⟨500, 501, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_46 :
    b5art5_00bbb_odBoxOk 2
      ⟨501, 502, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_47 :
    b5art5_00bbb_odBoxOk 2
      ⟨502, 503, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_48 :
    b5art5_00bbb_odBoxOk 2
      ⟨503, 504, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_49 :
    b5art5_00bbb_odBoxOk 2
      ⟨504, 505, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_50 :
    b5art5_00bbb_odBoxOk 2
      ⟨505, 506, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_51 :
    b5art5_00bbb_odBoxOk 2
      ⟨506, 507, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_52 :
    b5art5_00bbb_odBoxOk 2
      ⟨507, 508, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_53 :
    b5art5_00bbb_odBoxOk 2
      ⟨508, 509, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_54 :
    b5art5_00bbb_odBoxOk 2
      ⟨509, 510, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_55 :
    b5art5_00bbb_odBoxOk 2
      ⟨510, 511, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_56 :
    b5art5_00bbb_odBoxOk 2
      ⟨511, 512, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_57 :
    b5art5_00bbb_odBoxOk 2
      ⟨256, 257, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_58 :
    b5art5_00bbb_odBoxOk 2
      ⟨257, 258, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_59 :
    b5art5_00bbb_odBoxOk 2
      ⟨258, 259, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_60 :
    b5art5_00bbb_odBoxOk 2
      ⟨259, 260, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_61 :
    b5art5_00bbb_odBoxOk 2
      ⟨260, 261, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_62 :
    b5art5_00bbb_odBoxOk 2
      ⟨261, 262, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_63 :
    b5art5_00bbb_odBoxOk 2
      ⟨262, 263, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_64 :
    b5art5_00bbb_odBoxOk 2
      ⟨263, 264, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_65 :
    b5art5_00bbb_odBoxOk 2
      ⟨264, 265, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_66 :
    b5art5_00bbb_odBoxOk 2
      ⟨530, 531, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_67 :
    b5art5_00bbb_odBoxOk 2
      ⟨531, 532, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_68 :
    b5art5_00bbb_odBoxOk 2
      ⟨532, 533, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_69 :
    b5art5_00bbb_odBoxOk 2
      ⟨533, 534, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_70 :
    b5art5_00bbb_odBoxOk 2
      ⟨534, 535, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_71 :
    b5art5_00bbb_odBoxOk 2
      ⟨535, 536, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_72 :
    b5art5_00bbb_odBoxOk 2
      ⟨536, 537, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_73 :
    b5art5_00bbb_odBoxOk 2
      ⟨537, 538, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_74 :
    b5art5_00bbb_odBoxOk 2
      ⟨538, 539, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_75 :
    b5art5_00bbb_odBoxOk 2
      ⟨539, 540, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_76 :
    b5art5_00bbb_odBoxOk 2
      ⟨540, 541, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_77 :
    b5art5_00bbb_odBoxOk 2
      ⟨541, 542, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_78 :
    b5art5_00bbb_odBoxOk 2
      ⟨542, 543, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_79 :
    b5art5_00bbb_odBoxOk 2
      ⟨543, 544, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_80 :
    b5art5_00bbb_odBoxOk 2
      ⟨544, 545, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_81 :
    b5art5_00bbb_odBoxOk 2
      ⟨545, 546, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_82 :
    b5art5_00bbb_odBoxOk 2
      ⟨546, 547, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_83 :
    b5art5_00bbb_odBoxOk 2
      ⟨547, 548, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_84 :
    b5art5_00bbb_odBoxOk 2
      ⟨548, 549, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_85 :
    b5art5_00bbb_odBoxOk 2
      ⟨549, 550, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_86 :
    b5art5_00bbb_odBoxOk 2
      ⟨550, 551, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_87 :
    b5art5_00bbb_odBoxOk 2
      ⟨551, 552, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_88 :
    b5art5_00bbb_odBoxOk 2
      ⟨552, 553, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_89 :
    b5art5_00bbb_odBoxOk 2
      ⟨553, 554, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_90 :
    b5art5_00bbb_odBoxOk 2
      ⟨554, 555, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_91 :
    b5art5_00bbb_odBoxOk 2
      ⟨555, 556, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_92 :
    b5art5_00bbb_odBoxOk 2
      ⟨556, 557, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_93 :
    b5art5_00bbb_odBoxOk 2
      ⟨557, 558, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_94 :
    b5art5_00bbb_odBoxOk 2
      ⟨558, 559, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_95 :
    b5art5_00bbb_odBoxOk 2
      ⟨559, 560, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_96 :
    b5art5_00bbb_odBoxOk 2
      ⟨1120, 1121, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_97 :
    b5art5_00bbb_odBoxOk 2
      ⟨1121, 1122, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_98 :
    b5art5_00bbb_odBoxOk 2
      ⟨1122, 1123, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_99 :
    b5art5_00bbb_odBoxOk 2
      ⟨1123, 1124, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_100 :
    b5art5_00bbb_odBoxOk 2
      ⟨1124, 1125, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_101 :
    b5art5_00bbb_odBoxOk 2
      ⟨1125, 1126, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_102 :
    b5art5_00bbb_odBoxOk 2
      ⟨1126, 1127, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_103 :
    b5art5_00bbb_odBoxOk 2
      ⟨1127, 1128, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_104 :
    b5art5_00bbb_odBoxOk 2
      ⟨1128, 1129, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_105 :
    b5art5_00bbb_odBoxOk 2
      ⟨1129, 1131, 256, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_106 :
    b5art5_00bbb_odBoxOk 2
      ⟨1131, 1133, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_107 :
    b5art5_00bbb_odBoxOk 2
      ⟨1133, 1135, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_108 :
    b5art5_00bbb_odBoxOk 2
      ⟨1135, 1137, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_109 :
    b5art5_00bbb_odBoxOk 2
      ⟨1137, 1139, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_110 :
    b5art5_00bbb_odBoxOk 2
      ⟨1139, 1141, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_111 :
    b5art5_00bbb_odBoxOk 2
      ⟨1141, 1143, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_112 :
    b5art5_00bbb_odBoxOk 2
      ⟨1143, 1145, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_113 :
    b5art5_00bbb_odBoxOk 2
      ⟨1145, 1147, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_114 :
    b5art5_00bbb_odBoxOk 2
      ⟨1147, 1149, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_115 :
    b5art5_00bbb_odBoxOk 2
      ⟨1149, 1151, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_116 :
    b5art5_00bbb_odBoxOk 2
      ⟨1151, 1153, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_117 :
    b5art5_00bbb_odBoxOk 2
      ⟨1153, 1155, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_118 :
    b5art5_00bbb_odBoxOk 2
      ⟨1155, 1157, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_119 :
    b5art5_00bbb_odBoxOk 2
      ⟨1157, 1159, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_120 :
    b5art5_00bbb_odBoxOk 2
      ⟨1159, 1161, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_121 :
    b5art5_00bbb_odBoxOk 2
      ⟨1161, 1163, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_122 :
    b5art5_00bbb_odBoxOk 2
      ⟨1163, 1165, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_123 :
    b5art5_00bbb_odBoxOk 2
      ⟨1165, 1167, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_124 :
    b5art5_00bbb_odBoxOk 2
      ⟨1167, 1171, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_125 :
    b5art5_00bbb_odBoxOk 2
      ⟨1171, 1175, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_126 :
    b5art5_00bbb_odBoxOk 2
      ⟨1175, 1179, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_127 :
    b5art5_00bbb_odBoxOk 2
      ⟨1179, 1183, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_128 :
    b5art5_00bbb_odBoxOk 2
      ⟨1183, 1187, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_129 :
    b5art5_00bbb_odBoxOk 2
      ⟨1187, 1191, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_130 :
    b5art5_00bbb_odBoxOk 2
      ⟨1191, 1195, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_131 :
    b5art5_00bbb_odBoxOk 2
      ⟨1195, 1199, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_132 :
    b5art5_00bbb_odBoxOk 2
      ⟨1199, 1203, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_133 :
    b5art5_00bbb_odBoxOk 2
      ⟨1203, 1207, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_134 :
    b5art5_00bbb_odBoxOk 2
      ⟨1207, 1211, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_135 :
    b5art5_00bbb_odBoxOk 2
      ⟨1211, 1215, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_136 :
    b5art5_00bbb_odBoxOk 2
      ⟨1215, 1219, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_137 :
    b5art5_00bbb_odBoxOk 2
      ⟨1219, 1223, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_138 :
    b5art5_00bbb_odBoxOk 2
      ⟨1223, 1227, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_139 :
    b5art5_00bbb_odBoxOk 2
      ⟨1227, 1231, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_140 :
    b5art5_00bbb_odBoxOk 2
      ⟨1231, 1235, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_141 :
    b5art5_00bbb_odBoxOk 2
      ⟨1235, 1239, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_142 :
    b5art5_00bbb_odBoxOk 2
      ⟨1239, 1243, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_143 :
    b5art5_00bbb_odBoxOk 2
      ⟨1243, 1247, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_144 :
    b5art5_00bbb_odBoxOk 2
      ⟨1247, 1255, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_145 :
    b5art5_00bbb_odBoxOk 2
      ⟨1255, 1263, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_146 :
    b5art5_00bbb_odBoxOk 2
      ⟨1263, 1271, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_147 :
    b5art5_00bbb_odBoxOk 2
      ⟨1271, 1279, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_148 :
    b5art5_00bbb_odBoxOk 2
      ⟨1279, 1287, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_149 :
    b5art5_00bbb_odBoxOk 2
      ⟨1287, 1295, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_150 :
    b5art5_00bbb_odBoxOk 2
      ⟨1295, 1303, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_151 :
    b5art5_00bbb_odBoxOk 2
      ⟨1303, 1311, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_152 :
    b5art5_00bbb_odBoxOk 2
      ⟨1311, 1319, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_153 :
    b5art5_00bbb_odBoxOk 2
      ⟨1319, 1327, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_154 :
    b5art5_00bbb_odBoxOk 2
      ⟨1327, 1335, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_155 :
    b5art5_00bbb_odBoxOk 2
      ⟨1335, 1343, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_156 :
    b5art5_00bbb_odBoxOk 2
      ⟨1343, 1351, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_157 :
    b5art5_00bbb_odBoxOk 2
      ⟨1351, 1359, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_158 :
    b5art5_00bbb_odBoxOk 2
      ⟨1359, 1367, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_159 :
    b5art5_00bbb_odBoxOk 2
      ⟨1367, 1375, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_160 :
    b5art5_00bbb_odBoxOk 2
      ⟨1375, 1383, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_161 :
    b5art5_00bbb_odBoxOk 2
      ⟨1383, 1391, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_162 :
    b5art5_00bbb_odBoxOk 2
      ⟨1391, 1399, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_163 :
    b5art5_00bbb_odBoxOk 2
      ⟨1399, 1407, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_164 :
    b5art5_00bbb_odBoxOk 2
      ⟨1407, 1415, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_165 :
    b5art5_00bbb_odBoxOk 2
      ⟨1415, 1423, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_166 :
    b5art5_00bbb_odBoxOk 2
      ⟨1423, 1431, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_167 :
    b5art5_00bbb_odBoxOk 2
      ⟨1431, 1439, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_168 :
    b5art5_00bbb_odBoxOk 2
      ⟨1439, 1447, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_169 :
    b5art5_00bbb_odBoxOk 2
      ⟨1447, 1455, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_170 :
    b5art5_00bbb_odBoxOk 2
      ⟨1455, 1463, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_171 :
    b5art5_00bbb_odBoxOk 2
      ⟨1463, 1471, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_172 :
    b5art5_00bbb_odBoxOk 2
      ⟨1471, 1479, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_173 :
    b5art5_00bbb_odBoxOk 2
      ⟨1479, 1487, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_174 :
    b5art5_00bbb_odBoxOk 2
      ⟨1487, 1495, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_175 :
    b5art5_00bbb_odBoxOk 2
      ⟨1495, 1503, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_176 :
    b5art5_00bbb_odBoxOk 2
      ⟨1503, 1511, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_177 :
    b5art5_00bbb_odBoxOk 2
      ⟨1511, 1519, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_178 :
    b5art5_00bbb_odBoxOk 2
      ⟨1519, 1527, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_179 :
    b5art5_00bbb_odBoxOk 2
      ⟨1527, 1535, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_180 :
    b5art5_00bbb_odBoxOk 2
      ⟨1535, 1543, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_181 :
    b5art5_00bbb_odBoxOk 2
      ⟨1543, 1551, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_182 :
    b5art5_00bbb_odBoxOk 2
      ⟨1551, 1559, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_183 :
    b5art5_00bbb_odBoxOk 2
      ⟨1559, 1567, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_184 :
    b5art5_00bbb_odBoxOk 2
      ⟨1567, 1575, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_185 :
    b5art5_00bbb_odBoxOk 2
      ⟨1575, 1583, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_186 :
    b5art5_00bbb_odBoxOk 2
      ⟨1583, 1591, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_187 :
    b5art5_00bbb_odBoxOk 2
      ⟨1591, 1599, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_188 :
    b5art5_00bbb_odBoxOk 2
      ⟨1599, 1607, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_189 :
    b5art5_00bbb_odBoxOk 2
      ⟨1607, 1615, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_190 :
    b5art5_00bbb_odBoxOk 2
      ⟨1615, 1623, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_191 :
    b5art5_00bbb_odBoxOk 2
      ⟨1623, 1631, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_192 :
    b5art5_00bbb_odBoxOk 2
      ⟨1631, 1639, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_193 :
    b5art5_00bbb_odBoxOk 2
      ⟨1639, 1647, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_194 :
    b5art5_00bbb_odBoxOk 2
      ⟨1647, 1655, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_195 :
    b5art5_00bbb_odBoxOk 2
      ⟨1655, 1663, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_196 :
    b5art5_00bbb_odBoxOk 2
      ⟨1663, 1671, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_197 :
    b5art5_00bbb_odBoxOk 2
      ⟨1671, 1679, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_198 :
    b5art5_00bbb_odBoxOk 2
      ⟨1679, 1687, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_199 :
    b5art5_00bbb_odBoxOk 2
      ⟨1687, 1695, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_200 :
    b5art5_00bbb_odBoxOk 2
      ⟨1695, 1703, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_201 :
    b5art5_00bbb_odBoxOk 2
      ⟨1703, 1711, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_202 :
    b5art5_00bbb_odBoxOk 2
      ⟨1711, 1719, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_203 :
    b5art5_00bbb_odBoxOk 2
      ⟨1719, 1727, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_204 :
    b5art5_00bbb_odBoxOk 2
      ⟨1727, 1735, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_205 :
    b5art5_00bbb_odBoxOk 2
      ⟨1735, 1743, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_206 :
    b5art5_00bbb_odBoxOk 2
      ⟨1743, 1751, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_207 :
    b5art5_00bbb_odBoxOk 2
      ⟨1751, 1759, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_208 :
    b5art5_00bbb_odBoxOk 2
      ⟨1759, 1767, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_209 :
    b5art5_00bbb_odBoxOk 2
      ⟨1767, 1775, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_210 :
    b5art5_00bbb_odBoxOk 2
      ⟨1775, 1783, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_211 :
    b5art5_00bbb_odBoxOk 2
      ⟨1783, 1791, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_212 :
    b5art5_00bbb_odBoxOk 2
      ⟨1791, 1799, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_213 :
    b5art5_00bbb_odBoxOk 2
      ⟨1799, 1807, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_214 :
    b5art5_00bbb_odBoxOk 2
      ⟨1807, 1815, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_215 :
    b5art5_00bbb_odBoxOk 2
      ⟨1815, 1823, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_216 :
    b5art5_00bbb_odBoxOk 2
      ⟨1823, 1831, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_217 :
    b5art5_00bbb_odBoxOk 2
      ⟨1831, 1839, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_218 :
    b5art5_00bbb_odBoxOk 2
      ⟨1839, 1847, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_219 :
    b5art5_00bbb_odBoxOk 2
      ⟨1847, 1855, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_220 :
    b5art5_00bbb_odBoxOk 2
      ⟨1855, 1863, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_221 :
    b5art5_00bbb_odBoxOk 2
      ⟨1863, 1871, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_222 :
    b5art5_00bbb_odBoxOk 2
      ⟨1871, 1879, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_223 :
    b5art5_00bbb_odBoxOk 2
      ⟨1879, 1895, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_224 :
    b5art5_00bbb_odBoxOk 2
      ⟨1895, 1911, 256, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_225 :
    b5art5_00bbb_odBoxOk 2
      ⟨1911, 1927, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_226 :
    b5art5_00bbb_odBoxOk 2
      ⟨1927, 1943, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_227 :
    b5art5_00bbb_odBoxOk 2
      ⟨1943, 1959, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_228 :
    b5art5_00bbb_odBoxOk 2
      ⟨1959, 1975, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_229 :
    b5art5_00bbb_odBoxOk 2
      ⟨1975, 1991, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_230 :
    b5art5_00bbb_odBoxOk 2
      ⟨1991, 2007, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_231 :
    b5art5_00bbb_odBoxOk 2
      ⟨2007, 2023, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_232 :
    b5art5_00bbb_odBoxOk 2
      ⟨2023, 2039, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_233 :
    b5art5_00bbb_odBoxOk 2
      ⟨2039, 2055, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_234 :
    b5art5_00bbb_odBoxOk 2
      ⟨2055, 2071, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_235 :
    b5art5_00bbb_odBoxOk 2
      ⟨2071, 2087, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_236 :
    b5art5_00bbb_odBoxOk 2
      ⟨2087, 2103, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_237 :
    b5art5_00bbb_odBoxOk 2
      ⟨2103, 2119, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_238 :
    b5art5_00bbb_odBoxOk 2
      ⟨2119, 2135, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_239 :
    b5art5_00bbb_odBoxOk 2
      ⟨2135, 2151, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_240 :
    b5art5_00bbb_odBoxOk 2
      ⟨2151, 2167, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_241 :
    b5art5_00bbb_odBoxOk 2
      ⟨2167, 2183, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_242 :
    b5art5_00bbb_odBoxOk 2
      ⟨2183, 2199, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_243 :
    b5art5_00bbb_odBoxOk 2
      ⟨2199, 2231, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_244 :
    b5art5_00bbb_odBoxOk 2
      ⟨2231, 2263, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_245 :
    b5art5_00bbb_odBoxOk 2
      ⟨2263, 2295, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_246 :
    b5art5_00bbb_odBoxOk 2
      ⟨2295, 2327, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_247 :
    b5art5_00bbb_odBoxOk 2
      ⟨2327, 2359, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_248 :
    b5art5_00bbb_odBoxOk 2
      ⟨2359, 2391, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_249 :
    b5art5_00bbb_odBoxOk 2
      ⟨2391, 2423, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_250 :
    b5art5_00bbb_odBoxOk 2
      ⟨2423, 2455, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_251 :
    b5art5_00bbb_odBoxOk 2
      ⟨2455, 2487, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_252 :
    b5art5_00bbb_odBoxOk 2
      ⟨2487, 2519, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_253 :
    b5art5_00bbb_odBoxOk 2
      ⟨2519, 2551, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_254 :
    b5art5_00bbb_odBoxOk 2
      ⟨2551, 2583, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_255 :
    b5art5_00bbb_odBoxOk 2
      ⟨2583, 2615, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_256 :
    b5art5_00bbb_odBoxOk 2
      ⟨2615, 2647, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_257 :
    b5art5_00bbb_odBoxOk 2
      ⟨2647, 2679, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_258 :
    b5art5_00bbb_odBoxOk 2
      ⟨2679, 2711, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_259 :
    b5art5_00bbb_odBoxOk 2
      ⟨2711, 2743, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_260 :
    b5art5_00bbb_odBoxOk 2
      ⟨2743, 2775, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_261 :
    b5art5_00bbb_odBoxOk 2
      ⟨2775, 2807, 256, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_262 :
    b5art5_00bbb_odBoxOk 2
      ⟨2807, 2871, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_263 :
    b5art5_00bbb_odBoxOk 2
      ⟨2871, 2935, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_264 :
    b5art5_00bbb_odBoxOk 2
      ⟨2935, 2999, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_265 :
    b5art5_00bbb_odBoxOk 2
      ⟨2999, 3063, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_266 :
    b5art5_00bbb_odBoxOk 2
      ⟨3063, 3127, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_267 :
    b5art5_00bbb_odBoxOk 2
      ⟨3127, 3191, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_268 :
    b5art5_00bbb_odBoxOk 2
      ⟨3191, 3255, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_269 :
    b5art5_00bbb_odBoxOk 2
      ⟨3255, 3319, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_270 :
    b5art5_00bbb_odBoxOk 2
      ⟨3319, 3383, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_271 :
    b5art5_00bbb_odBoxOk 2
      ⟨3383, 3447, 256, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_272 :
    b5art5_00bbb_odBoxOk 2
      ⟨3447, 3511, 256, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_273 :
    b5art5_00bbb_odBoxOk 2
      ⟨3511, 3575, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_274 :
    b5art5_00bbb_odBoxOk 2
      ⟨3575, 3639, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_275 :
    b5art5_00bbb_odBoxOk 2
      ⟨3639, 3703, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_276 :
    b5art5_00bbb_odBoxOk 2
      ⟨3703, 3767, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_277 :
    b5art5_00bbb_odBoxOk 2
      ⟨3767, 3831, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_278 :
    b5art5_00bbb_odBoxOk 2
      ⟨3831, 3895, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_279 :
    b5art5_00bbb_odBoxOk 2
      ⟨3895, 3959, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_280 :
    b5art5_00bbb_odBoxOk 2
      ⟨3959, 4023, 256, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_281 :
    b5art5_00bbb_odBoxOk 2
      ⟨4023, 4151, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_282 :
    b5art5_00bbb_odBoxOk 2
      ⟨4151, 4279, 256, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_283 :
    b5art5_00bbb_odBoxOk 2
      ⟨4279, 4407, 256, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_284 :
    b5art5_00bbb_odBoxOk 2
      ⟨4407, 4535, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_285 :
    b5art5_00bbb_odBoxOk 2
      ⟨4535, 4663, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_286 :
    b5art5_00bbb_odBoxOk 2
      ⟨4663, 4791, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_287 :
    b5art5_00bbb_odBoxOk 2
      ⟨4791, 4919, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_288 :
    b5art5_00bbb_odBoxOk 2
      ⟨4919, 5047, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_289 :
    b5art5_00bbb_odBoxOk 2
      ⟨5047, 5175, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_290 :
    b5art5_00bbb_odBoxOk 2
      ⟨5175, 5303, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_291 :
    b5art5_00bbb_odBoxOk 2
      ⟨5303, 5431, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_292 :
    b5art5_00bbb_odBoxOk 2
      ⟨5431, 5559, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_293 :
    b5art5_00bbb_odBoxOk 2
      ⟨5559, 5687, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_294 :
    b5art5_00bbb_odBoxOk 2
      ⟨5687, 5815, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_295 :
    b5art5_00bbb_odBoxOk 2
      ⟨5815, 5943, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_296 :
    b5art5_00bbb_odBoxOk 2
      ⟨5943, 6071, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_297 :
    b5art5_00bbb_odBoxOk 2
      ⟨6071, 6199, 256, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_298 :
    b5art5_00bbb_odBoxOk 2
      ⟨6199, 6327, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_299 :
    b5art5_00bbb_odBoxOk 2
      ⟨6327, 6583, 256, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_300 :
    b5art5_00bbb_odBoxOk 2
      ⟨6583, 6839, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_301 :
    b5art5_00bbb_odBoxOk 2
      ⟨6839, 7095, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_302 :
    b5art5_00bbb_odBoxOk 2
      ⟨7095, 7351, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_303 :
    b5art5_00bbb_odBoxOk 2
      ⟨7351, 7607, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_304 :
    b5art5_00bbb_odBoxOk 2
      ⟨7607, 7863, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_305 :
    b5art5_00bbb_odBoxOk 2
      ⟨7863, 8119, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_306 :
    b5art5_00bbb_odBoxOk 2
      ⟨8119, 8375, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_307 :
    b5art5_00bbb_odBoxOk 2
      ⟨8375, 8631, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_308 :
    b5art5_00bbb_odBoxOk 2
      ⟨8631, 8887, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_309 :
    b5art5_00bbb_odBoxOk 2
      ⟨8887, 9143, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_310 :
    b5art5_00bbb_odBoxOk 2
      ⟨9143, 9399, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_311 :
    b5art5_00bbb_odBoxOk 2
      ⟨9399, 9655, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_312 :
    b5art5_00bbb_odBoxOk 2
      ⟨9655, 9911, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_313 :
    b5art5_00bbb_odBoxOk 2
      ⟨9911, 10167, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_314 :
    b5art5_00bbb_odBoxOk 2
      ⟨10167, 10423, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_315 :
    b5art5_00bbb_odBoxOk 2
      ⟨10423, 10679, 256, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_316 :
    b5art5_00bbb_odBoxOk 2
      ⟨10679, 11191, 256, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_317 :
    b5art5_00bbb_odBoxOk 2
      ⟨11191, 11703, 256, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_318 :
    b5art5_00bbb_odBoxOk 2
      ⟨23406, 23991, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_319 :
    b5art5_00bbb_odBoxOk 2
      ⟨23991, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bbb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 2
      48 1
      259 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 2
      48 1
      3 1 (b5art5_00bbb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_59 <|
  hr
private theorem b5art5_00bbb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 2
      48 1
      1159 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 2
      48 1
      259 64 (b5art5_00bbb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_119 <|
  hr
private theorem b5art5_00bbb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 2
      48 1
      1535 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 2
      48 1
      1159 256 (b5art5_00bbb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_179 <|
  hr
private theorem b5art5_00bbb_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 2
      48 1
      2151 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 2
      48 1
      1535 256 (b5art5_00bbb_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_239 <|
  hr
private theorem b5art5_00bbb_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 2
      48 1
      6583 256 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 2
      48 1
      2151 256 (b5art5_00bbb_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_299 <|
  hr
private theorem b5art5_00bbb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 2
      48 1
      6583 256 b5art5_00bbb_od2_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bbb_od2_319 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5art5_00bbb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bbb_pPos b5art5_00bbb_pNeg b5art5_00bbb_pPosCol b5art5_00bbb_pNegCol
      124332 124416 331955 332040 240000 2
      48 1
      3 1 b5art5_00bbb_od2_boxes = true :=
  b5art5_00bbb_od2_ok_s0 <|
  b5art5_00bbb_od2_ok_s1 <|
  b5art5_00bbb_od2_ok_s2 <|
  b5art5_00bbb_od2_ok_s3 <|
  b5art5_00bbb_od2_ok_s4 <|
  b5art5_00bbb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
