/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9SeamBB00bbCore

/-!
# Mixed Odd Chunk 2 for `[0.5165,0.517]x[1.373,1.3735]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9sbb_00bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sbb_00bb_od2_0 :
    m9sbb_00bb_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_1 :
    m9sbb_00bb_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_2 :
    m9sbb_00bb_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_3 :
    m9sbb_00bb_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_4 :
    m9sbb_00bb_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_5 :
    m9sbb_00bb_odBoxOk 2
      ⟨54, 55, 16, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_6 :
    m9sbb_00bb_odBoxOk 2
      ⟨110, 111, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_7 :
    m9sbb_00bb_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_8 :
    m9sbb_00bb_odBoxOk 2
      ⟨224, 225, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_9 :
    m9sbb_00bb_odBoxOk 2
      ⟨225, 226, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_10 :
    m9sbb_00bb_odBoxOk 2
      ⟨226, 227, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_11 :
    m9sbb_00bb_odBoxOk 2
      ⟨227, 228, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_12 :
    m9sbb_00bb_odBoxOk 2
      ⟨228, 229, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_13 :
    m9sbb_00bb_odBoxOk 2
      ⟨229, 230, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_14 :
    m9sbb_00bb_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_15 :
    m9sbb_00bb_odBoxOk 2
      ⟨231, 232, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_16 :
    m9sbb_00bb_odBoxOk 2
      ⟨232, 233, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_17 :
    m9sbb_00bb_odBoxOk 2
      ⟨233, 234, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_18 :
    m9sbb_00bb_odBoxOk 2
      ⟨234, 235, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_19 :
    m9sbb_00bb_odBoxOk 2
      ⟨235, 236, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_20 :
    m9sbb_00bb_odBoxOk 2
      ⟨236, 237, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_21 :
    m9sbb_00bb_odBoxOk 2
      ⟨237, 238, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_22 :
    m9sbb_00bb_odBoxOk 2
      ⟨238, 239, 64, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_23 :
    m9sbb_00bb_odBoxOk 2
      ⟨478, 479, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_24 :
    m9sbb_00bb_odBoxOk 2
      ⟨479, 480, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_25 :
    m9sbb_00bb_odBoxOk 2
      ⟨480, 481, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_26 :
    m9sbb_00bb_odBoxOk 2
      ⟨481, 482, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_27 :
    m9sbb_00bb_odBoxOk 2
      ⟨482, 483, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_28 :
    m9sbb_00bb_odBoxOk 2
      ⟨483, 484, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_29 :
    m9sbb_00bb_odBoxOk 2
      ⟨484, 485, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_30 :
    m9sbb_00bb_odBoxOk 2
      ⟨485, 486, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_31 :
    m9sbb_00bb_odBoxOk 2
      ⟨486, 487, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_32 :
    m9sbb_00bb_odBoxOk 2
      ⟨487, 488, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_33 :
    m9sbb_00bb_odBoxOk 2
      ⟨488, 489, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_34 :
    m9sbb_00bb_odBoxOk 2
      ⟨489, 490, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_35 :
    m9sbb_00bb_odBoxOk 2
      ⟨490, 491, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_36 :
    m9sbb_00bb_odBoxOk 2
      ⟨491, 492, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_37 :
    m9sbb_00bb_odBoxOk 2
      ⟨492, 493, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_38 :
    m9sbb_00bb_odBoxOk 2
      ⟨493, 494, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_39 :
    m9sbb_00bb_odBoxOk 2
      ⟨494, 495, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_40 :
    m9sbb_00bb_odBoxOk 2
      ⟨495, 496, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_41 :
    m9sbb_00bb_odBoxOk 2
      ⟨496, 497, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_42 :
    m9sbb_00bb_odBoxOk 2
      ⟨497, 498, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_43 :
    m9sbb_00bb_odBoxOk 2
      ⟨498, 499, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_44 :
    m9sbb_00bb_odBoxOk 2
      ⟨499, 500, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_45 :
    m9sbb_00bb_odBoxOk 2
      ⟨500, 501, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_46 :
    m9sbb_00bb_odBoxOk 2
      ⟨501, 502, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_47 :
    m9sbb_00bb_odBoxOk 2
      ⟨502, 503, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_48 :
    m9sbb_00bb_odBoxOk 2
      ⟨503, 504, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_49 :
    m9sbb_00bb_odBoxOk 2
      ⟨504, 505, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_50 :
    m9sbb_00bb_odBoxOk 2
      ⟨505, 506, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_51 :
    m9sbb_00bb_odBoxOk 2
      ⟨506, 507, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_52 :
    m9sbb_00bb_odBoxOk 2
      ⟨507, 508, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_53 :
    m9sbb_00bb_odBoxOk 2
      ⟨508, 509, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_54 :
    m9sbb_00bb_odBoxOk 2
      ⟨509, 510, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_55 :
    m9sbb_00bb_odBoxOk 2
      ⟨510, 511, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_56 :
    m9sbb_00bb_odBoxOk 2
      ⟨511, 512, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_57 :
    m9sbb_00bb_odBoxOk 2
      ⟨512, 513, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_58 :
    m9sbb_00bb_odBoxOk 2
      ⟨513, 514, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_59 :
    m9sbb_00bb_odBoxOk 2
      ⟨514, 515, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_60 :
    m9sbb_00bb_odBoxOk 2
      ⟨515, 516, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_61 :
    m9sbb_00bb_odBoxOk 2
      ⟨516, 517, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_62 :
    m9sbb_00bb_odBoxOk 2
      ⟨517, 518, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_63 :
    m9sbb_00bb_odBoxOk 2
      ⟨518, 519, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_64 :
    m9sbb_00bb_odBoxOk 2
      ⟨519, 520, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_65 :
    m9sbb_00bb_odBoxOk 2
      ⟨520, 521, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_66 :
    m9sbb_00bb_odBoxOk 2
      ⟨521, 522, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_67 :
    m9sbb_00bb_odBoxOk 2
      ⟨522, 523, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_68 :
    m9sbb_00bb_odBoxOk 2
      ⟨523, 524, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_69 :
    m9sbb_00bb_odBoxOk 2
      ⟨524, 525, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_70 :
    m9sbb_00bb_odBoxOk 2
      ⟨525, 526, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_71 :
    m9sbb_00bb_odBoxOk 2
      ⟨526, 527, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_72 :
    m9sbb_00bb_odBoxOk 2
      ⟨527, 528, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_73 :
    m9sbb_00bb_odBoxOk 2
      ⟨528, 529, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_74 :
    m9sbb_00bb_odBoxOk 2
      ⟨529, 530, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_75 :
    m9sbb_00bb_odBoxOk 2
      ⟨530, 531, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_76 :
    m9sbb_00bb_odBoxOk 2
      ⟨531, 532, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_77 :
    m9sbb_00bb_odBoxOk 2
      ⟨532, 533, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_78 :
    m9sbb_00bb_odBoxOk 2
      ⟨533, 534, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_79 :
    m9sbb_00bb_odBoxOk 2
      ⟨534, 535, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_80 :
    m9sbb_00bb_odBoxOk 2
      ⟨535, 536, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_81 :
    m9sbb_00bb_odBoxOk 2
      ⟨536, 537, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_82 :
    m9sbb_00bb_odBoxOk 2
      ⟨537, 538, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_83 :
    m9sbb_00bb_odBoxOk 2
      ⟨538, 539, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_84 :
    m9sbb_00bb_odBoxOk 2
      ⟨539, 540, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_85 :
    m9sbb_00bb_odBoxOk 2
      ⟨540, 541, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_86 :
    m9sbb_00bb_odBoxOk 2
      ⟨541, 542, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_87 :
    m9sbb_00bb_odBoxOk 2
      ⟨542, 543, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_88 :
    m9sbb_00bb_odBoxOk 2
      ⟨543, 544, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_89 :
    m9sbb_00bb_odBoxOk 2
      ⟨544, 545, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_90 :
    m9sbb_00bb_odBoxOk 2
      ⟨545, 546, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_91 :
    m9sbb_00bb_odBoxOk 2
      ⟨546, 547, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_92 :
    m9sbb_00bb_odBoxOk 2
      ⟨547, 548, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_93 :
    m9sbb_00bb_odBoxOk 2
      ⟨548, 549, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_94 :
    m9sbb_00bb_odBoxOk 2
      ⟨549, 550, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_95 :
    m9sbb_00bb_odBoxOk 2
      ⟨550, 551, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_96 :
    m9sbb_00bb_odBoxOk 2
      ⟨551, 552, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_97 :
    m9sbb_00bb_odBoxOk 2
      ⟨552, 553, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_98 :
    m9sbb_00bb_odBoxOk 2
      ⟨553, 554, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_99 :
    m9sbb_00bb_odBoxOk 2
      ⟨554, 555, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_100 :
    m9sbb_00bb_odBoxOk 2
      ⟨555, 556, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_101 :
    m9sbb_00bb_odBoxOk 2
      ⟨556, 557, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_102 :
    m9sbb_00bb_odBoxOk 2
      ⟨557, 558, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_103 :
    m9sbb_00bb_odBoxOk 2
      ⟨558, 559, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_104 :
    m9sbb_00bb_odBoxOk 2
      ⟨559, 560, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_105 :
    m9sbb_00bb_odBoxOk 2
      ⟨560, 561, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_106 :
    m9sbb_00bb_odBoxOk 2
      ⟨561, 562, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_107 :
    m9sbb_00bb_odBoxOk 2
      ⟨562, 563, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_108 :
    m9sbb_00bb_odBoxOk 2
      ⟨563, 564, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_109 :
    m9sbb_00bb_odBoxOk 2
      ⟨564, 565, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_110 :
    m9sbb_00bb_odBoxOk 2
      ⟨565, 566, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_111 :
    m9sbb_00bb_odBoxOk 2
      ⟨566, 567, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_112 :
    m9sbb_00bb_odBoxOk 2
      ⟨567, 568, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_113 :
    m9sbb_00bb_odBoxOk 2
      ⟨568, 569, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_114 :
    m9sbb_00bb_odBoxOk 2
      ⟨569, 570, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_115 :
    m9sbb_00bb_odBoxOk 2
      ⟨570, 571, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_116 :
    m9sbb_00bb_odBoxOk 2
      ⟨571, 572, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_117 :
    m9sbb_00bb_odBoxOk 2
      ⟨572, 573, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_118 :
    m9sbb_00bb_odBoxOk 2
      ⟨573, 574, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_119 :
    m9sbb_00bb_odBoxOk 2
      ⟨574, 575, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_120 :
    m9sbb_00bb_odBoxOk 2
      ⟨575, 576, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_121 :
    m9sbb_00bb_odBoxOk 2
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_122 :
    m9sbb_00bb_odBoxOk 2
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_123 :
    m9sbb_00bb_odBoxOk 2
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_124 :
    m9sbb_00bb_odBoxOk 2
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_125 :
    m9sbb_00bb_odBoxOk 2
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_126 :
    m9sbb_00bb_odBoxOk 2
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_127 :
    m9sbb_00bb_odBoxOk 2
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_128 :
    m9sbb_00bb_odBoxOk 2
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_129 :
    m9sbb_00bb_odBoxOk 2
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_130 :
    m9sbb_00bb_odBoxOk 2
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_131 :
    m9sbb_00bb_odBoxOk 2
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_132 :
    m9sbb_00bb_odBoxOk 2
      ⟨587, 589, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_133 :
    m9sbb_00bb_odBoxOk 2
      ⟨589, 591, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_134 :
    m9sbb_00bb_odBoxOk 2
      ⟨591, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_135 :
    m9sbb_00bb_odBoxOk 2
      ⟨593, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_136 :
    m9sbb_00bb_odBoxOk 2
      ⟨595, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_137 :
    m9sbb_00bb_odBoxOk 2
      ⟨597, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_138 :
    m9sbb_00bb_odBoxOk 2
      ⟨599, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_139 :
    m9sbb_00bb_odBoxOk 2
      ⟨601, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_140 :
    m9sbb_00bb_odBoxOk 2
      ⟨603, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_141 :
    m9sbb_00bb_odBoxOk 2
      ⟨605, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_142 :
    m9sbb_00bb_odBoxOk 2
      ⟨607, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_143 :
    m9sbb_00bb_odBoxOk 2
      ⟨609, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_144 :
    m9sbb_00bb_odBoxOk 2
      ⟨611, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_145 :
    m9sbb_00bb_odBoxOk 2
      ⟨613, 615, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_146 :
    m9sbb_00bb_odBoxOk 2
      ⟨615, 617, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_147 :
    m9sbb_00bb_odBoxOk 2
      ⟨617, 619, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_148 :
    m9sbb_00bb_odBoxOk 2
      ⟨619, 621, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_149 :
    m9sbb_00bb_odBoxOk 2
      ⟨621, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_150 :
    m9sbb_00bb_odBoxOk 2
      ⟨623, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_151 :
    m9sbb_00bb_odBoxOk 2
      ⟨625, 627, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_152 :
    m9sbb_00bb_odBoxOk 2
      ⟨627, 629, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_153 :
    m9sbb_00bb_odBoxOk 2
      ⟨629, 631, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_154 :
    m9sbb_00bb_odBoxOk 2
      ⟨631, 633, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_155 :
    m9sbb_00bb_odBoxOk 2
      ⟨633, 635, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_156 :
    m9sbb_00bb_odBoxOk 2
      ⟨635, 637, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_157 :
    m9sbb_00bb_odBoxOk 2
      ⟨637, 641, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_158 :
    m9sbb_00bb_odBoxOk 2
      ⟨641, 645, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_159 :
    m9sbb_00bb_odBoxOk 2
      ⟨645, 649, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_160 :
    m9sbb_00bb_odBoxOk 2
      ⟨649, 653, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_161 :
    m9sbb_00bb_odBoxOk 2
      ⟨653, 657, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_162 :
    m9sbb_00bb_odBoxOk 2
      ⟨657, 661, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_163 :
    m9sbb_00bb_odBoxOk 2
      ⟨661, 665, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_164 :
    m9sbb_00bb_odBoxOk 2
      ⟨665, 669, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_165 :
    m9sbb_00bb_odBoxOk 2
      ⟨669, 673, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_166 :
    m9sbb_00bb_odBoxOk 2
      ⟨673, 677, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_167 :
    m9sbb_00bb_odBoxOk 2
      ⟨677, 681, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_168 :
    m9sbb_00bb_odBoxOk 2
      ⟨681, 685, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_169 :
    m9sbb_00bb_odBoxOk 2
      ⟨685, 689, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_170 :
    m9sbb_00bb_odBoxOk 2
      ⟨689, 693, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_171 :
    m9sbb_00bb_odBoxOk 2
      ⟨693, 697, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_172 :
    m9sbb_00bb_odBoxOk 2
      ⟨697, 701, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_173 :
    m9sbb_00bb_odBoxOk 2
      ⟨701, 705, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_174 :
    m9sbb_00bb_odBoxOk 2
      ⟨705, 709, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_175 :
    m9sbb_00bb_odBoxOk 2
      ⟨709, 713, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_176 :
    m9sbb_00bb_odBoxOk 2
      ⟨713, 717, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_177 :
    m9sbb_00bb_odBoxOk 2
      ⟨717, 721, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_178 :
    m9sbb_00bb_odBoxOk 2
      ⟨721, 725, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_179 :
    m9sbb_00bb_odBoxOk 2
      ⟨725, 729, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_180 :
    m9sbb_00bb_odBoxOk 2
      ⟨729, 733, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_181 :
    m9sbb_00bb_odBoxOk 2
      ⟨733, 737, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_182 :
    m9sbb_00bb_odBoxOk 2
      ⟨737, 741, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_183 :
    m9sbb_00bb_odBoxOk 2
      ⟨741, 745, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_184 :
    m9sbb_00bb_odBoxOk 2
      ⟨745, 749, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_185 :
    m9sbb_00bb_odBoxOk 2
      ⟨749, 753, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_186 :
    m9sbb_00bb_odBoxOk 2
      ⟨753, 757, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_187 :
    m9sbb_00bb_odBoxOk 2
      ⟨757, 761, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_188 :
    m9sbb_00bb_odBoxOk 2
      ⟨761, 765, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_189 :
    m9sbb_00bb_odBoxOk 2
      ⟨765, 769, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_190 :
    m9sbb_00bb_odBoxOk 2
      ⟨769, 773, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_191 :
    m9sbb_00bb_odBoxOk 2
      ⟨773, 777, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_192 :
    m9sbb_00bb_odBoxOk 2
      ⟨777, 781, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_193 :
    m9sbb_00bb_odBoxOk 2
      ⟨781, 785, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_194 :
    m9sbb_00bb_odBoxOk 2
      ⟨785, 789, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_195 :
    m9sbb_00bb_odBoxOk 2
      ⟨789, 793, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_196 :
    m9sbb_00bb_odBoxOk 2
      ⟨793, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_197 :
    m9sbb_00bb_odBoxOk 2
      ⟨797, 801, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_198 :
    m9sbb_00bb_odBoxOk 2
      ⟨801, 805, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_199 :
    m9sbb_00bb_odBoxOk 2
      ⟨805, 809, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_200 :
    m9sbb_00bb_odBoxOk 2
      ⟨809, 813, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_201 :
    m9sbb_00bb_odBoxOk 2
      ⟨813, 817, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_202 :
    m9sbb_00bb_odBoxOk 2
      ⟨817, 821, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_203 :
    m9sbb_00bb_odBoxOk 2
      ⟨821, 825, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_204 :
    m9sbb_00bb_odBoxOk 2
      ⟨825, 829, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_205 :
    m9sbb_00bb_odBoxOk 2
      ⟨829, 833, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_206 :
    m9sbb_00bb_odBoxOk 2
      ⟨833, 837, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_207 :
    m9sbb_00bb_odBoxOk 2
      ⟨837, 841, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_208 :
    m9sbb_00bb_odBoxOk 2
      ⟨841, 845, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_209 :
    m9sbb_00bb_odBoxOk 2
      ⟨845, 849, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_210 :
    m9sbb_00bb_odBoxOk 2
      ⟨849, 853, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_211 :
    m9sbb_00bb_odBoxOk 2
      ⟨853, 857, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_212 :
    m9sbb_00bb_odBoxOk 2
      ⟨857, 861, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_213 :
    m9sbb_00bb_odBoxOk 2
      ⟨861, 865, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_214 :
    m9sbb_00bb_odBoxOk 2
      ⟨865, 869, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_215 :
    m9sbb_00bb_odBoxOk 2
      ⟨869, 873, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_216 :
    m9sbb_00bb_odBoxOk 2
      ⟨873, 877, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_217 :
    m9sbb_00bb_odBoxOk 2
      ⟨877, 881, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_218 :
    m9sbb_00bb_odBoxOk 2
      ⟨881, 885, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_219 :
    m9sbb_00bb_odBoxOk 2
      ⟨885, 889, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_220 :
    m9sbb_00bb_odBoxOk 2
      ⟨889, 893, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_221 :
    m9sbb_00bb_odBoxOk 2
      ⟨893, 897, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_222 :
    m9sbb_00bb_odBoxOk 2
      ⟨897, 901, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_223 :
    m9sbb_00bb_odBoxOk 2
      ⟨901, 905, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_224 :
    m9sbb_00bb_odBoxOk 2
      ⟨905, 909, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_225 :
    m9sbb_00bb_odBoxOk 2
      ⟨909, 913, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_226 :
    m9sbb_00bb_odBoxOk 2
      ⟨913, 917, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_227 :
    m9sbb_00bb_odBoxOk 2
      ⟨917, 921, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_228 :
    m9sbb_00bb_odBoxOk 2
      ⟨921, 925, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_229 :
    m9sbb_00bb_odBoxOk 2
      ⟨925, 929, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_230 :
    m9sbb_00bb_odBoxOk 2
      ⟨929, 933, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_231 :
    m9sbb_00bb_odBoxOk 2
      ⟨933, 937, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_232 :
    m9sbb_00bb_odBoxOk 2
      ⟨937, 941, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_233 :
    m9sbb_00bb_odBoxOk 2
      ⟨941, 945, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_234 :
    m9sbb_00bb_odBoxOk 2
      ⟨945, 949, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_235 :
    m9sbb_00bb_odBoxOk 2
      ⟨949, 957, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_236 :
    m9sbb_00bb_odBoxOk 2
      ⟨957, 965, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_237 :
    m9sbb_00bb_odBoxOk 2
      ⟨965, 973, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_238 :
    m9sbb_00bb_odBoxOk 2
      ⟨973, 981, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_239 :
    m9sbb_00bb_odBoxOk 2
      ⟨981, 989, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_240 :
    m9sbb_00bb_odBoxOk 2
      ⟨989, 997, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_241 :
    m9sbb_00bb_odBoxOk 2
      ⟨997, 1005, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_242 :
    m9sbb_00bb_odBoxOk 2
      ⟨1005, 1013, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_243 :
    m9sbb_00bb_odBoxOk 2
      ⟨1013, 1021, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_244 :
    m9sbb_00bb_odBoxOk 2
      ⟨1021, 1029, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_245 :
    m9sbb_00bb_odBoxOk 2
      ⟨1029, 1037, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_246 :
    m9sbb_00bb_odBoxOk 2
      ⟨1037, 1045, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_247 :
    m9sbb_00bb_odBoxOk 2
      ⟨1045, 1053, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_248 :
    m9sbb_00bb_odBoxOk 2
      ⟨1053, 1061, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_249 :
    m9sbb_00bb_odBoxOk 2
      ⟨1061, 1069, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_250 :
    m9sbb_00bb_odBoxOk 2
      ⟨1069, 1077, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_251 :
    m9sbb_00bb_odBoxOk 2
      ⟨1077, 1085, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_252 :
    m9sbb_00bb_odBoxOk 2
      ⟨1085, 1093, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_253 :
    m9sbb_00bb_odBoxOk 2
      ⟨1093, 1109, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_254 :
    m9sbb_00bb_odBoxOk 2
      ⟨1109, 1125, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_255 :
    m9sbb_00bb_odBoxOk 2
      ⟨1125, 1141, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_256 :
    m9sbb_00bb_odBoxOk 2
      ⟨1141, 1157, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_257 :
    m9sbb_00bb_odBoxOk 2
      ⟨1157, 1173, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_258 :
    m9sbb_00bb_odBoxOk 2
      ⟨1173, 1189, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_259 :
    m9sbb_00bb_odBoxOk 2
      ⟨1189, 1205, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_260 :
    m9sbb_00bb_odBoxOk 2
      ⟨1205, 1221, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_261 :
    m9sbb_00bb_odBoxOk 2
      ⟨1221, 1237, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_262 :
    m9sbb_00bb_odBoxOk 2
      ⟨1237, 1253, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_263 :
    m9sbb_00bb_odBoxOk 2
      ⟨1253, 1269, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_264 :
    m9sbb_00bb_odBoxOk 2
      ⟨1269, 1285, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_265 :
    m9sbb_00bb_odBoxOk 2
      ⟨1285, 1301, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_266 :
    m9sbb_00bb_odBoxOk 2
      ⟨1301, 1317, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_267 :
    m9sbb_00bb_odBoxOk 2
      ⟨1317, 1333, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_268 :
    m9sbb_00bb_odBoxOk 2
      ⟨1333, 1349, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_269 :
    m9sbb_00bb_odBoxOk 2
      ⟨1349, 1365, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_270 :
    m9sbb_00bb_odBoxOk 2
      ⟨1365, 1381, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_271 :
    m9sbb_00bb_odBoxOk 2
      ⟨1381, 1413, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_272 :
    m9sbb_00bb_odBoxOk 2
      ⟨1413, 1445, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_273 :
    m9sbb_00bb_odBoxOk 2
      ⟨1445, 1477, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_274 :
    m9sbb_00bb_odBoxOk 2
      ⟨1477, 1509, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_275 :
    m9sbb_00bb_odBoxOk 2
      ⟨1509, 1541, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_276 :
    m9sbb_00bb_odBoxOk 2
      ⟨1541, 1573, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_277 :
    m9sbb_00bb_odBoxOk 2
      ⟨1573, 1605, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_278 :
    m9sbb_00bb_odBoxOk 2
      ⟨1605, 1637, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_279 :
    m9sbb_00bb_odBoxOk 2
      ⟨1637, 1669, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_280 :
    m9sbb_00bb_odBoxOk 2
      ⟨1669, 1701, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_281 :
    m9sbb_00bb_odBoxOk 2
      ⟨1701, 1733, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_282 :
    m9sbb_00bb_odBoxOk 2
      ⟨1733, 1765, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_283 :
    m9sbb_00bb_odBoxOk 2
      ⟨1765, 1797, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_284 :
    m9sbb_00bb_odBoxOk 2
      ⟨1797, 1829, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_285 :
    m9sbb_00bb_odBoxOk 2
      ⟨1829, 1861, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_286 :
    m9sbb_00bb_odBoxOk 2
      ⟨1861, 1893, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_287 :
    m9sbb_00bb_odBoxOk 2
      ⟨1893, 1925, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_288 :
    m9sbb_00bb_odBoxOk 2
      ⟨1925, 1957, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_289 :
    m9sbb_00bb_odBoxOk 2
      ⟨1957, 1989, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_290 :
    m9sbb_00bb_odBoxOk 2
      ⟨1989, 2053, 128, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_291 :
    m9sbb_00bb_odBoxOk 2
      ⟨2053, 2117, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_292 :
    m9sbb_00bb_odBoxOk 2
      ⟨2117, 2181, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_293 :
    m9sbb_00bb_odBoxOk 2
      ⟨2181, 2245, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_294 :
    m9sbb_00bb_odBoxOk 2
      ⟨2245, 2309, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_295 :
    m9sbb_00bb_odBoxOk 2
      ⟨2309, 2373, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_296 :
    m9sbb_00bb_odBoxOk 2
      ⟨2373, 2437, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_297 :
    m9sbb_00bb_odBoxOk 2
      ⟨2437, 2501, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_298 :
    m9sbb_00bb_odBoxOk 2
      ⟨2501, 2565, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_299 :
    m9sbb_00bb_odBoxOk 2
      ⟨2565, 2629, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_300 :
    m9sbb_00bb_odBoxOk 2
      ⟨2629, 2693, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_301 :
    m9sbb_00bb_odBoxOk 2
      ⟨2693, 2757, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_302 :
    m9sbb_00bb_odBoxOk 2
      ⟨2757, 2821, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_303 :
    m9sbb_00bb_odBoxOk 2
      ⟨2821, 2885, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_304 :
    m9sbb_00bb_odBoxOk 2
      ⟨2885, 2949, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_305 :
    m9sbb_00bb_odBoxOk 2
      ⟨2949, 3013, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_306 :
    m9sbb_00bb_odBoxOk 2
      ⟨3013, 3077, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_307 :
    m9sbb_00bb_odBoxOk 2
      ⟨3077, 3141, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_308 :
    m9sbb_00bb_odBoxOk 2
      ⟨3141, 3205, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_309 :
    m9sbb_00bb_odBoxOk 2
      ⟨3205, 3333, 128, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_310 :
    m9sbb_00bb_odBoxOk 2
      ⟨3333, 3461, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_311 :
    m9sbb_00bb_odBoxOk 2
      ⟨3461, 3589, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_312 :
    m9sbb_00bb_odBoxOk 2
      ⟨3589, 3717, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_313 :
    m9sbb_00bb_odBoxOk 2
      ⟨3717, 3845, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_314 :
    m9sbb_00bb_odBoxOk 2
      ⟨3845, 3973, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_315 :
    m9sbb_00bb_odBoxOk 2
      ⟨3973, 4101, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_316 :
    m9sbb_00bb_odBoxOk 2
      ⟨4101, 4229, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_317 :
    m9sbb_00bb_odBoxOk 2
      ⟨4229, 4357, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_318 :
    m9sbb_00bb_odBoxOk 2
      ⟨4357, 4485, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_319 :
    m9sbb_00bb_odBoxOk 2
      ⟨4485, 4613, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_320 :
    m9sbb_00bb_odBoxOk 2
      ⟨4613, 4741, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_321 :
    m9sbb_00bb_odBoxOk 2
      ⟨4741, 4869, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_322 :
    m9sbb_00bb_odBoxOk 2
      ⟨4869, 4997, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_323 :
    m9sbb_00bb_odBoxOk 2
      ⟨4997, 5125, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_324 :
    m9sbb_00bb_odBoxOk 2
      ⟨5125, 5253, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_325 :
    m9sbb_00bb_odBoxOk 2
      ⟨5253, 5381, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_326 :
    m9sbb_00bb_odBoxOk 2
      ⟨5381, 5509, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_327 :
    m9sbb_00bb_odBoxOk 2
      ⟨5509, 5765, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_328 :
    m9sbb_00bb_odBoxOk 2
      ⟨11530, 11909, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_329 :
    m9sbb_00bb_odBoxOk 2
      ⟨11909, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00bb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 2
      48 1
      515 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 2
      48 1
      3 1 (m9sbb_00bb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_59 <|
  hr
private theorem m9sbb_00bb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 2
      48 1
      575 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 2
      48 1
      515 128 (m9sbb_00bb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_119 <|
  hr
private theorem m9sbb_00bb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 2
      48 1
      729 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 2
      48 1
      575 128 (m9sbb_00bb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_179 <|
  hr
private theorem m9sbb_00bb_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 2
      48 1
      989 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 2
      48 1
      729 128 (m9sbb_00bb_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_239 <|
  hr
private theorem m9sbb_00bb_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 2
      48 1
      2629 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 2
      48 1
      989 128 (m9sbb_00bb_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_299 <|
  hr
private theorem m9sbb_00bb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 2
      48 1
      2629 128 m9sbb_00bb_od2_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00bb_od2_329 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sbb_00bb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00bb_pPos m9sbb_00bb_pNeg m9sbb_00bb_pPosCol m9sbb_00bb_pNegCol
      1033 1034 2746 2747 2000 2
      48 1
      3 1 m9sbb_00bb_od2_boxes = true :=
  m9sbb_00bb_od2_ok_s0 <|
  m9sbb_00bb_od2_ok_s1 <|
  m9sbb_00bb_od2_ok_s2 <|
  m9sbb_00bb_od2_ok_s3 <|
  m9sbb_00bb_od2_ok_s4 <|
  m9sbb_00bb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
