/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9SeamBB00baCore

/-!
# Mixed Odd Chunk 2 for `[0.5165,0.517]x[1.3725,1.373]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9sbb_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sbb_00ba_od2_0 :
    m9sbb_00ba_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_1 :
    m9sbb_00ba_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_2 :
    m9sbb_00ba_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_3 :
    m9sbb_00ba_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_4 :
    m9sbb_00ba_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_5 :
    m9sbb_00ba_odBoxOk 2
      ⟨54, 55, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_6 :
    m9sbb_00ba_odBoxOk 2
      ⟨110, 111, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_7 :
    m9sbb_00ba_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_8 :
    m9sbb_00ba_odBoxOk 2
      ⟨224, 225, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_9 :
    m9sbb_00ba_odBoxOk 2
      ⟨225, 226, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_10 :
    m9sbb_00ba_odBoxOk 2
      ⟨226, 227, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_11 :
    m9sbb_00ba_odBoxOk 2
      ⟨227, 228, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_12 :
    m9sbb_00ba_odBoxOk 2
      ⟨228, 229, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_13 :
    m9sbb_00ba_odBoxOk 2
      ⟨229, 230, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_14 :
    m9sbb_00ba_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_15 :
    m9sbb_00ba_odBoxOk 2
      ⟨231, 232, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_16 :
    m9sbb_00ba_odBoxOk 2
      ⟨232, 233, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_17 :
    m9sbb_00ba_odBoxOk 2
      ⟨233, 234, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_18 :
    m9sbb_00ba_odBoxOk 2
      ⟨234, 235, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_19 :
    m9sbb_00ba_odBoxOk 2
      ⟨235, 236, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_20 :
    m9sbb_00ba_odBoxOk 2
      ⟨236, 237, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_21 :
    m9sbb_00ba_odBoxOk 2
      ⟨237, 238, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_22 :
    m9sbb_00ba_odBoxOk 2
      ⟨238, 239, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_23 :
    m9sbb_00ba_odBoxOk 2
      ⟨478, 479, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_24 :
    m9sbb_00ba_odBoxOk 2
      ⟨479, 480, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_25 :
    m9sbb_00ba_odBoxOk 2
      ⟨480, 481, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_26 :
    m9sbb_00ba_odBoxOk 2
      ⟨481, 482, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_27 :
    m9sbb_00ba_odBoxOk 2
      ⟨482, 483, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_28 :
    m9sbb_00ba_odBoxOk 2
      ⟨483, 484, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_29 :
    m9sbb_00ba_odBoxOk 2
      ⟨484, 485, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_30 :
    m9sbb_00ba_odBoxOk 2
      ⟨485, 486, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_31 :
    m9sbb_00ba_odBoxOk 2
      ⟨486, 487, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_32 :
    m9sbb_00ba_odBoxOk 2
      ⟨487, 488, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_33 :
    m9sbb_00ba_odBoxOk 2
      ⟨488, 489, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_34 :
    m9sbb_00ba_odBoxOk 2
      ⟨489, 490, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_35 :
    m9sbb_00ba_odBoxOk 2
      ⟨490, 491, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_36 :
    m9sbb_00ba_odBoxOk 2
      ⟨491, 492, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_37 :
    m9sbb_00ba_odBoxOk 2
      ⟨492, 493, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_38 :
    m9sbb_00ba_odBoxOk 2
      ⟨493, 494, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_39 :
    m9sbb_00ba_odBoxOk 2
      ⟨494, 495, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_40 :
    m9sbb_00ba_odBoxOk 2
      ⟨495, 496, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_41 :
    m9sbb_00ba_odBoxOk 2
      ⟨496, 497, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_42 :
    m9sbb_00ba_odBoxOk 2
      ⟨497, 498, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_43 :
    m9sbb_00ba_odBoxOk 2
      ⟨498, 499, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_44 :
    m9sbb_00ba_odBoxOk 2
      ⟨499, 500, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_45 :
    m9sbb_00ba_odBoxOk 2
      ⟨500, 501, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_46 :
    m9sbb_00ba_odBoxOk 2
      ⟨501, 502, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_47 :
    m9sbb_00ba_odBoxOk 2
      ⟨502, 503, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_48 :
    m9sbb_00ba_odBoxOk 2
      ⟨503, 504, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_49 :
    m9sbb_00ba_odBoxOk 2
      ⟨504, 505, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_50 :
    m9sbb_00ba_odBoxOk 2
      ⟨505, 506, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_51 :
    m9sbb_00ba_odBoxOk 2
      ⟨506, 507, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_52 :
    m9sbb_00ba_odBoxOk 2
      ⟨507, 508, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_53 :
    m9sbb_00ba_odBoxOk 2
      ⟨508, 509, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_54 :
    m9sbb_00ba_odBoxOk 2
      ⟨509, 510, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_55 :
    m9sbb_00ba_odBoxOk 2
      ⟨510, 511, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_56 :
    m9sbb_00ba_odBoxOk 2
      ⟨511, 512, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_57 :
    m9sbb_00ba_odBoxOk 2
      ⟨512, 513, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_58 :
    m9sbb_00ba_odBoxOk 2
      ⟨513, 514, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_59 :
    m9sbb_00ba_odBoxOk 2
      ⟨514, 515, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_60 :
    m9sbb_00ba_odBoxOk 2
      ⟨515, 516, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_61 :
    m9sbb_00ba_odBoxOk 2
      ⟨516, 517, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_62 :
    m9sbb_00ba_odBoxOk 2
      ⟨517, 518, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_63 :
    m9sbb_00ba_odBoxOk 2
      ⟨518, 519, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_64 :
    m9sbb_00ba_odBoxOk 2
      ⟨519, 520, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_65 :
    m9sbb_00ba_odBoxOk 2
      ⟨520, 521, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_66 :
    m9sbb_00ba_odBoxOk 2
      ⟨521, 522, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_67 :
    m9sbb_00ba_odBoxOk 2
      ⟨522, 523, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_68 :
    m9sbb_00ba_odBoxOk 2
      ⟨523, 524, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_69 :
    m9sbb_00ba_odBoxOk 2
      ⟨524, 525, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_70 :
    m9sbb_00ba_odBoxOk 2
      ⟨525, 526, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_71 :
    m9sbb_00ba_odBoxOk 2
      ⟨526, 527, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_72 :
    m9sbb_00ba_odBoxOk 2
      ⟨527, 528, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_73 :
    m9sbb_00ba_odBoxOk 2
      ⟨528, 529, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_74 :
    m9sbb_00ba_odBoxOk 2
      ⟨529, 530, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_75 :
    m9sbb_00ba_odBoxOk 2
      ⟨530, 531, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_76 :
    m9sbb_00ba_odBoxOk 2
      ⟨531, 532, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_77 :
    m9sbb_00ba_odBoxOk 2
      ⟨532, 533, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_78 :
    m9sbb_00ba_odBoxOk 2
      ⟨533, 534, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_79 :
    m9sbb_00ba_odBoxOk 2
      ⟨534, 535, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_80 :
    m9sbb_00ba_odBoxOk 2
      ⟨535, 536, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_81 :
    m9sbb_00ba_odBoxOk 2
      ⟨536, 537, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_82 :
    m9sbb_00ba_odBoxOk 2
      ⟨537, 538, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_83 :
    m9sbb_00ba_odBoxOk 2
      ⟨538, 539, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_84 :
    m9sbb_00ba_odBoxOk 2
      ⟨539, 540, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_85 :
    m9sbb_00ba_odBoxOk 2
      ⟨540, 541, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_86 :
    m9sbb_00ba_odBoxOk 2
      ⟨541, 542, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_87 :
    m9sbb_00ba_odBoxOk 2
      ⟨542, 543, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_88 :
    m9sbb_00ba_odBoxOk 2
      ⟨543, 544, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_89 :
    m9sbb_00ba_odBoxOk 2
      ⟨544, 545, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_90 :
    m9sbb_00ba_odBoxOk 2
      ⟨545, 546, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_91 :
    m9sbb_00ba_odBoxOk 2
      ⟨546, 547, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_92 :
    m9sbb_00ba_odBoxOk 2
      ⟨547, 548, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_93 :
    m9sbb_00ba_odBoxOk 2
      ⟨548, 549, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_94 :
    m9sbb_00ba_odBoxOk 2
      ⟨549, 550, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_95 :
    m9sbb_00ba_odBoxOk 2
      ⟨550, 551, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_96 :
    m9sbb_00ba_odBoxOk 2
      ⟨551, 552, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_97 :
    m9sbb_00ba_odBoxOk 2
      ⟨552, 553, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_98 :
    m9sbb_00ba_odBoxOk 2
      ⟨553, 554, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_99 :
    m9sbb_00ba_odBoxOk 2
      ⟨554, 555, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_100 :
    m9sbb_00ba_odBoxOk 2
      ⟨555, 556, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_101 :
    m9sbb_00ba_odBoxOk 2
      ⟨556, 557, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_102 :
    m9sbb_00ba_odBoxOk 2
      ⟨557, 558, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_103 :
    m9sbb_00ba_odBoxOk 2
      ⟨558, 559, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_104 :
    m9sbb_00ba_odBoxOk 2
      ⟨559, 560, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_105 :
    m9sbb_00ba_odBoxOk 2
      ⟨560, 561, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_106 :
    m9sbb_00ba_odBoxOk 2
      ⟨561, 562, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_107 :
    m9sbb_00ba_odBoxOk 2
      ⟨562, 563, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_108 :
    m9sbb_00ba_odBoxOk 2
      ⟨563, 564, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_109 :
    m9sbb_00ba_odBoxOk 2
      ⟨564, 565, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_110 :
    m9sbb_00ba_odBoxOk 2
      ⟨565, 566, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_111 :
    m9sbb_00ba_odBoxOk 2
      ⟨566, 567, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_112 :
    m9sbb_00ba_odBoxOk 2
      ⟨567, 568, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_113 :
    m9sbb_00ba_odBoxOk 2
      ⟨568, 569, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_114 :
    m9sbb_00ba_odBoxOk 2
      ⟨569, 570, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_115 :
    m9sbb_00ba_odBoxOk 2
      ⟨570, 571, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_116 :
    m9sbb_00ba_odBoxOk 2
      ⟨571, 572, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_117 :
    m9sbb_00ba_odBoxOk 2
      ⟨572, 573, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_118 :
    m9sbb_00ba_odBoxOk 2
      ⟨573, 574, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_119 :
    m9sbb_00ba_odBoxOk 2
      ⟨574, 575, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_120 :
    m9sbb_00ba_odBoxOk 2
      ⟨575, 576, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_121 :
    m9sbb_00ba_odBoxOk 2
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_122 :
    m9sbb_00ba_odBoxOk 2
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_123 :
    m9sbb_00ba_odBoxOk 2
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_124 :
    m9sbb_00ba_odBoxOk 2
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_125 :
    m9sbb_00ba_odBoxOk 2
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_126 :
    m9sbb_00ba_odBoxOk 2
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_127 :
    m9sbb_00ba_odBoxOk 2
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_128 :
    m9sbb_00ba_odBoxOk 2
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_129 :
    m9sbb_00ba_odBoxOk 2
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_130 :
    m9sbb_00ba_odBoxOk 2
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_131 :
    m9sbb_00ba_odBoxOk 2
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_132 :
    m9sbb_00ba_odBoxOk 2
      ⟨587, 588, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_133 :
    m9sbb_00ba_odBoxOk 2
      ⟨294, 295, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_134 :
    m9sbb_00ba_odBoxOk 2
      ⟨295, 296, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_135 :
    m9sbb_00ba_odBoxOk 2
      ⟨296, 297, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_136 :
    m9sbb_00ba_odBoxOk 2
      ⟨297, 298, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_137 :
    m9sbb_00ba_odBoxOk 2
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_138 :
    m9sbb_00ba_odBoxOk 2
      ⟨299, 300, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_139 :
    m9sbb_00ba_odBoxOk 2
      ⟨300, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_140 :
    m9sbb_00ba_odBoxOk 2
      ⟨301, 302, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_141 :
    m9sbb_00ba_odBoxOk 2
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_142 :
    m9sbb_00ba_odBoxOk 2
      ⟨303, 304, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_143 :
    m9sbb_00ba_odBoxOk 2
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_144 :
    m9sbb_00ba_odBoxOk 2
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_145 :
    m9sbb_00ba_odBoxOk 2
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_146 :
    m9sbb_00ba_odBoxOk 2
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_147 :
    m9sbb_00ba_odBoxOk 2
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_148 :
    m9sbb_00ba_odBoxOk 2
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_149 :
    m9sbb_00ba_odBoxOk 2
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_150 :
    m9sbb_00ba_odBoxOk 2
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_151 :
    m9sbb_00ba_odBoxOk 2
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_152 :
    m9sbb_00ba_odBoxOk 2
      ⟨313, 314, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_153 :
    m9sbb_00ba_odBoxOk 2
      ⟨314, 315, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_154 :
    m9sbb_00ba_odBoxOk 2
      ⟨315, 316, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_155 :
    m9sbb_00ba_odBoxOk 2
      ⟨316, 317, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_156 :
    m9sbb_00ba_odBoxOk 2
      ⟨317, 318, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_157 :
    m9sbb_00ba_odBoxOk 2
      ⟨318, 319, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_158 :
    m9sbb_00ba_odBoxOk 2
      ⟨319, 321, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_159 :
    m9sbb_00ba_odBoxOk 2
      ⟨321, 323, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_160 :
    m9sbb_00ba_odBoxOk 2
      ⟨323, 325, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_161 :
    m9sbb_00ba_odBoxOk 2
      ⟨325, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_162 :
    m9sbb_00ba_odBoxOk 2
      ⟨327, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_163 :
    m9sbb_00ba_odBoxOk 2
      ⟨329, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_164 :
    m9sbb_00ba_odBoxOk 2
      ⟨331, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_165 :
    m9sbb_00ba_odBoxOk 2
      ⟨333, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_166 :
    m9sbb_00ba_odBoxOk 2
      ⟨335, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_167 :
    m9sbb_00ba_odBoxOk 2
      ⟨337, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_168 :
    m9sbb_00ba_odBoxOk 2
      ⟨339, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_169 :
    m9sbb_00ba_odBoxOk 2
      ⟨341, 343, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_170 :
    m9sbb_00ba_odBoxOk 2
      ⟨343, 345, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_171 :
    m9sbb_00ba_odBoxOk 2
      ⟨345, 347, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_172 :
    m9sbb_00ba_odBoxOk 2
      ⟨347, 349, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_173 :
    m9sbb_00ba_odBoxOk 2
      ⟨349, 351, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_174 :
    m9sbb_00ba_odBoxOk 2
      ⟨351, 353, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_175 :
    m9sbb_00ba_odBoxOk 2
      ⟨353, 355, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_176 :
    m9sbb_00ba_odBoxOk 2
      ⟨355, 357, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_177 :
    m9sbb_00ba_odBoxOk 2
      ⟨357, 359, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_178 :
    m9sbb_00ba_odBoxOk 2
      ⟨359, 361, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_179 :
    m9sbb_00ba_odBoxOk 2
      ⟨361, 363, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_180 :
    m9sbb_00ba_odBoxOk 2
      ⟨363, 365, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_181 :
    m9sbb_00ba_odBoxOk 2
      ⟨365, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_182 :
    m9sbb_00ba_odBoxOk 2
      ⟨367, 369, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_183 :
    m9sbb_00ba_odBoxOk 2
      ⟨369, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_184 :
    m9sbb_00ba_odBoxOk 2
      ⟨371, 373, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_185 :
    m9sbb_00ba_odBoxOk 2
      ⟨373, 375, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_186 :
    m9sbb_00ba_odBoxOk 2
      ⟨375, 377, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_187 :
    m9sbb_00ba_odBoxOk 2
      ⟨377, 379, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_188 :
    m9sbb_00ba_odBoxOk 2
      ⟨379, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_189 :
    m9sbb_00ba_odBoxOk 2
      ⟨381, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_190 :
    m9sbb_00ba_odBoxOk 2
      ⟨383, 385, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_191 :
    m9sbb_00ba_odBoxOk 2
      ⟨385, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_192 :
    m9sbb_00ba_odBoxOk 2
      ⟨387, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_193 :
    m9sbb_00ba_odBoxOk 2
      ⟨389, 391, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_194 :
    m9sbb_00ba_odBoxOk 2
      ⟨391, 393, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_195 :
    m9sbb_00ba_odBoxOk 2
      ⟨393, 395, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_196 :
    m9sbb_00ba_odBoxOk 2
      ⟨395, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_197 :
    m9sbb_00ba_odBoxOk 2
      ⟨397, 399, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_198 :
    m9sbb_00ba_odBoxOk 2
      ⟨399, 401, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_199 :
    m9sbb_00ba_odBoxOk 2
      ⟨401, 403, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_200 :
    m9sbb_00ba_odBoxOk 2
      ⟨403, 405, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_201 :
    m9sbb_00ba_odBoxOk 2
      ⟨405, 407, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_202 :
    m9sbb_00ba_odBoxOk 2
      ⟨407, 409, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_203 :
    m9sbb_00ba_odBoxOk 2
      ⟨409, 411, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_204 :
    m9sbb_00ba_odBoxOk 2
      ⟨411, 413, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_205 :
    m9sbb_00ba_odBoxOk 2
      ⟨413, 415, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_206 :
    m9sbb_00ba_odBoxOk 2
      ⟨415, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_207 :
    m9sbb_00ba_odBoxOk 2
      ⟨417, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_208 :
    m9sbb_00ba_odBoxOk 2
      ⟨419, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_209 :
    m9sbb_00ba_odBoxOk 2
      ⟨421, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_210 :
    m9sbb_00ba_odBoxOk 2
      ⟨423, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_211 :
    m9sbb_00ba_odBoxOk 2
      ⟨425, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_212 :
    m9sbb_00ba_odBoxOk 2
      ⟨427, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_213 :
    m9sbb_00ba_odBoxOk 2
      ⟨429, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_214 :
    m9sbb_00ba_odBoxOk 2
      ⟨431, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_215 :
    m9sbb_00ba_odBoxOk 2
      ⟨433, 435, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_216 :
    m9sbb_00ba_odBoxOk 2
      ⟨435, 437, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_217 :
    m9sbb_00ba_odBoxOk 2
      ⟨437, 439, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_218 :
    m9sbb_00ba_odBoxOk 2
      ⟨439, 441, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_219 :
    m9sbb_00ba_odBoxOk 2
      ⟨441, 443, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_220 :
    m9sbb_00ba_odBoxOk 2
      ⟨443, 445, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_221 :
    m9sbb_00ba_odBoxOk 2
      ⟨445, 447, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_222 :
    m9sbb_00ba_odBoxOk 2
      ⟨447, 449, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_223 :
    m9sbb_00ba_odBoxOk 2
      ⟨449, 451, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_224 :
    m9sbb_00ba_odBoxOk 2
      ⟨451, 453, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_225 :
    m9sbb_00ba_odBoxOk 2
      ⟨453, 455, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_226 :
    m9sbb_00ba_odBoxOk 2
      ⟨455, 457, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_227 :
    m9sbb_00ba_odBoxOk 2
      ⟨457, 459, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_228 :
    m9sbb_00ba_odBoxOk 2
      ⟨459, 461, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_229 :
    m9sbb_00ba_odBoxOk 2
      ⟨461, 463, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_230 :
    m9sbb_00ba_odBoxOk 2
      ⟨463, 465, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_231 :
    m9sbb_00ba_odBoxOk 2
      ⟨465, 467, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_232 :
    m9sbb_00ba_odBoxOk 2
      ⟨467, 469, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_233 :
    m9sbb_00ba_odBoxOk 2
      ⟨469, 471, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_234 :
    m9sbb_00ba_odBoxOk 2
      ⟨471, 473, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_235 :
    m9sbb_00ba_odBoxOk 2
      ⟨473, 477, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_236 :
    m9sbb_00ba_odBoxOk 2
      ⟨477, 481, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_237 :
    m9sbb_00ba_odBoxOk 2
      ⟨481, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_238 :
    m9sbb_00ba_odBoxOk 2
      ⟨485, 489, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_239 :
    m9sbb_00ba_odBoxOk 2
      ⟨489, 493, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_240 :
    m9sbb_00ba_odBoxOk 2
      ⟨493, 497, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_241 :
    m9sbb_00ba_odBoxOk 2
      ⟨497, 501, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_242 :
    m9sbb_00ba_odBoxOk 2
      ⟨501, 505, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_243 :
    m9sbb_00ba_odBoxOk 2
      ⟨505, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_244 :
    m9sbb_00ba_odBoxOk 2
      ⟨509, 513, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_245 :
    m9sbb_00ba_odBoxOk 2
      ⟨513, 517, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_246 :
    m9sbb_00ba_odBoxOk 2
      ⟨517, 521, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_247 :
    m9sbb_00ba_odBoxOk 2
      ⟨521, 525, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_248 :
    m9sbb_00ba_odBoxOk 2
      ⟨525, 529, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_249 :
    m9sbb_00ba_odBoxOk 2
      ⟨529, 533, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_250 :
    m9sbb_00ba_odBoxOk 2
      ⟨533, 537, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_251 :
    m9sbb_00ba_odBoxOk 2
      ⟨537, 541, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_252 :
    m9sbb_00ba_odBoxOk 2
      ⟨541, 545, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_253 :
    m9sbb_00ba_odBoxOk 2
      ⟨545, 553, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_254 :
    m9sbb_00ba_odBoxOk 2
      ⟨553, 561, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_255 :
    m9sbb_00ba_odBoxOk 2
      ⟨561, 569, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_256 :
    m9sbb_00ba_odBoxOk 2
      ⟨569, 577, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_257 :
    m9sbb_00ba_odBoxOk 2
      ⟨577, 585, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_258 :
    m9sbb_00ba_odBoxOk 2
      ⟨585, 593, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_259 :
    m9sbb_00ba_odBoxOk 2
      ⟨593, 601, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_260 :
    m9sbb_00ba_odBoxOk 2
      ⟨601, 609, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_261 :
    m9sbb_00ba_odBoxOk 2
      ⟨609, 617, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_262 :
    m9sbb_00ba_odBoxOk 2
      ⟨617, 625, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_263 :
    m9sbb_00ba_odBoxOk 2
      ⟨625, 633, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_264 :
    m9sbb_00ba_odBoxOk 2
      ⟨633, 641, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_265 :
    m9sbb_00ba_odBoxOk 2
      ⟨641, 649, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_266 :
    m9sbb_00ba_odBoxOk 2
      ⟨649, 657, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_267 :
    m9sbb_00ba_odBoxOk 2
      ⟨657, 665, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_268 :
    m9sbb_00ba_odBoxOk 2
      ⟨665, 673, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_269 :
    m9sbb_00ba_odBoxOk 2
      ⟨673, 681, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_270 :
    m9sbb_00ba_odBoxOk 2
      ⟨681, 689, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_271 :
    m9sbb_00ba_odBoxOk 2
      ⟨689, 705, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_272 :
    m9sbb_00ba_odBoxOk 2
      ⟨705, 721, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_273 :
    m9sbb_00ba_odBoxOk 2
      ⟨721, 737, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_274 :
    m9sbb_00ba_odBoxOk 2
      ⟨737, 753, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_275 :
    m9sbb_00ba_odBoxOk 2
      ⟨753, 769, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_276 :
    m9sbb_00ba_odBoxOk 2
      ⟨769, 785, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_277 :
    m9sbb_00ba_odBoxOk 2
      ⟨785, 801, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_278 :
    m9sbb_00ba_odBoxOk 2
      ⟨801, 817, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_279 :
    m9sbb_00ba_odBoxOk 2
      ⟨817, 833, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_280 :
    m9sbb_00ba_odBoxOk 2
      ⟨833, 849, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_281 :
    m9sbb_00ba_odBoxOk 2
      ⟨849, 865, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_282 :
    m9sbb_00ba_odBoxOk 2
      ⟨865, 881, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_283 :
    m9sbb_00ba_odBoxOk 2
      ⟨881, 897, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_284 :
    m9sbb_00ba_odBoxOk 2
      ⟨897, 913, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_285 :
    m9sbb_00ba_odBoxOk 2
      ⟨913, 929, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_286 :
    m9sbb_00ba_odBoxOk 2
      ⟨929, 945, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_287 :
    m9sbb_00ba_odBoxOk 2
      ⟨945, 961, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_288 :
    m9sbb_00ba_odBoxOk 2
      ⟨961, 977, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_289 :
    m9sbb_00ba_odBoxOk 2
      ⟨977, 993, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_290 :
    m9sbb_00ba_odBoxOk 2
      ⟨993, 1025, 64, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_291 :
    m9sbb_00ba_odBoxOk 2
      ⟨1025, 1057, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_292 :
    m9sbb_00ba_odBoxOk 2
      ⟨1057, 1089, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_293 :
    m9sbb_00ba_odBoxOk 2
      ⟨1089, 1121, 64, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_294 :
    m9sbb_00ba_odBoxOk 2
      ⟨1121, 1153, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_295 :
    m9sbb_00ba_odBoxOk 2
      ⟨1153, 1185, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_296 :
    m9sbb_00ba_odBoxOk 2
      ⟨1185, 1217, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_297 :
    m9sbb_00ba_odBoxOk 2
      ⟨1217, 1249, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_298 :
    m9sbb_00ba_odBoxOk 2
      ⟨1249, 1281, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_299 :
    m9sbb_00ba_odBoxOk 2
      ⟨1281, 1313, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_300 :
    m9sbb_00ba_odBoxOk 2
      ⟨1313, 1345, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_301 :
    m9sbb_00ba_odBoxOk 2
      ⟨1345, 1377, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_302 :
    m9sbb_00ba_odBoxOk 2
      ⟨1377, 1409, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_303 :
    m9sbb_00ba_odBoxOk 2
      ⟨1409, 1441, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_304 :
    m9sbb_00ba_odBoxOk 2
      ⟨1441, 1473, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_305 :
    m9sbb_00ba_odBoxOk 2
      ⟨1473, 1505, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_306 :
    m9sbb_00ba_odBoxOk 2
      ⟨1505, 1537, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_307 :
    m9sbb_00ba_odBoxOk 2
      ⟨1537, 1569, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_308 :
    m9sbb_00ba_odBoxOk 2
      ⟨1569, 1601, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_309 :
    m9sbb_00ba_odBoxOk 2
      ⟨1601, 1665, 64, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_310 :
    m9sbb_00ba_odBoxOk 2
      ⟨1665, 1729, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_311 :
    m9sbb_00ba_odBoxOk 2
      ⟨1729, 1793, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_312 :
    m9sbb_00ba_odBoxOk 2
      ⟨1793, 1857, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_313 :
    m9sbb_00ba_odBoxOk 2
      ⟨1857, 1921, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_314 :
    m9sbb_00ba_odBoxOk 2
      ⟨1921, 1985, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_315 :
    m9sbb_00ba_odBoxOk 2
      ⟨1985, 2049, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_316 :
    m9sbb_00ba_odBoxOk 2
      ⟨2049, 2113, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_317 :
    m9sbb_00ba_odBoxOk 2
      ⟨2113, 2177, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_318 :
    m9sbb_00ba_odBoxOk 2
      ⟨2177, 2241, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_319 :
    m9sbb_00ba_odBoxOk 2
      ⟨2241, 2305, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_320 :
    m9sbb_00ba_odBoxOk 2
      ⟨2305, 2369, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_321 :
    m9sbb_00ba_odBoxOk 2
      ⟨2369, 2433, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_322 :
    m9sbb_00ba_odBoxOk 2
      ⟨2433, 2497, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_323 :
    m9sbb_00ba_odBoxOk 2
      ⟨2497, 2561, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_324 :
    m9sbb_00ba_odBoxOk 2
      ⟨2561, 2625, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_325 :
    m9sbb_00ba_odBoxOk 2
      ⟨2625, 2689, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_326 :
    m9sbb_00ba_odBoxOk 2
      ⟨2689, 2753, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_327 :
    m9sbb_00ba_odBoxOk 2
      ⟨2753, 2881, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_328 :
    m9sbb_00ba_odBoxOk 2
      ⟨5762, 5953, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_329 :
    m9sbb_00ba_odBoxOk 2
      ⟨5953, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00ba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 2
      48 1
      515 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 2
      48 1
      3 1 (m9sbb_00ba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_59 <|
  hr
private theorem m9sbb_00ba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 2
      48 1
      575 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 2
      48 1
      515 128 (m9sbb_00ba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_119 <|
  hr
private theorem m9sbb_00ba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 2
      48 1
      363 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 2
      48 1
      575 128 (m9sbb_00ba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_179 <|
  hr
private theorem m9sbb_00ba_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 2
      48 1
      493 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 2
      48 1
      363 64 (m9sbb_00ba_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_239 <|
  hr
private theorem m9sbb_00ba_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 2
      48 1
      1313 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 2
      48 1
      493 64 (m9sbb_00ba_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_299 <|
  hr
private theorem m9sbb_00ba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 2
      48 1
      1313 64 m9sbb_00ba_od2_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_323 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_324 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_325 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_326 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_327 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_328 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00ba_od2_329 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sbb_00ba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00ba_pPos m9sbb_00ba_pNeg m9sbb_00ba_pPosCol m9sbb_00ba_pNegCol
      1033 1034 2745 2746 2000 2
      48 1
      3 1 m9sbb_00ba_od2_boxes = true :=
  m9sbb_00ba_od2_ok_s0 <|
  m9sbb_00ba_od2_ok_s1 <|
  m9sbb_00ba_od2_ok_s2 <|
  m9sbb_00ba_od2_ok_s3 <|
  m9sbb_00ba_od2_ok_s4 <|
  m9sbb_00ba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
