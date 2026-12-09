/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiA04bbCore

/-!
# Mixed Odd Chunk 2 for `[0.51425,0.515]x[1.363125,1.365]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7bbha_04bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbha_04bb_od2_0 :
    m7bbha_04bb_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_1 :
    m7bbha_04bb_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_2 :
    m7bbha_04bb_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_3 :
    m7bbha_04bb_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_4 :
    m7bbha_04bb_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_5 :
    m7bbha_04bb_odBoxOk 2
      ⟨54, 55, 16, 45, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_6 :
    m7bbha_04bb_odBoxOk 2
      ⟨110, 111, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_7 :
    m7bbha_04bb_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_8 :
    m7bbha_04bb_odBoxOk 2
      ⟨224, 225, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_9 :
    m7bbha_04bb_odBoxOk 2
      ⟨225, 226, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_10 :
    m7bbha_04bb_odBoxOk 2
      ⟨226, 227, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_11 :
    m7bbha_04bb_odBoxOk 2
      ⟨227, 228, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_12 :
    m7bbha_04bb_odBoxOk 2
      ⟨228, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_13 :
    m7bbha_04bb_odBoxOk 2
      ⟨229, 230, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_14 :
    m7bbha_04bb_odBoxOk 2
      ⟨230, 231, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_15 :
    m7bbha_04bb_odBoxOk 2
      ⟨231, 232, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_16 :
    m7bbha_04bb_odBoxOk 2
      ⟨232, 233, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_17 :
    m7bbha_04bb_odBoxOk 2
      ⟨233, 234, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_18 :
    m7bbha_04bb_odBoxOk 2
      ⟨234, 235, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_19 :
    m7bbha_04bb_odBoxOk 2
      ⟨235, 236, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_20 :
    m7bbha_04bb_odBoxOk 2
      ⟨236, 237, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_21 :
    m7bbha_04bb_odBoxOk 2
      ⟨237, 238, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_22 :
    m7bbha_04bb_odBoxOk 2
      ⟨476, 477, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_23 :
    m7bbha_04bb_odBoxOk 2
      ⟨477, 478, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_24 :
    m7bbha_04bb_odBoxOk 2
      ⟨478, 479, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_25 :
    m7bbha_04bb_odBoxOk 2
      ⟨479, 480, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_26 :
    m7bbha_04bb_odBoxOk 2
      ⟨480, 481, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_27 :
    m7bbha_04bb_odBoxOk 2
      ⟨481, 482, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_28 :
    m7bbha_04bb_odBoxOk 2
      ⟨482, 483, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_29 :
    m7bbha_04bb_odBoxOk 2
      ⟨483, 484, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_30 :
    m7bbha_04bb_odBoxOk 2
      ⟨484, 485, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_31 :
    m7bbha_04bb_odBoxOk 2
      ⟨485, 486, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_32 :
    m7bbha_04bb_odBoxOk 2
      ⟨486, 487, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_33 :
    m7bbha_04bb_odBoxOk 2
      ⟨487, 488, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_34 :
    m7bbha_04bb_odBoxOk 2
      ⟨488, 489, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_35 :
    m7bbha_04bb_odBoxOk 2
      ⟨489, 490, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_36 :
    m7bbha_04bb_odBoxOk 2
      ⟨490, 491, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_37 :
    m7bbha_04bb_odBoxOk 2
      ⟨491, 492, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_38 :
    m7bbha_04bb_odBoxOk 2
      ⟨492, 493, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_39 :
    m7bbha_04bb_odBoxOk 2
      ⟨493, 494, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_40 :
    m7bbha_04bb_odBoxOk 2
      ⟨494, 495, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_41 :
    m7bbha_04bb_odBoxOk 2
      ⟨495, 496, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_42 :
    m7bbha_04bb_odBoxOk 2
      ⟨496, 497, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_43 :
    m7bbha_04bb_odBoxOk 2
      ⟨497, 498, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_44 :
    m7bbha_04bb_odBoxOk 2
      ⟨498, 499, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_45 :
    m7bbha_04bb_odBoxOk 2
      ⟨499, 500, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_46 :
    m7bbha_04bb_odBoxOk 2
      ⟨500, 501, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_47 :
    m7bbha_04bb_odBoxOk 2
      ⟨501, 502, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_48 :
    m7bbha_04bb_odBoxOk 2
      ⟨502, 503, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_49 :
    m7bbha_04bb_odBoxOk 2
      ⟨503, 504, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_50 :
    m7bbha_04bb_odBoxOk 2
      ⟨504, 505, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_51 :
    m7bbha_04bb_odBoxOk 2
      ⟨505, 506, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_52 :
    m7bbha_04bb_odBoxOk 2
      ⟨506, 507, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_53 :
    m7bbha_04bb_odBoxOk 2
      ⟨507, 508, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_54 :
    m7bbha_04bb_odBoxOk 2
      ⟨508, 509, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_55 :
    m7bbha_04bb_odBoxOk 2
      ⟨509, 511, 128, 45, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_56 :
    m7bbha_04bb_odBoxOk 2
      ⟨511, 513, 128, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_57 :
    m7bbha_04bb_odBoxOk 2
      ⟨513, 515, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_58 :
    m7bbha_04bb_odBoxOk 2
      ⟨515, 517, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_59 :
    m7bbha_04bb_odBoxOk 2
      ⟨517, 519, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_60 :
    m7bbha_04bb_odBoxOk 2
      ⟨519, 521, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_61 :
    m7bbha_04bb_odBoxOk 2
      ⟨521, 523, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_62 :
    m7bbha_04bb_odBoxOk 2
      ⟨523, 525, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_63 :
    m7bbha_04bb_odBoxOk 2
      ⟨525, 527, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_64 :
    m7bbha_04bb_odBoxOk 2
      ⟨527, 529, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_65 :
    m7bbha_04bb_odBoxOk 2
      ⟨529, 531, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_66 :
    m7bbha_04bb_odBoxOk 2
      ⟨531, 533, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_67 :
    m7bbha_04bb_odBoxOk 2
      ⟨533, 535, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_68 :
    m7bbha_04bb_odBoxOk 2
      ⟨535, 536, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_69 :
    m7bbha_04bb_odBoxOk 2
      ⟨536, 537, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_70 :
    m7bbha_04bb_odBoxOk 2
      ⟨537, 538, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_71 :
    m7bbha_04bb_odBoxOk 2
      ⟨538, 539, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_72 :
    m7bbha_04bb_odBoxOk 2
      ⟨539, 540, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_73 :
    m7bbha_04bb_odBoxOk 2
      ⟨540, 541, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_74 :
    m7bbha_04bb_odBoxOk 2
      ⟨541, 542, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_75 :
    m7bbha_04bb_odBoxOk 2
      ⟨542, 543, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_76 :
    m7bbha_04bb_odBoxOk 2
      ⟨543, 544, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_77 :
    m7bbha_04bb_odBoxOk 2
      ⟨544, 545, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_78 :
    m7bbha_04bb_odBoxOk 2
      ⟨545, 546, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_79 :
    m7bbha_04bb_odBoxOk 2
      ⟨546, 547, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_80 :
    m7bbha_04bb_odBoxOk 2
      ⟨547, 548, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_81 :
    m7bbha_04bb_odBoxOk 2
      ⟨548, 549, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_82 :
    m7bbha_04bb_odBoxOk 2
      ⟨549, 550, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_83 :
    m7bbha_04bb_odBoxOk 2
      ⟨550, 551, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_84 :
    m7bbha_04bb_odBoxOk 2
      ⟨551, 553, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_85 :
    m7bbha_04bb_odBoxOk 2
      ⟨553, 555, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_86 :
    m7bbha_04bb_odBoxOk 2
      ⟨555, 557, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_87 :
    m7bbha_04bb_odBoxOk 2
      ⟨557, 559, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_88 :
    m7bbha_04bb_odBoxOk 2
      ⟨559, 561, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_89 :
    m7bbha_04bb_odBoxOk 2
      ⟨561, 563, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_90 :
    m7bbha_04bb_odBoxOk 2
      ⟨563, 565, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_91 :
    m7bbha_04bb_odBoxOk 2
      ⟨565, 567, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_92 :
    m7bbha_04bb_odBoxOk 2
      ⟨567, 569, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_93 :
    m7bbha_04bb_odBoxOk 2
      ⟨569, 571, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_94 :
    m7bbha_04bb_odBoxOk 2
      ⟨571, 573, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_95 :
    m7bbha_04bb_odBoxOk 2
      ⟨573, 575, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_96 :
    m7bbha_04bb_odBoxOk 2
      ⟨575, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_97 :
    m7bbha_04bb_odBoxOk 2
      ⟨577, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_98 :
    m7bbha_04bb_odBoxOk 2
      ⟨579, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_99 :
    m7bbha_04bb_odBoxOk 2
      ⟨581, 583, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_100 :
    m7bbha_04bb_odBoxOk 2
      ⟨583, 585, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_101 :
    m7bbha_04bb_odBoxOk 2
      ⟨585, 587, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_102 :
    m7bbha_04bb_odBoxOk 2
      ⟨587, 589, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_103 :
    m7bbha_04bb_odBoxOk 2
      ⟨589, 593, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_104 :
    m7bbha_04bb_odBoxOk 2
      ⟨593, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_105 :
    m7bbha_04bb_odBoxOk 2
      ⟨597, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_106 :
    m7bbha_04bb_odBoxOk 2
      ⟨601, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_107 :
    m7bbha_04bb_odBoxOk 2
      ⟨605, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_108 :
    m7bbha_04bb_odBoxOk 2
      ⟨609, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_109 :
    m7bbha_04bb_odBoxOk 2
      ⟨613, 617, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_110 :
    m7bbha_04bb_odBoxOk 2
      ⟨617, 621, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_111 :
    m7bbha_04bb_odBoxOk 2
      ⟨621, 625, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_112 :
    m7bbha_04bb_odBoxOk 2
      ⟨625, 629, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_113 :
    m7bbha_04bb_odBoxOk 2
      ⟨629, 633, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_114 :
    m7bbha_04bb_odBoxOk 2
      ⟨633, 637, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_115 :
    m7bbha_04bb_odBoxOk 2
      ⟨637, 641, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_116 :
    m7bbha_04bb_odBoxOk 2
      ⟨641, 645, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_117 :
    m7bbha_04bb_odBoxOk 2
      ⟨645, 649, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_118 :
    m7bbha_04bb_odBoxOk 2
      ⟨649, 653, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_119 :
    m7bbha_04bb_odBoxOk 2
      ⟨653, 657, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_120 :
    m7bbha_04bb_odBoxOk 2
      ⟨657, 661, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_121 :
    m7bbha_04bb_odBoxOk 2
      ⟨661, 669, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_122 :
    m7bbha_04bb_odBoxOk 2
      ⟨669, 677, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_123 :
    m7bbha_04bb_odBoxOk 2
      ⟨677, 685, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_124 :
    m7bbha_04bb_odBoxOk 2
      ⟨685, 693, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_125 :
    m7bbha_04bb_odBoxOk 2
      ⟨693, 701, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_126 :
    m7bbha_04bb_odBoxOk 2
      ⟨701, 709, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_127 :
    m7bbha_04bb_odBoxOk 2
      ⟨709, 717, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_128 :
    m7bbha_04bb_odBoxOk 2
      ⟨717, 725, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_129 :
    m7bbha_04bb_odBoxOk 2
      ⟨725, 733, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_130 :
    m7bbha_04bb_odBoxOk 2
      ⟨733, 741, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_131 :
    m7bbha_04bb_odBoxOk 2
      ⟨741, 749, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_132 :
    m7bbha_04bb_odBoxOk 2
      ⟨749, 757, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_133 :
    m7bbha_04bb_odBoxOk 2
      ⟨757, 765, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_134 :
    m7bbha_04bb_odBoxOk 2
      ⟨765, 773, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_135 :
    m7bbha_04bb_odBoxOk 2
      ⟨773, 781, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_136 :
    m7bbha_04bb_odBoxOk 2
      ⟨781, 789, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_137 :
    m7bbha_04bb_odBoxOk 2
      ⟨789, 797, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_138 :
    m7bbha_04bb_odBoxOk 2
      ⟨797, 805, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_139 :
    m7bbha_04bb_odBoxOk 2
      ⟨805, 813, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_140 :
    m7bbha_04bb_odBoxOk 2
      ⟨813, 821, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_141 :
    m7bbha_04bb_odBoxOk 2
      ⟨821, 829, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_142 :
    m7bbha_04bb_odBoxOk 2
      ⟨829, 837, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_143 :
    m7bbha_04bb_odBoxOk 2
      ⟨837, 845, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_144 :
    m7bbha_04bb_odBoxOk 2
      ⟨845, 853, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_145 :
    m7bbha_04bb_odBoxOk 2
      ⟨853, 861, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_146 :
    m7bbha_04bb_odBoxOk 2
      ⟨861, 869, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_147 :
    m7bbha_04bb_odBoxOk 2
      ⟨869, 877, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_148 :
    m7bbha_04bb_odBoxOk 2
      ⟨877, 885, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_149 :
    m7bbha_04bb_odBoxOk 2
      ⟨885, 893, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_150 :
    m7bbha_04bb_odBoxOk 2
      ⟨893, 901, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_151 :
    m7bbha_04bb_odBoxOk 2
      ⟨901, 909, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_152 :
    m7bbha_04bb_odBoxOk 2
      ⟨909, 925, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_153 :
    m7bbha_04bb_odBoxOk 2
      ⟨925, 941, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_154 :
    m7bbha_04bb_odBoxOk 2
      ⟨941, 957, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_155 :
    m7bbha_04bb_odBoxOk 2
      ⟨957, 973, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_156 :
    m7bbha_04bb_odBoxOk 2
      ⟨973, 989, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_157 :
    m7bbha_04bb_odBoxOk 2
      ⟨989, 1005, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_158 :
    m7bbha_04bb_odBoxOk 2
      ⟨1005, 1021, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_159 :
    m7bbha_04bb_odBoxOk 2
      ⟨1021, 1037, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_160 :
    m7bbha_04bb_odBoxOk 2
      ⟨1037, 1053, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_161 :
    m7bbha_04bb_odBoxOk 2
      ⟨1053, 1069, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_162 :
    m7bbha_04bb_odBoxOk 2
      ⟨1069, 1085, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_163 :
    m7bbha_04bb_odBoxOk 2
      ⟨1085, 1101, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_164 :
    m7bbha_04bb_odBoxOk 2
      ⟨1101, 1117, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_165 :
    m7bbha_04bb_odBoxOk 2
      ⟨1117, 1133, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_166 :
    m7bbha_04bb_odBoxOk 2
      ⟨1133, 1149, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_167 :
    m7bbha_04bb_odBoxOk 2
      ⟨1149, 1165, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_168 :
    m7bbha_04bb_odBoxOk 2
      ⟨1165, 1181, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_169 :
    m7bbha_04bb_odBoxOk 2
      ⟨1181, 1197, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_170 :
    m7bbha_04bb_odBoxOk 2
      ⟨1197, 1213, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_171 :
    m7bbha_04bb_odBoxOk 2
      ⟨1213, 1229, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_172 :
    m7bbha_04bb_odBoxOk 2
      ⟨1229, 1245, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_173 :
    m7bbha_04bb_odBoxOk 2
      ⟨1245, 1277, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_174 :
    m7bbha_04bb_odBoxOk 2
      ⟨1277, 1309, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_175 :
    m7bbha_04bb_odBoxOk 2
      ⟨1309, 1341, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_176 :
    m7bbha_04bb_odBoxOk 2
      ⟨1341, 1373, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_177 :
    m7bbha_04bb_odBoxOk 2
      ⟨1373, 1405, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_178 :
    m7bbha_04bb_odBoxOk 2
      ⟨1405, 1437, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_179 :
    m7bbha_04bb_odBoxOk 2
      ⟨1437, 1469, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_180 :
    m7bbha_04bb_odBoxOk 2
      ⟨1469, 1501, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_181 :
    m7bbha_04bb_odBoxOk 2
      ⟨1501, 1533, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_182 :
    m7bbha_04bb_odBoxOk 2
      ⟨1533, 1565, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_183 :
    m7bbha_04bb_odBoxOk 2
      ⟨1565, 1597, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_184 :
    m7bbha_04bb_odBoxOk 2
      ⟨1597, 1629, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_185 :
    m7bbha_04bb_odBoxOk 2
      ⟨1629, 1661, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_186 :
    m7bbha_04bb_odBoxOk 2
      ⟨1661, 1693, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_187 :
    m7bbha_04bb_odBoxOk 2
      ⟨1693, 1757, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_188 :
    m7bbha_04bb_odBoxOk 2
      ⟨1757, 1821, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_189 :
    m7bbha_04bb_odBoxOk 2
      ⟨1821, 1885, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_190 :
    m7bbha_04bb_odBoxOk 2
      ⟨1885, 1949, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_191 :
    m7bbha_04bb_odBoxOk 2
      ⟨1949, 2013, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_192 :
    m7bbha_04bb_odBoxOk 2
      ⟨2013, 2077, 128, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_193 :
    m7bbha_04bb_odBoxOk 2
      ⟨2077, 2141, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_194 :
    m7bbha_04bb_odBoxOk 2
      ⟨2141, 2205, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_195 :
    m7bbha_04bb_odBoxOk 2
      ⟨2205, 2269, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_196 :
    m7bbha_04bb_odBoxOk 2
      ⟨2269, 2333, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_197 :
    m7bbha_04bb_odBoxOk 2
      ⟨2333, 2397, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_198 :
    m7bbha_04bb_odBoxOk 2
      ⟨2397, 2461, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_199 :
    m7bbha_04bb_odBoxOk 2
      ⟨2461, 2589, 128, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_200 :
    m7bbha_04bb_odBoxOk 2
      ⟨2589, 2717, 128, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_201 :
    m7bbha_04bb_odBoxOk 2
      ⟨2717, 2845, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_202 :
    m7bbha_04bb_odBoxOk 2
      ⟨2845, 2973, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_203 :
    m7bbha_04bb_odBoxOk 2
      ⟨2973, 3101, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_204 :
    m7bbha_04bb_odBoxOk 2
      ⟨3101, 3229, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_205 :
    m7bbha_04bb_odBoxOk 2
      ⟨3229, 3357, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_206 :
    m7bbha_04bb_odBoxOk 2
      ⟨3357, 3485, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_207 :
    m7bbha_04bb_odBoxOk 2
      ⟨3485, 3613, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_208 :
    m7bbha_04bb_odBoxOk 2
      ⟨3613, 3741, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_209 :
    m7bbha_04bb_odBoxOk 2
      ⟨3741, 3869, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_210 :
    m7bbha_04bb_odBoxOk 2
      ⟨3869, 4125, 128, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_211 :
    m7bbha_04bb_odBoxOk 2
      ⟨4125, 4381, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_212 :
    m7bbha_04bb_odBoxOk 2
      ⟨4381, 4637, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_213 :
    m7bbha_04bb_odBoxOk 2
      ⟨4637, 4893, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_214 :
    m7bbha_04bb_odBoxOk 2
      ⟨4893, 5149, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_215 :
    m7bbha_04bb_odBoxOk 2
      ⟨5149, 5405, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_216 :
    m7bbha_04bb_odBoxOk 2
      ⟨5405, 5661, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_217 :
    m7bbha_04bb_odBoxOk 2
      ⟨11322, 11805, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_218 :
    m7bbha_04bb_odBoxOk 2
      ⟨11805, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbha_04bb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_04bb_pPos m7bbha_04bb_pNeg m7bbha_04bb_pPosCol m7bbha_04bb_pNegCol
      4114 4120 10905 10920 8000 2
      48 1
      519 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_04bb_pPos m7bbha_04bb_pNeg m7bbha_04bb_pPosCol m7bbha_04bb_pNegCol
      4114 4120 10905 10920 8000 2
      48 1
      3 1 (m7bbha_04bb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_59 <|
  hr
private theorem m7bbha_04bb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_04bb_pPos m7bbha_04bb_pNeg m7bbha_04bb_pPosCol m7bbha_04bb_pNegCol
      4114 4120 10905 10920 8000 2
      48 1
      657 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_04bb_pPos m7bbha_04bb_pNeg m7bbha_04bb_pPosCol m7bbha_04bb_pNegCol
      4114 4120 10905 10920 8000 2
      48 1
      519 128 (m7bbha_04bb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_119 <|
  hr
private theorem m7bbha_04bb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_04bb_pPos m7bbha_04bb_pNeg m7bbha_04bb_pPosCol m7bbha_04bb_pNegCol
      4114 4120 10905 10920 8000 2
      48 1
      1469 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_04bb_pPos m7bbha_04bb_pNeg m7bbha_04bb_pPosCol m7bbha_04bb_pNegCol
      4114 4120 10905 10920 8000 2
      48 1
      657 128 (m7bbha_04bb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_179 <|
  hr
private theorem m7bbha_04bb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_04bb_pPos m7bbha_04bb_pNeg m7bbha_04bb_pPosCol m7bbha_04bb_pNegCol
      4114 4120 10905 10920 8000 2
      48 1
      1469 128 m7bbha_04bb_od2_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbha_04bb_od2_218 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbha_04bb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbha_04bb_pPos m7bbha_04bb_pNeg m7bbha_04bb_pPosCol m7bbha_04bb_pNegCol
      4114 4120 10905 10920 8000 2
      48 1
      3 1 m7bbha_04bb_od2_boxes = true :=
  m7bbha_04bb_od2_ok_s0 <|
  m7bbha_04bb_od2_ok_s1 <|
  m7bbha_04bb_od2_ok_s2 <|
  m7bbha_04bb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
