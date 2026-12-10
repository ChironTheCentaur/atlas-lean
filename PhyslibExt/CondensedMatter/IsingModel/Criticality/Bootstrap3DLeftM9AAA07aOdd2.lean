/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA07aCore

/-!
# Mixed Odd Chunk 2 for `[0.516,0.5165]x[1.364688,1.36625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9aaa_07a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_07a_od2_0 :
    m9aaa_07a_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_1 :
    m9aaa_07a_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_2 :
    m9aaa_07a_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_3 :
    m9aaa_07a_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_4 :
    m9aaa_07a_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_5 :
    m9aaa_07a_odBoxOk 2
      ⟨54, 55, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_6 :
    m9aaa_07a_odBoxOk 2
      ⟨110, 111, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_7 :
    m9aaa_07a_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_8 :
    m9aaa_07a_odBoxOk 2
      ⟨224, 225, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_9 :
    m9aaa_07a_odBoxOk 2
      ⟨225, 226, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_10 :
    m9aaa_07a_odBoxOk 2
      ⟨226, 227, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_11 :
    m9aaa_07a_odBoxOk 2
      ⟨227, 228, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_12 :
    m9aaa_07a_odBoxOk 2
      ⟨228, 229, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_13 :
    m9aaa_07a_odBoxOk 2
      ⟨229, 230, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_14 :
    m9aaa_07a_odBoxOk 2
      ⟨230, 231, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_15 :
    m9aaa_07a_odBoxOk 2
      ⟨231, 232, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_16 :
    m9aaa_07a_odBoxOk 2
      ⟨232, 233, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_17 :
    m9aaa_07a_odBoxOk 2
      ⟨233, 234, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_18 :
    m9aaa_07a_odBoxOk 2
      ⟨234, 235, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_19 :
    m9aaa_07a_odBoxOk 2
      ⟨235, 236, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_20 :
    m9aaa_07a_odBoxOk 2
      ⟨472, 473, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_21 :
    m9aaa_07a_odBoxOk 2
      ⟨473, 474, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_22 :
    m9aaa_07a_odBoxOk 2
      ⟨474, 475, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_23 :
    m9aaa_07a_odBoxOk 2
      ⟨475, 476, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_24 :
    m9aaa_07a_odBoxOk 2
      ⟨476, 477, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_25 :
    m9aaa_07a_odBoxOk 2
      ⟨477, 478, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_26 :
    m9aaa_07a_odBoxOk 2
      ⟨478, 479, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_27 :
    m9aaa_07a_odBoxOk 2
      ⟨479, 480, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_28 :
    m9aaa_07a_odBoxOk 2
      ⟨480, 481, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_29 :
    m9aaa_07a_odBoxOk 2
      ⟨481, 482, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_30 :
    m9aaa_07a_odBoxOk 2
      ⟨482, 483, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_31 :
    m9aaa_07a_odBoxOk 2
      ⟨483, 484, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_32 :
    m9aaa_07a_odBoxOk 2
      ⟨484, 485, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_33 :
    m9aaa_07a_odBoxOk 2
      ⟨485, 486, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_34 :
    m9aaa_07a_odBoxOk 2
      ⟨486, 487, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_35 :
    m9aaa_07a_odBoxOk 2
      ⟨487, 488, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_36 :
    m9aaa_07a_odBoxOk 2
      ⟨488, 489, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_37 :
    m9aaa_07a_odBoxOk 2
      ⟨489, 490, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_38 :
    m9aaa_07a_odBoxOk 2
      ⟨245, 246, 64, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_39 :
    m9aaa_07a_odBoxOk 2
      ⟨246, 247, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_40 :
    m9aaa_07a_odBoxOk 2
      ⟨247, 248, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_41 :
    m9aaa_07a_odBoxOk 2
      ⟨248, 249, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_42 :
    m9aaa_07a_odBoxOk 2
      ⟨249, 250, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_43 :
    m9aaa_07a_odBoxOk 2
      ⟨250, 251, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_44 :
    m9aaa_07a_odBoxOk 2
      ⟨251, 252, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_45 :
    m9aaa_07a_odBoxOk 2
      ⟨252, 253, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_46 :
    m9aaa_07a_odBoxOk 2
      ⟨253, 254, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_47 :
    m9aaa_07a_odBoxOk 2
      ⟨254, 255, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_48 :
    m9aaa_07a_odBoxOk 2
      ⟨255, 256, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_49 :
    m9aaa_07a_odBoxOk 2
      ⟨256, 257, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_50 :
    m9aaa_07a_odBoxOk 2
      ⟨257, 258, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_51 :
    m9aaa_07a_odBoxOk 2
      ⟨258, 259, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_52 :
    m9aaa_07a_odBoxOk 2
      ⟨259, 260, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_53 :
    m9aaa_07a_odBoxOk 2
      ⟨260, 261, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_54 :
    m9aaa_07a_odBoxOk 2
      ⟨261, 262, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_55 :
    m9aaa_07a_odBoxOk 2
      ⟨262, 263, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_56 :
    m9aaa_07a_odBoxOk 2
      ⟨263, 264, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_57 :
    m9aaa_07a_odBoxOk 2
      ⟨264, 265, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_58 :
    m9aaa_07a_odBoxOk 2
      ⟨265, 266, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_59 :
    m9aaa_07a_odBoxOk 2
      ⟨266, 267, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_60 :
    m9aaa_07a_odBoxOk 2
      ⟨267, 268, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_61 :
    m9aaa_07a_odBoxOk 2
      ⟨268, 269, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_62 :
    m9aaa_07a_odBoxOk 2
      ⟨269, 270, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_63 :
    m9aaa_07a_odBoxOk 2
      ⟨540, 541, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_64 :
    m9aaa_07a_odBoxOk 2
      ⟨541, 542, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_65 :
    m9aaa_07a_odBoxOk 2
      ⟨542, 543, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_66 :
    m9aaa_07a_odBoxOk 2
      ⟨543, 544, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_67 :
    m9aaa_07a_odBoxOk 2
      ⟨544, 545, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_68 :
    m9aaa_07a_odBoxOk 2
      ⟨545, 546, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_69 :
    m9aaa_07a_odBoxOk 2
      ⟨546, 547, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_70 :
    m9aaa_07a_odBoxOk 2
      ⟨547, 548, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_71 :
    m9aaa_07a_odBoxOk 2
      ⟨548, 549, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_72 :
    m9aaa_07a_odBoxOk 2
      ⟨549, 550, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_73 :
    m9aaa_07a_odBoxOk 2
      ⟨550, 551, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_74 :
    m9aaa_07a_odBoxOk 2
      ⟨551, 552, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_75 :
    m9aaa_07a_odBoxOk 2
      ⟨552, 553, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_76 :
    m9aaa_07a_odBoxOk 2
      ⟨553, 554, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_77 :
    m9aaa_07a_odBoxOk 2
      ⟨554, 555, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_78 :
    m9aaa_07a_odBoxOk 2
      ⟨555, 556, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_79 :
    m9aaa_07a_odBoxOk 2
      ⟨556, 557, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_80 :
    m9aaa_07a_odBoxOk 2
      ⟨557, 558, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_81 :
    m9aaa_07a_odBoxOk 2
      ⟨558, 559, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_82 :
    m9aaa_07a_odBoxOk 2
      ⟨559, 560, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_83 :
    m9aaa_07a_odBoxOk 2
      ⟨560, 561, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_84 :
    m9aaa_07a_odBoxOk 2
      ⟨561, 562, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_85 :
    m9aaa_07a_odBoxOk 2
      ⟨562, 563, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_86 :
    m9aaa_07a_odBoxOk 2
      ⟨563, 564, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_87 :
    m9aaa_07a_odBoxOk 2
      ⟨564, 565, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_88 :
    m9aaa_07a_odBoxOk 2
      ⟨565, 566, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_89 :
    m9aaa_07a_odBoxOk 2
      ⟨566, 567, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_90 :
    m9aaa_07a_odBoxOk 2
      ⟨567, 568, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_91 :
    m9aaa_07a_odBoxOk 2
      ⟨568, 569, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_92 :
    m9aaa_07a_odBoxOk 2
      ⟨569, 570, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_93 :
    m9aaa_07a_odBoxOk 2
      ⟨570, 571, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_94 :
    m9aaa_07a_odBoxOk 2
      ⟨571, 573, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_95 :
    m9aaa_07a_odBoxOk 2
      ⟨573, 575, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_96 :
    m9aaa_07a_odBoxOk 2
      ⟨575, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_97 :
    m9aaa_07a_odBoxOk 2
      ⟨577, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_98 :
    m9aaa_07a_odBoxOk 2
      ⟨579, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_99 :
    m9aaa_07a_odBoxOk 2
      ⟨581, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_100 :
    m9aaa_07a_odBoxOk 2
      ⟨583, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_101 :
    m9aaa_07a_odBoxOk 2
      ⟨585, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_102 :
    m9aaa_07a_odBoxOk 2
      ⟨587, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_103 :
    m9aaa_07a_odBoxOk 2
      ⟨589, 591, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_104 :
    m9aaa_07a_odBoxOk 2
      ⟨591, 593, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_105 :
    m9aaa_07a_odBoxOk 2
      ⟨593, 595, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_106 :
    m9aaa_07a_odBoxOk 2
      ⟨595, 597, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_107 :
    m9aaa_07a_odBoxOk 2
      ⟨597, 599, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_108 :
    m9aaa_07a_odBoxOk 2
      ⟨599, 601, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_109 :
    m9aaa_07a_odBoxOk 2
      ⟨601, 603, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_110 :
    m9aaa_07a_odBoxOk 2
      ⟨603, 605, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_111 :
    m9aaa_07a_odBoxOk 2
      ⟨605, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_112 :
    m9aaa_07a_odBoxOk 2
      ⟨609, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_113 :
    m9aaa_07a_odBoxOk 2
      ⟨613, 617, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_114 :
    m9aaa_07a_odBoxOk 2
      ⟨617, 621, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_115 :
    m9aaa_07a_odBoxOk 2
      ⟨621, 625, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_116 :
    m9aaa_07a_odBoxOk 2
      ⟨625, 629, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_117 :
    m9aaa_07a_odBoxOk 2
      ⟨629, 633, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_118 :
    m9aaa_07a_odBoxOk 2
      ⟨633, 637, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_119 :
    m9aaa_07a_odBoxOk 2
      ⟨637, 641, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_120 :
    m9aaa_07a_odBoxOk 2
      ⟨641, 645, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_121 :
    m9aaa_07a_odBoxOk 2
      ⟨645, 649, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_122 :
    m9aaa_07a_odBoxOk 2
      ⟨649, 653, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_123 :
    m9aaa_07a_odBoxOk 2
      ⟨653, 657, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_124 :
    m9aaa_07a_odBoxOk 2
      ⟨657, 661, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_125 :
    m9aaa_07a_odBoxOk 2
      ⟨661, 665, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_126 :
    m9aaa_07a_odBoxOk 2
      ⟨665, 669, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_127 :
    m9aaa_07a_odBoxOk 2
      ⟨669, 673, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_128 :
    m9aaa_07a_odBoxOk 2
      ⟨673, 677, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_129 :
    m9aaa_07a_odBoxOk 2
      ⟨677, 681, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_130 :
    m9aaa_07a_odBoxOk 2
      ⟨681, 685, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_131 :
    m9aaa_07a_odBoxOk 2
      ⟨685, 689, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_132 :
    m9aaa_07a_odBoxOk 2
      ⟨689, 693, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_133 :
    m9aaa_07a_odBoxOk 2
      ⟨693, 697, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_134 :
    m9aaa_07a_odBoxOk 2
      ⟨697, 701, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_135 :
    m9aaa_07a_odBoxOk 2
      ⟨701, 705, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_136 :
    m9aaa_07a_odBoxOk 2
      ⟨705, 713, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_137 :
    m9aaa_07a_odBoxOk 2
      ⟨713, 721, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_138 :
    m9aaa_07a_odBoxOk 2
      ⟨721, 729, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_139 :
    m9aaa_07a_odBoxOk 2
      ⟨729, 737, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_140 :
    m9aaa_07a_odBoxOk 2
      ⟨737, 745, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_141 :
    m9aaa_07a_odBoxOk 2
      ⟨745, 753, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_142 :
    m9aaa_07a_odBoxOk 2
      ⟨753, 761, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_143 :
    m9aaa_07a_odBoxOk 2
      ⟨761, 769, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_144 :
    m9aaa_07a_odBoxOk 2
      ⟨769, 777, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_145 :
    m9aaa_07a_odBoxOk 2
      ⟨777, 785, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_146 :
    m9aaa_07a_odBoxOk 2
      ⟨785, 793, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_147 :
    m9aaa_07a_odBoxOk 2
      ⟨793, 801, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_148 :
    m9aaa_07a_odBoxOk 2
      ⟨801, 809, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_149 :
    m9aaa_07a_odBoxOk 2
      ⟨809, 817, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_150 :
    m9aaa_07a_odBoxOk 2
      ⟨817, 825, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_151 :
    m9aaa_07a_odBoxOk 2
      ⟨825, 833, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_152 :
    m9aaa_07a_odBoxOk 2
      ⟨833, 841, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_153 :
    m9aaa_07a_odBoxOk 2
      ⟨841, 849, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_154 :
    m9aaa_07a_odBoxOk 2
      ⟨849, 857, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_155 :
    m9aaa_07a_odBoxOk 2
      ⟨857, 865, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_156 :
    m9aaa_07a_odBoxOk 2
      ⟨865, 873, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_157 :
    m9aaa_07a_odBoxOk 2
      ⟨873, 881, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_158 :
    m9aaa_07a_odBoxOk 2
      ⟨881, 889, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_159 :
    m9aaa_07a_odBoxOk 2
      ⟨889, 897, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_160 :
    m9aaa_07a_odBoxOk 2
      ⟨897, 905, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_161 :
    m9aaa_07a_odBoxOk 2
      ⟨905, 913, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_162 :
    m9aaa_07a_odBoxOk 2
      ⟨913, 921, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_163 :
    m9aaa_07a_odBoxOk 2
      ⟨921, 929, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_164 :
    m9aaa_07a_odBoxOk 2
      ⟨929, 937, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_165 :
    m9aaa_07a_odBoxOk 2
      ⟨937, 945, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_166 :
    m9aaa_07a_odBoxOk 2
      ⟨945, 953, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_167 :
    m9aaa_07a_odBoxOk 2
      ⟨953, 961, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_168 :
    m9aaa_07a_odBoxOk 2
      ⟨961, 969, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_169 :
    m9aaa_07a_odBoxOk 2
      ⟨969, 977, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_170 :
    m9aaa_07a_odBoxOk 2
      ⟨977, 985, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_171 :
    m9aaa_07a_odBoxOk 2
      ⟨985, 993, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_172 :
    m9aaa_07a_odBoxOk 2
      ⟨993, 1001, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_173 :
    m9aaa_07a_odBoxOk 2
      ⟨1001, 1009, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_174 :
    m9aaa_07a_odBoxOk 2
      ⟨1009, 1017, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_175 :
    m9aaa_07a_odBoxOk 2
      ⟨1017, 1025, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_176 :
    m9aaa_07a_odBoxOk 2
      ⟨1025, 1033, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_177 :
    m9aaa_07a_odBoxOk 2
      ⟨1033, 1041, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_178 :
    m9aaa_07a_odBoxOk 2
      ⟨1041, 1049, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_179 :
    m9aaa_07a_odBoxOk 2
      ⟨1049, 1065, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_180 :
    m9aaa_07a_odBoxOk 2
      ⟨1065, 1081, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_181 :
    m9aaa_07a_odBoxOk 2
      ⟨1081, 1097, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_182 :
    m9aaa_07a_odBoxOk 2
      ⟨1097, 1113, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_183 :
    m9aaa_07a_odBoxOk 2
      ⟨1113, 1129, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_184 :
    m9aaa_07a_odBoxOk 2
      ⟨1129, 1145, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_185 :
    m9aaa_07a_odBoxOk 2
      ⟨1145, 1161, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_186 :
    m9aaa_07a_odBoxOk 2
      ⟨1161, 1177, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_187 :
    m9aaa_07a_odBoxOk 2
      ⟨1177, 1193, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_188 :
    m9aaa_07a_odBoxOk 2
      ⟨1193, 1209, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_189 :
    m9aaa_07a_odBoxOk 2
      ⟨1209, 1225, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_190 :
    m9aaa_07a_odBoxOk 2
      ⟨1225, 1241, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_191 :
    m9aaa_07a_odBoxOk 2
      ⟨1241, 1257, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_192 :
    m9aaa_07a_odBoxOk 2
      ⟨1257, 1273, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_193 :
    m9aaa_07a_odBoxOk 2
      ⟨1273, 1289, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_194 :
    m9aaa_07a_odBoxOk 2
      ⟨1289, 1305, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_195 :
    m9aaa_07a_odBoxOk 2
      ⟨1305, 1321, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_196 :
    m9aaa_07a_odBoxOk 2
      ⟨1321, 1337, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_197 :
    m9aaa_07a_odBoxOk 2
      ⟨1337, 1353, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_198 :
    m9aaa_07a_odBoxOk 2
      ⟨1353, 1369, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_199 :
    m9aaa_07a_odBoxOk 2
      ⟨1369, 1401, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_200 :
    m9aaa_07a_odBoxOk 2
      ⟨1401, 1433, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_201 :
    m9aaa_07a_odBoxOk 2
      ⟨1433, 1465, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_202 :
    m9aaa_07a_odBoxOk 2
      ⟨1465, 1497, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_203 :
    m9aaa_07a_odBoxOk 2
      ⟨1497, 1529, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_204 :
    m9aaa_07a_odBoxOk 2
      ⟨1529, 1561, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_205 :
    m9aaa_07a_odBoxOk 2
      ⟨1561, 1593, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_206 :
    m9aaa_07a_odBoxOk 2
      ⟨1593, 1625, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_207 :
    m9aaa_07a_odBoxOk 2
      ⟨1625, 1657, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_208 :
    m9aaa_07a_odBoxOk 2
      ⟨1657, 1689, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_209 :
    m9aaa_07a_odBoxOk 2
      ⟨1689, 1721, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_210 :
    m9aaa_07a_odBoxOk 2
      ⟨1721, 1753, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_211 :
    m9aaa_07a_odBoxOk 2
      ⟨1753, 1785, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_212 :
    m9aaa_07a_odBoxOk 2
      ⟨1785, 1817, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_213 :
    m9aaa_07a_odBoxOk 2
      ⟨1817, 1849, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_214 :
    m9aaa_07a_odBoxOk 2
      ⟨1849, 1881, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_215 :
    m9aaa_07a_odBoxOk 2
      ⟨1881, 1913, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_216 :
    m9aaa_07a_odBoxOk 2
      ⟨1913, 1945, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_217 :
    m9aaa_07a_odBoxOk 2
      ⟨1945, 1977, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_218 :
    m9aaa_07a_odBoxOk 2
      ⟨1977, 2041, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_219 :
    m9aaa_07a_odBoxOk 2
      ⟨2041, 2105, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_220 :
    m9aaa_07a_odBoxOk 2
      ⟨2105, 2169, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_221 :
    m9aaa_07a_odBoxOk 2
      ⟨2169, 2233, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_222 :
    m9aaa_07a_odBoxOk 2
      ⟨2233, 2297, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_223 :
    m9aaa_07a_odBoxOk 2
      ⟨2297, 2361, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_224 :
    m9aaa_07a_odBoxOk 2
      ⟨2361, 2425, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_225 :
    m9aaa_07a_odBoxOk 2
      ⟨2425, 2489, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_226 :
    m9aaa_07a_odBoxOk 2
      ⟨2489, 2553, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_227 :
    m9aaa_07a_odBoxOk 2
      ⟨2553, 2617, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_228 :
    m9aaa_07a_odBoxOk 2
      ⟨2617, 2681, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_229 :
    m9aaa_07a_odBoxOk 2
      ⟨2681, 2745, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_230 :
    m9aaa_07a_odBoxOk 2
      ⟨2745, 2809, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_231 :
    m9aaa_07a_odBoxOk 2
      ⟨2809, 2873, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_232 :
    m9aaa_07a_odBoxOk 2
      ⟨2873, 2937, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_233 :
    m9aaa_07a_odBoxOk 2
      ⟨2937, 3001, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_234 :
    m9aaa_07a_odBoxOk 2
      ⟨3001, 3065, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_235 :
    m9aaa_07a_odBoxOk 2
      ⟨3065, 3193, 128, 25, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_236 :
    m9aaa_07a_odBoxOk 2
      ⟨3193, 3321, 128, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_237 :
    m9aaa_07a_odBoxOk 2
      ⟨3321, 3449, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_238 :
    m9aaa_07a_odBoxOk 2
      ⟨3449, 3577, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_239 :
    m9aaa_07a_odBoxOk 2
      ⟨3577, 3705, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_240 :
    m9aaa_07a_odBoxOk 2
      ⟨3705, 3833, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_241 :
    m9aaa_07a_odBoxOk 2
      ⟨3833, 3961, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_242 :
    m9aaa_07a_odBoxOk 2
      ⟨3961, 4089, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_243 :
    m9aaa_07a_odBoxOk 2
      ⟨4089, 4217, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_244 :
    m9aaa_07a_odBoxOk 2
      ⟨4217, 4345, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_245 :
    m9aaa_07a_odBoxOk 2
      ⟨4345, 4473, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_246 :
    m9aaa_07a_odBoxOk 2
      ⟨4473, 4601, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_247 :
    m9aaa_07a_odBoxOk 2
      ⟨4601, 4729, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_248 :
    m9aaa_07a_odBoxOk 2
      ⟨4729, 4857, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_249 :
    m9aaa_07a_odBoxOk 2
      ⟨4857, 4985, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_250 :
    m9aaa_07a_odBoxOk 2
      ⟨4985, 5113, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_251 :
    m9aaa_07a_odBoxOk 2
      ⟨5113, 5241, 128, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_252 :
    m9aaa_07a_odBoxOk 2
      ⟨5241, 5497, 128, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_253 :
    m9aaa_07a_odBoxOk 2
      ⟨5497, 5753, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_254 :
    m9aaa_07a_odBoxOk 2
      ⟨11506, 11897, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_255 :
    m9aaa_07a_odBoxOk 2
      ⟨11897, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07a_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07a_pPos m9aaa_07a_pNeg m9aaa_07a_pPosCol m9aaa_07a_pNegCol
      8256 8264 21835 21860 16000 2
      48 1
      267 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07a_pPos m9aaa_07a_pNeg m9aaa_07a_pPosCol m9aaa_07a_pNegCol
      8256 8264 21835 21860 16000 2
      48 1
      3 1 (m9aaa_07a_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_59 <|
  hr
private theorem m9aaa_07a_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07a_pPos m9aaa_07a_pNeg m9aaa_07a_pPosCol m9aaa_07a_pNegCol
      8256 8264 21835 21860 16000 2
      48 1
      641 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07a_pPos m9aaa_07a_pNeg m9aaa_07a_pPosCol m9aaa_07a_pNegCol
      8256 8264 21835 21860 16000 2
      48 1
      267 64 (m9aaa_07a_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_119 <|
  hr
private theorem m9aaa_07a_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07a_pPos m9aaa_07a_pNeg m9aaa_07a_pPosCol m9aaa_07a_pNegCol
      8256 8264 21835 21860 16000 2
      48 1
      1065 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07a_pPos m9aaa_07a_pNeg m9aaa_07a_pPosCol m9aaa_07a_pNegCol
      8256 8264 21835 21860 16000 2
      48 1
      641 128 (m9aaa_07a_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_179 <|
  hr
private theorem m9aaa_07a_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07a_pPos m9aaa_07a_pNeg m9aaa_07a_pPosCol m9aaa_07a_pNegCol
      8256 8264 21835 21860 16000 2
      48 1
      3705 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07a_pPos m9aaa_07a_pNeg m9aaa_07a_pPosCol m9aaa_07a_pNegCol
      8256 8264 21835 21860 16000 2
      48 1
      1065 128 (m9aaa_07a_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_239 <|
  hr
private theorem m9aaa_07a_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07a_pPos m9aaa_07a_pNeg m9aaa_07a_pPosCol m9aaa_07a_pNegCol
      8256 8264 21835 21860 16000 2
      48 1
      3705 128 m9aaa_07a_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07a_od2_255 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aaa_07a_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07a_pPos m9aaa_07a_pNeg m9aaa_07a_pPosCol m9aaa_07a_pNegCol
      8256 8264 21835 21860 16000 2
      48 1
      3 1 m9aaa_07a_od2_boxes = true :=
  m9aaa_07a_od2_ok_s0 <|
  m9aaa_07a_od2_ok_s1 <|
  m9aaa_07a_od2_ok_s2 <|
  m9aaa_07a_od2_ok_s3 <|
  m9aaa_07a_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
