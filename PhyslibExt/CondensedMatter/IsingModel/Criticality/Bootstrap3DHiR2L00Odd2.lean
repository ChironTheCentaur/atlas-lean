/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR2L00Core

/-!
# Mixed Odd Chunk 2 for `[0.51425,0.5145]x[1.3695,1.37075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `hr2l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr2l_00_od2_0 :
    hr2l_00_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_1 :
    hr2l_00_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_2 :
    hr2l_00_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_3 :
    hr2l_00_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_4 :
    hr2l_00_odBoxOk 2
      ⟨52, 53, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_5 :
    hr2l_00_odBoxOk 2
      ⟨106, 107, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_6 :
    hr2l_00_odBoxOk 2
      ⟨107, 108, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_7 :
    hr2l_00_odBoxOk 2
      ⟨108, 109, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_8 :
    hr2l_00_odBoxOk 2
      ⟨109, 110, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_9 :
    hr2l_00_odBoxOk 2
      ⟨110, 111, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_10 :
    hr2l_00_odBoxOk 2
      ⟨111, 112, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_11 :
    hr2l_00_odBoxOk 2
      ⟨224, 225, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_12 :
    hr2l_00_odBoxOk 2
      ⟨225, 226, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_13 :
    hr2l_00_odBoxOk 2
      ⟨226, 227, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_14 :
    hr2l_00_odBoxOk 2
      ⟨227, 228, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_15 :
    hr2l_00_odBoxOk 2
      ⟨228, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_16 :
    hr2l_00_odBoxOk 2
      ⟨229, 230, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_17 :
    hr2l_00_odBoxOk 2
      ⟨230, 231, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_18 :
    hr2l_00_odBoxOk 2
      ⟨231, 232, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_19 :
    hr2l_00_odBoxOk 2
      ⟨232, 233, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_20 :
    hr2l_00_odBoxOk 2
      ⟨233, 234, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_21 :
    hr2l_00_odBoxOk 2
      ⟨234, 235, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_22 :
    hr2l_00_odBoxOk 2
      ⟨235, 236, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_23 :
    hr2l_00_odBoxOk 2
      ⟨236, 237, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_24 :
    hr2l_00_odBoxOk 2
      ⟨237, 238, 64, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_25 :
    hr2l_00_odBoxOk 2
      ⟨238, 239, 64, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_26 :
    hr2l_00_odBoxOk 2
      ⟨478, 479, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_27 :
    hr2l_00_odBoxOk 2
      ⟨479, 480, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_28 :
    hr2l_00_odBoxOk 2
      ⟨480, 481, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_29 :
    hr2l_00_odBoxOk 2
      ⟨481, 482, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_30 :
    hr2l_00_odBoxOk 2
      ⟨482, 483, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_31 :
    hr2l_00_odBoxOk 2
      ⟨483, 484, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_32 :
    hr2l_00_odBoxOk 2
      ⟨242, 243, 64, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_33 :
    hr2l_00_odBoxOk 2
      ⟨243, 244, 64, 45, 16, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_34 :
    hr2l_00_odBoxOk 2
      ⟨244, 245, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_35 :
    hr2l_00_odBoxOk 2
      ⟨245, 246, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_36 :
    hr2l_00_odBoxOk 2
      ⟨246, 247, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_37 :
    hr2l_00_odBoxOk 2
      ⟨247, 248, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_38 :
    hr2l_00_odBoxOk 2
      ⟨248, 249, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_39 :
    hr2l_00_odBoxOk 2
      ⟨249, 250, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_40 :
    hr2l_00_odBoxOk 2
      ⟨250, 251, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_41 :
    hr2l_00_odBoxOk 2
      ⟨251, 252, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_42 :
    hr2l_00_odBoxOk 2
      ⟨252, 253, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_43 :
    hr2l_00_odBoxOk 2
      ⟨253, 254, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_44 :
    hr2l_00_odBoxOk 2
      ⟨254, 255, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_45 :
    hr2l_00_odBoxOk 2
      ⟨255, 256, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_46 :
    hr2l_00_odBoxOk 2
      ⟨256, 257, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_47 :
    hr2l_00_odBoxOk 2
      ⟨257, 258, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_48 :
    hr2l_00_odBoxOk 2
      ⟨258, 259, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_49 :
    hr2l_00_odBoxOk 2
      ⟨259, 260, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_50 :
    hr2l_00_odBoxOk 2
      ⟨260, 261, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_51 :
    hr2l_00_odBoxOk 2
      ⟨261, 262, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_52 :
    hr2l_00_odBoxOk 2
      ⟨262, 263, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_53 :
    hr2l_00_odBoxOk 2
      ⟨263, 264, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_54 :
    hr2l_00_odBoxOk 2
      ⟨264, 265, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_55 :
    hr2l_00_odBoxOk 2
      ⟨265, 266, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_56 :
    hr2l_00_odBoxOk 2
      ⟨266, 267, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_57 :
    hr2l_00_odBoxOk 2
      ⟨534, 535, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_58 :
    hr2l_00_odBoxOk 2
      ⟨535, 536, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_59 :
    hr2l_00_odBoxOk 2
      ⟨536, 537, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_60 :
    hr2l_00_odBoxOk 2
      ⟨537, 538, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_61 :
    hr2l_00_odBoxOk 2
      ⟨538, 539, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_62 :
    hr2l_00_odBoxOk 2
      ⟨539, 540, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_63 :
    hr2l_00_odBoxOk 2
      ⟨540, 541, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_64 :
    hr2l_00_odBoxOk 2
      ⟨541, 542, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_65 :
    hr2l_00_odBoxOk 2
      ⟨542, 543, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_66 :
    hr2l_00_odBoxOk 2
      ⟨543, 544, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_67 :
    hr2l_00_odBoxOk 2
      ⟨544, 545, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_68 :
    hr2l_00_odBoxOk 2
      ⟨545, 546, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_69 :
    hr2l_00_odBoxOk 2
      ⟨546, 547, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_70 :
    hr2l_00_odBoxOk 2
      ⟨547, 548, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_71 :
    hr2l_00_odBoxOk 2
      ⟨548, 549, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_72 :
    hr2l_00_odBoxOk 2
      ⟨549, 550, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_73 :
    hr2l_00_odBoxOk 2
      ⟨550, 551, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_74 :
    hr2l_00_odBoxOk 2
      ⟨551, 552, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_75 :
    hr2l_00_odBoxOk 2
      ⟨552, 553, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_76 :
    hr2l_00_odBoxOk 2
      ⟨553, 554, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_77 :
    hr2l_00_odBoxOk 2
      ⟨554, 555, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_78 :
    hr2l_00_odBoxOk 2
      ⟨555, 556, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_79 :
    hr2l_00_odBoxOk 2
      ⟨556, 557, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_80 :
    hr2l_00_odBoxOk 2
      ⟨557, 558, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_81 :
    hr2l_00_odBoxOk 2
      ⟨558, 559, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_82 :
    hr2l_00_odBoxOk 2
      ⟨559, 560, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_83 :
    hr2l_00_odBoxOk 2
      ⟨560, 561, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_84 :
    hr2l_00_odBoxOk 2
      ⟨561, 563, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_85 :
    hr2l_00_odBoxOk 2
      ⟨563, 565, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_86 :
    hr2l_00_odBoxOk 2
      ⟨565, 567, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_87 :
    hr2l_00_odBoxOk 2
      ⟨567, 569, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_88 :
    hr2l_00_odBoxOk 2
      ⟨569, 571, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_89 :
    hr2l_00_odBoxOk 2
      ⟨571, 573, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_90 :
    hr2l_00_odBoxOk 2
      ⟨573, 575, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_91 :
    hr2l_00_odBoxOk 2
      ⟨575, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_92 :
    hr2l_00_odBoxOk 2
      ⟨577, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_93 :
    hr2l_00_odBoxOk 2
      ⟨579, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_94 :
    hr2l_00_odBoxOk 2
      ⟨581, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_95 :
    hr2l_00_odBoxOk 2
      ⟨583, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_96 :
    hr2l_00_odBoxOk 2
      ⟨585, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_97 :
    hr2l_00_odBoxOk 2
      ⟨587, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_98 :
    hr2l_00_odBoxOk 2
      ⟨589, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_99 :
    hr2l_00_odBoxOk 2
      ⟨591, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_100 :
    hr2l_00_odBoxOk 2
      ⟨593, 595, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_101 :
    hr2l_00_odBoxOk 2
      ⟨595, 597, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_102 :
    hr2l_00_odBoxOk 2
      ⟨597, 599, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_103 :
    hr2l_00_odBoxOk 2
      ⟨599, 601, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_104 :
    hr2l_00_odBoxOk 2
      ⟨601, 603, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_105 :
    hr2l_00_odBoxOk 2
      ⟨603, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_106 :
    hr2l_00_odBoxOk 2
      ⟨605, 607, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_107 :
    hr2l_00_odBoxOk 2
      ⟨607, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_108 :
    hr2l_00_odBoxOk 2
      ⟨609, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_109 :
    hr2l_00_odBoxOk 2
      ⟨611, 615, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_110 :
    hr2l_00_odBoxOk 2
      ⟨615, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_111 :
    hr2l_00_odBoxOk 2
      ⟨619, 623, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_112 :
    hr2l_00_odBoxOk 2
      ⟨623, 627, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_113 :
    hr2l_00_odBoxOk 2
      ⟨627, 631, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_114 :
    hr2l_00_odBoxOk 2
      ⟨631, 635, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_115 :
    hr2l_00_odBoxOk 2
      ⟨635, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_116 :
    hr2l_00_odBoxOk 2
      ⟨639, 643, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_117 :
    hr2l_00_odBoxOk 2
      ⟨643, 647, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_118 :
    hr2l_00_odBoxOk 2
      ⟨647, 651, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_119 :
    hr2l_00_odBoxOk 2
      ⟨651, 655, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_120 :
    hr2l_00_odBoxOk 2
      ⟨655, 659, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_121 :
    hr2l_00_odBoxOk 2
      ⟨659, 663, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_122 :
    hr2l_00_odBoxOk 2
      ⟨663, 667, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_123 :
    hr2l_00_odBoxOk 2
      ⟨667, 671, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_124 :
    hr2l_00_odBoxOk 2
      ⟨671, 675, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_125 :
    hr2l_00_odBoxOk 2
      ⟨675, 679, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_126 :
    hr2l_00_odBoxOk 2
      ⟨679, 683, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_127 :
    hr2l_00_odBoxOk 2
      ⟨683, 687, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_128 :
    hr2l_00_odBoxOk 2
      ⟨687, 691, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_129 :
    hr2l_00_odBoxOk 2
      ⟨691, 695, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_130 :
    hr2l_00_odBoxOk 2
      ⟨695, 699, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_131 :
    hr2l_00_odBoxOk 2
      ⟨699, 703, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_132 :
    hr2l_00_odBoxOk 2
      ⟨703, 707, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_133 :
    hr2l_00_odBoxOk 2
      ⟨707, 711, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_134 :
    hr2l_00_odBoxOk 2
      ⟨711, 715, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_135 :
    hr2l_00_odBoxOk 2
      ⟨715, 719, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_136 :
    hr2l_00_odBoxOk 2
      ⟨719, 723, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_137 :
    hr2l_00_odBoxOk 2
      ⟨723, 727, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_138 :
    hr2l_00_odBoxOk 2
      ⟨727, 731, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_139 :
    hr2l_00_odBoxOk 2
      ⟨731, 735, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_140 :
    hr2l_00_odBoxOk 2
      ⟨735, 739, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_141 :
    hr2l_00_odBoxOk 2
      ⟨739, 743, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_142 :
    hr2l_00_odBoxOk 2
      ⟨743, 747, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_143 :
    hr2l_00_odBoxOk 2
      ⟨747, 751, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_144 :
    hr2l_00_odBoxOk 2
      ⟨751, 755, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_145 :
    hr2l_00_odBoxOk 2
      ⟨755, 759, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_146 :
    hr2l_00_odBoxOk 2
      ⟨759, 763, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_147 :
    hr2l_00_odBoxOk 2
      ⟨763, 767, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_148 :
    hr2l_00_odBoxOk 2
      ⟨767, 771, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_149 :
    hr2l_00_odBoxOk 2
      ⟨771, 775, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_150 :
    hr2l_00_odBoxOk 2
      ⟨775, 779, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_151 :
    hr2l_00_odBoxOk 2
      ⟨779, 783, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_152 :
    hr2l_00_odBoxOk 2
      ⟨783, 787, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_153 :
    hr2l_00_odBoxOk 2
      ⟨787, 791, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_154 :
    hr2l_00_odBoxOk 2
      ⟨791, 795, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_155 :
    hr2l_00_odBoxOk 2
      ⟨795, 799, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_156 :
    hr2l_00_odBoxOk 2
      ⟨799, 803, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_157 :
    hr2l_00_odBoxOk 2
      ⟨803, 807, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_158 :
    hr2l_00_odBoxOk 2
      ⟨807, 811, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_159 :
    hr2l_00_odBoxOk 2
      ⟨811, 815, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_160 :
    hr2l_00_odBoxOk 2
      ⟨815, 819, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_161 :
    hr2l_00_odBoxOk 2
      ⟨819, 823, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_162 :
    hr2l_00_odBoxOk 2
      ⟨823, 827, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_163 :
    hr2l_00_odBoxOk 2
      ⟨827, 831, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_164 :
    hr2l_00_odBoxOk 2
      ⟨831, 835, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_165 :
    hr2l_00_odBoxOk 2
      ⟨835, 839, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_166 :
    hr2l_00_odBoxOk 2
      ⟨839, 843, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_167 :
    hr2l_00_odBoxOk 2
      ⟨843, 847, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_168 :
    hr2l_00_odBoxOk 2
      ⟨847, 851, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_169 :
    hr2l_00_odBoxOk 2
      ⟨851, 855, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_170 :
    hr2l_00_odBoxOk 2
      ⟨855, 859, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_171 :
    hr2l_00_odBoxOk 2
      ⟨859, 863, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_172 :
    hr2l_00_odBoxOk 2
      ⟨863, 867, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_173 :
    hr2l_00_odBoxOk 2
      ⟨867, 871, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_174 :
    hr2l_00_odBoxOk 2
      ⟨871, 875, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_175 :
    hr2l_00_odBoxOk 2
      ⟨875, 879, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_176 :
    hr2l_00_odBoxOk 2
      ⟨879, 883, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_177 :
    hr2l_00_odBoxOk 2
      ⟨883, 887, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_178 :
    hr2l_00_odBoxOk 2
      ⟨887, 891, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_179 :
    hr2l_00_odBoxOk 2
      ⟨891, 895, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_180 :
    hr2l_00_odBoxOk 2
      ⟨895, 899, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_181 :
    hr2l_00_odBoxOk 2
      ⟨899, 903, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_182 :
    hr2l_00_odBoxOk 2
      ⟨903, 907, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_183 :
    hr2l_00_odBoxOk 2
      ⟨907, 911, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_184 :
    hr2l_00_odBoxOk 2
      ⟨911, 915, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_185 :
    hr2l_00_odBoxOk 2
      ⟨915, 919, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_186 :
    hr2l_00_odBoxOk 2
      ⟨919, 923, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_187 :
    hr2l_00_odBoxOk 2
      ⟨923, 927, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_188 :
    hr2l_00_odBoxOk 2
      ⟨927, 931, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_189 :
    hr2l_00_odBoxOk 2
      ⟨931, 935, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_190 :
    hr2l_00_odBoxOk 2
      ⟨935, 939, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_191 :
    hr2l_00_odBoxOk 2
      ⟨939, 943, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_192 :
    hr2l_00_odBoxOk 2
      ⟨943, 947, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_193 :
    hr2l_00_odBoxOk 2
      ⟨947, 951, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_194 :
    hr2l_00_odBoxOk 2
      ⟨951, 955, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_195 :
    hr2l_00_odBoxOk 2
      ⟨955, 959, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_196 :
    hr2l_00_odBoxOk 2
      ⟨959, 963, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_197 :
    hr2l_00_odBoxOk 2
      ⟨963, 967, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_198 :
    hr2l_00_odBoxOk 2
      ⟨967, 971, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_199 :
    hr2l_00_odBoxOk 2
      ⟨971, 979, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_200 :
    hr2l_00_odBoxOk 2
      ⟨979, 987, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_201 :
    hr2l_00_odBoxOk 2
      ⟨987, 995, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_202 :
    hr2l_00_odBoxOk 2
      ⟨995, 1003, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_203 :
    hr2l_00_odBoxOk 2
      ⟨1003, 1011, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_204 :
    hr2l_00_odBoxOk 2
      ⟨1011, 1019, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_205 :
    hr2l_00_odBoxOk 2
      ⟨1019, 1027, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_206 :
    hr2l_00_odBoxOk 2
      ⟨1027, 1035, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_207 :
    hr2l_00_odBoxOk 2
      ⟨1035, 1043, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_208 :
    hr2l_00_odBoxOk 2
      ⟨1043, 1051, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_209 :
    hr2l_00_odBoxOk 2
      ⟨1051, 1059, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_210 :
    hr2l_00_odBoxOk 2
      ⟨1059, 1067, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_211 :
    hr2l_00_odBoxOk 2
      ⟨1067, 1075, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_212 :
    hr2l_00_odBoxOk 2
      ⟨1075, 1083, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_213 :
    hr2l_00_odBoxOk 2
      ⟨1083, 1099, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_214 :
    hr2l_00_odBoxOk 2
      ⟨1099, 1115, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_215 :
    hr2l_00_odBoxOk 2
      ⟨1115, 1131, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_216 :
    hr2l_00_odBoxOk 2
      ⟨1131, 1147, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_217 :
    hr2l_00_odBoxOk 2
      ⟨1147, 1163, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_218 :
    hr2l_00_odBoxOk 2
      ⟨1163, 1179, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_219 :
    hr2l_00_odBoxOk 2
      ⟨1179, 1195, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_220 :
    hr2l_00_odBoxOk 2
      ⟨1195, 1211, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_221 :
    hr2l_00_odBoxOk 2
      ⟨1211, 1227, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_222 :
    hr2l_00_odBoxOk 2
      ⟨1227, 1243, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_223 :
    hr2l_00_odBoxOk 2
      ⟨1243, 1259, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_224 :
    hr2l_00_odBoxOk 2
      ⟨1259, 1275, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_225 :
    hr2l_00_odBoxOk 2
      ⟨1275, 1291, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_226 :
    hr2l_00_odBoxOk 2
      ⟨1291, 1323, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_227 :
    hr2l_00_odBoxOk 2
      ⟨1323, 1355, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_228 :
    hr2l_00_odBoxOk 2
      ⟨1355, 1387, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_229 :
    hr2l_00_odBoxOk 2
      ⟨1387, 1419, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_230 :
    hr2l_00_odBoxOk 2
      ⟨1419, 1451, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_231 :
    hr2l_00_odBoxOk 2
      ⟨1451, 1483, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_232 :
    hr2l_00_odBoxOk 2
      ⟨1483, 1515, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_233 :
    hr2l_00_odBoxOk 2
      ⟨1515, 1547, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_234 :
    hr2l_00_odBoxOk 2
      ⟨1547, 1579, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_235 :
    hr2l_00_odBoxOk 2
      ⟨1579, 1611, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_236 :
    hr2l_00_odBoxOk 2
      ⟨1611, 1643, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_237 :
    hr2l_00_odBoxOk 2
      ⟨1643, 1675, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_238 :
    hr2l_00_odBoxOk 2
      ⟨1675, 1739, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_239 :
    hr2l_00_odBoxOk 2
      ⟨1739, 1803, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_240 :
    hr2l_00_odBoxOk 2
      ⟨1803, 1867, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_241 :
    hr2l_00_odBoxOk 2
      ⟨1867, 1931, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_242 :
    hr2l_00_odBoxOk 2
      ⟨1931, 1995, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_243 :
    hr2l_00_odBoxOk 2
      ⟨1995, 2059, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_244 :
    hr2l_00_odBoxOk 2
      ⟨2059, 2123, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_245 :
    hr2l_00_odBoxOk 2
      ⟨2123, 2187, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_246 :
    hr2l_00_odBoxOk 2
      ⟨2187, 2251, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_247 :
    hr2l_00_odBoxOk 2
      ⟨2251, 2315, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_248 :
    hr2l_00_odBoxOk 2
      ⟨2315, 2443, 128, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_249 :
    hr2l_00_odBoxOk 2
      ⟨2443, 2571, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_250 :
    hr2l_00_odBoxOk 2
      ⟨2571, 2699, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_251 :
    hr2l_00_odBoxOk 2
      ⟨2699, 2827, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_252 :
    hr2l_00_odBoxOk 2
      ⟨2827, 2955, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_253 :
    hr2l_00_odBoxOk 2
      ⟨2955, 3083, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_254 :
    hr2l_00_odBoxOk 2
      ⟨3083, 3211, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_255 :
    hr2l_00_odBoxOk 2
      ⟨3211, 3339, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_256 :
    hr2l_00_odBoxOk 2
      ⟨3339, 3467, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_257 :
    hr2l_00_odBoxOk 2
      ⟨3467, 3595, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_258 :
    hr2l_00_odBoxOk 2
      ⟨3595, 3851, 128, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_259 :
    hr2l_00_odBoxOk 2
      ⟨3851, 4107, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_260 :
    hr2l_00_odBoxOk 2
      ⟨4107, 4363, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_261 :
    hr2l_00_odBoxOk 2
      ⟨4363, 4619, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_262 :
    hr2l_00_odBoxOk 2
      ⟨4619, 4875, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_263 :
    hr2l_00_odBoxOk 2
      ⟨4875, 5131, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_264 :
    hr2l_00_odBoxOk 2
      ⟨5131, 5387, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_265 :
    hr2l_00_odBoxOk 2
      ⟨5387, 5643, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_266 :
    hr2l_00_odBoxOk 2
      ⟨11286, 11787, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_267 :
    hr2l_00_odBoxOk 2
      ⟨11787, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem hr2l_00_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 2
      48 1
      537 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 2
      48 1
      3 1 (hr2l_00_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_59 <|
  hr
private theorem hr2l_00_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 2
      48 1
      655 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 2
      48 1
      537 128 (hr2l_00_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_119 <|
  hr
private theorem hr2l_00_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 2
      48 1
      895 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 2
      48 1
      655 128 (hr2l_00_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_179 <|
  hr
private theorem hr2l_00_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 2
      48 1
      1803 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 2
      48 1
      895 128 (hr2l_00_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_239 <|
  hr
private theorem hr2l_00_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 2
      48 1
      1803 128 hr2l_00_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr2l_00_od2_267 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem hr2l_00_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_pPos hr2l_00_pNeg hr2l_00_pPosCol hr2l_00_pNegCol
      2057 2058 5478 5483 4000 2
      48 1
      3 1 hr2l_00_od2_boxes = true :=
  hr2l_00_od2_ok_s0 <|
  hr2l_00_od2_ok_s1 <|
  hr2l_00_od2_ok_s2 <|
  hr2l_00_od2_ok_s3 <|
  hr2l_00_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
