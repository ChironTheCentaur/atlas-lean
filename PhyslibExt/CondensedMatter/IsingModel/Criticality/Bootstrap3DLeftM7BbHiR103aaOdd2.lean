/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR103aaCore

/-!
# Mixed Odd Chunk 2 for `[0.51425,0.514625]x[1.365,1.36575]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7hr1_03aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr1_03aa_od2_0 :
    m7hr1_03aa_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_1 :
    m7hr1_03aa_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_2 :
    m7hr1_03aa_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_3 :
    m7hr1_03aa_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_4 :
    m7hr1_03aa_odBoxOk 2
      ⟨52, 53, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_5 :
    m7hr1_03aa_odBoxOk 2
      ⟨106, 107, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_6 :
    m7hr1_03aa_odBoxOk 2
      ⟨107, 108, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_7 :
    m7hr1_03aa_odBoxOk 2
      ⟨108, 109, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_8 :
    m7hr1_03aa_odBoxOk 2
      ⟨109, 110, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_9 :
    m7hr1_03aa_odBoxOk 2
      ⟨110, 111, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_10 :
    m7hr1_03aa_odBoxOk 2
      ⟨111, 112, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_11 :
    m7hr1_03aa_odBoxOk 2
      ⟨224, 225, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_12 :
    m7hr1_03aa_odBoxOk 2
      ⟨225, 226, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_13 :
    m7hr1_03aa_odBoxOk 2
      ⟨226, 227, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_14 :
    m7hr1_03aa_odBoxOk 2
      ⟨227, 228, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_15 :
    m7hr1_03aa_odBoxOk 2
      ⟨228, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_16 :
    m7hr1_03aa_odBoxOk 2
      ⟨229, 230, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_17 :
    m7hr1_03aa_odBoxOk 2
      ⟨230, 231, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_18 :
    m7hr1_03aa_odBoxOk 2
      ⟨231, 232, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_19 :
    m7hr1_03aa_odBoxOk 2
      ⟨232, 233, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_20 :
    m7hr1_03aa_odBoxOk 2
      ⟨233, 234, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_21 :
    m7hr1_03aa_odBoxOk 2
      ⟨234, 235, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_22 :
    m7hr1_03aa_odBoxOk 2
      ⟨235, 236, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_23 :
    m7hr1_03aa_odBoxOk 2
      ⟨236, 237, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_24 :
    m7hr1_03aa_odBoxOk 2
      ⟨237, 238, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_25 :
    m7hr1_03aa_odBoxOk 2
      ⟨238, 239, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_26 :
    m7hr1_03aa_odBoxOk 2
      ⟨239, 240, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_27 :
    m7hr1_03aa_odBoxOk 2
      ⟨240, 241, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_28 :
    m7hr1_03aa_odBoxOk 2
      ⟨241, 242, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_29 :
    m7hr1_03aa_odBoxOk 2
      ⟨242, 243, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_30 :
    m7hr1_03aa_odBoxOk 2
      ⟨243, 244, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_31 :
    m7hr1_03aa_odBoxOk 2
      ⟨244, 245, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_32 :
    m7hr1_03aa_odBoxOk 2
      ⟨245, 246, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_33 :
    m7hr1_03aa_odBoxOk 2
      ⟨246, 247, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_34 :
    m7hr1_03aa_odBoxOk 2
      ⟨247, 248, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_35 :
    m7hr1_03aa_odBoxOk 2
      ⟨248, 249, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_36 :
    m7hr1_03aa_odBoxOk 2
      ⟨249, 250, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_37 :
    m7hr1_03aa_odBoxOk 2
      ⟨250, 251, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_38 :
    m7hr1_03aa_odBoxOk 2
      ⟨251, 252, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_39 :
    m7hr1_03aa_odBoxOk 2
      ⟨252, 253, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_40 :
    m7hr1_03aa_odBoxOk 2
      ⟨253, 254, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_41 :
    m7hr1_03aa_odBoxOk 2
      ⟨254, 255, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_42 :
    m7hr1_03aa_odBoxOk 2
      ⟨255, 256, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_43 :
    m7hr1_03aa_odBoxOk 2
      ⟨256, 257, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_44 :
    m7hr1_03aa_odBoxOk 2
      ⟨257, 258, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_45 :
    m7hr1_03aa_odBoxOk 2
      ⟨258, 259, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_46 :
    m7hr1_03aa_odBoxOk 2
      ⟨259, 260, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_47 :
    m7hr1_03aa_odBoxOk 2
      ⟨260, 261, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_48 :
    m7hr1_03aa_odBoxOk 2
      ⟨261, 262, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_49 :
    m7hr1_03aa_odBoxOk 2
      ⟨262, 263, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_50 :
    m7hr1_03aa_odBoxOk 2
      ⟨263, 264, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_51 :
    m7hr1_03aa_odBoxOk 2
      ⟨264, 265, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_52 :
    m7hr1_03aa_odBoxOk 2
      ⟨265, 266, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_53 :
    m7hr1_03aa_odBoxOk 2
      ⟨266, 267, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_54 :
    m7hr1_03aa_odBoxOk 2
      ⟨534, 535, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_55 :
    m7hr1_03aa_odBoxOk 2
      ⟨535, 536, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_56 :
    m7hr1_03aa_odBoxOk 2
      ⟨536, 537, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_57 :
    m7hr1_03aa_odBoxOk 2
      ⟨537, 538, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_58 :
    m7hr1_03aa_odBoxOk 2
      ⟨538, 539, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_59 :
    m7hr1_03aa_odBoxOk 2
      ⟨539, 540, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_60 :
    m7hr1_03aa_odBoxOk 2
      ⟨540, 541, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_61 :
    m7hr1_03aa_odBoxOk 2
      ⟨541, 542, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_62 :
    m7hr1_03aa_odBoxOk 2
      ⟨542, 543, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_63 :
    m7hr1_03aa_odBoxOk 2
      ⟨543, 544, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_64 :
    m7hr1_03aa_odBoxOk 2
      ⟨544, 545, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_65 :
    m7hr1_03aa_odBoxOk 2
      ⟨545, 546, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_66 :
    m7hr1_03aa_odBoxOk 2
      ⟨546, 547, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_67 :
    m7hr1_03aa_odBoxOk 2
      ⟨547, 548, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_68 :
    m7hr1_03aa_odBoxOk 2
      ⟨548, 549, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_69 :
    m7hr1_03aa_odBoxOk 2
      ⟨549, 550, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_70 :
    m7hr1_03aa_odBoxOk 2
      ⟨550, 551, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_71 :
    m7hr1_03aa_odBoxOk 2
      ⟨551, 552, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_72 :
    m7hr1_03aa_odBoxOk 2
      ⟨552, 553, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_73 :
    m7hr1_03aa_odBoxOk 2
      ⟨553, 554, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_74 :
    m7hr1_03aa_odBoxOk 2
      ⟨554, 555, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_75 :
    m7hr1_03aa_odBoxOk 2
      ⟨555, 556, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_76 :
    m7hr1_03aa_odBoxOk 2
      ⟨556, 557, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_77 :
    m7hr1_03aa_odBoxOk 2
      ⟨557, 558, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_78 :
    m7hr1_03aa_odBoxOk 2
      ⟨558, 559, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_79 :
    m7hr1_03aa_odBoxOk 2
      ⟨559, 560, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_80 :
    m7hr1_03aa_odBoxOk 2
      ⟨560, 561, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_81 :
    m7hr1_03aa_odBoxOk 2
      ⟨561, 562, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_82 :
    m7hr1_03aa_odBoxOk 2
      ⟨562, 563, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_83 :
    m7hr1_03aa_odBoxOk 2
      ⟨563, 564, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_84 :
    m7hr1_03aa_odBoxOk 2
      ⟨564, 565, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_85 :
    m7hr1_03aa_odBoxOk 2
      ⟨565, 567, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_86 :
    m7hr1_03aa_odBoxOk 2
      ⟨567, 569, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_87 :
    m7hr1_03aa_odBoxOk 2
      ⟨569, 571, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_88 :
    m7hr1_03aa_odBoxOk 2
      ⟨571, 573, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_89 :
    m7hr1_03aa_odBoxOk 2
      ⟨573, 575, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_90 :
    m7hr1_03aa_odBoxOk 2
      ⟨575, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_91 :
    m7hr1_03aa_odBoxOk 2
      ⟨577, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_92 :
    m7hr1_03aa_odBoxOk 2
      ⟨579, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_93 :
    m7hr1_03aa_odBoxOk 2
      ⟨581, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_94 :
    m7hr1_03aa_odBoxOk 2
      ⟨583, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_95 :
    m7hr1_03aa_odBoxOk 2
      ⟨585, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_96 :
    m7hr1_03aa_odBoxOk 2
      ⟨587, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_97 :
    m7hr1_03aa_odBoxOk 2
      ⟨589, 591, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_98 :
    m7hr1_03aa_odBoxOk 2
      ⟨591, 593, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_99 :
    m7hr1_03aa_odBoxOk 2
      ⟨593, 595, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_100 :
    m7hr1_03aa_odBoxOk 2
      ⟨595, 597, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_101 :
    m7hr1_03aa_odBoxOk 2
      ⟨597, 599, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_102 :
    m7hr1_03aa_odBoxOk 2
      ⟨599, 601, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_103 :
    m7hr1_03aa_odBoxOk 2
      ⟨601, 603, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_104 :
    m7hr1_03aa_odBoxOk 2
      ⟨603, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_105 :
    m7hr1_03aa_odBoxOk 2
      ⟨605, 607, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_106 :
    m7hr1_03aa_odBoxOk 2
      ⟨607, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_107 :
    m7hr1_03aa_odBoxOk 2
      ⟨611, 615, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_108 :
    m7hr1_03aa_odBoxOk 2
      ⟨615, 619, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_109 :
    m7hr1_03aa_odBoxOk 2
      ⟨619, 623, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_110 :
    m7hr1_03aa_odBoxOk 2
      ⟨623, 627, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_111 :
    m7hr1_03aa_odBoxOk 2
      ⟨627, 631, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_112 :
    m7hr1_03aa_odBoxOk 2
      ⟨631, 635, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_113 :
    m7hr1_03aa_odBoxOk 2
      ⟨635, 639, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_114 :
    m7hr1_03aa_odBoxOk 2
      ⟨639, 643, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_115 :
    m7hr1_03aa_odBoxOk 2
      ⟨643, 647, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_116 :
    m7hr1_03aa_odBoxOk 2
      ⟨647, 651, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_117 :
    m7hr1_03aa_odBoxOk 2
      ⟨651, 655, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_118 :
    m7hr1_03aa_odBoxOk 2
      ⟨655, 659, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_119 :
    m7hr1_03aa_odBoxOk 2
      ⟨659, 663, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_120 :
    m7hr1_03aa_odBoxOk 2
      ⟨663, 667, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_121 :
    m7hr1_03aa_odBoxOk 2
      ⟨667, 671, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_122 :
    m7hr1_03aa_odBoxOk 2
      ⟨671, 675, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_123 :
    m7hr1_03aa_odBoxOk 2
      ⟨675, 679, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_124 :
    m7hr1_03aa_odBoxOk 2
      ⟨679, 683, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_125 :
    m7hr1_03aa_odBoxOk 2
      ⟨683, 687, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_126 :
    m7hr1_03aa_odBoxOk 2
      ⟨687, 691, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_127 :
    m7hr1_03aa_odBoxOk 2
      ⟨691, 695, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_128 :
    m7hr1_03aa_odBoxOk 2
      ⟨695, 699, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_129 :
    m7hr1_03aa_odBoxOk 2
      ⟨699, 703, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_130 :
    m7hr1_03aa_odBoxOk 2
      ⟨703, 707, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_131 :
    m7hr1_03aa_odBoxOk 2
      ⟨707, 711, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_132 :
    m7hr1_03aa_odBoxOk 2
      ⟨711, 715, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_133 :
    m7hr1_03aa_odBoxOk 2
      ⟨715, 719, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_134 :
    m7hr1_03aa_odBoxOk 2
      ⟨719, 723, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_135 :
    m7hr1_03aa_odBoxOk 2
      ⟨723, 727, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_136 :
    m7hr1_03aa_odBoxOk 2
      ⟨727, 731, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_137 :
    m7hr1_03aa_odBoxOk 2
      ⟨731, 735, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_138 :
    m7hr1_03aa_odBoxOk 2
      ⟨735, 739, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_139 :
    m7hr1_03aa_odBoxOk 2
      ⟨739, 743, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_140 :
    m7hr1_03aa_odBoxOk 2
      ⟨743, 747, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_141 :
    m7hr1_03aa_odBoxOk 2
      ⟨747, 751, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_142 :
    m7hr1_03aa_odBoxOk 2
      ⟨751, 755, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_143 :
    m7hr1_03aa_odBoxOk 2
      ⟨755, 759, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_144 :
    m7hr1_03aa_odBoxOk 2
      ⟨759, 763, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_145 :
    m7hr1_03aa_odBoxOk 2
      ⟨763, 767, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_146 :
    m7hr1_03aa_odBoxOk 2
      ⟨767, 771, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_147 :
    m7hr1_03aa_odBoxOk 2
      ⟨771, 775, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_148 :
    m7hr1_03aa_odBoxOk 2
      ⟨775, 779, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_149 :
    m7hr1_03aa_odBoxOk 2
      ⟨779, 783, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_150 :
    m7hr1_03aa_odBoxOk 2
      ⟨783, 787, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_151 :
    m7hr1_03aa_odBoxOk 2
      ⟨787, 791, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_152 :
    m7hr1_03aa_odBoxOk 2
      ⟨791, 795, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_153 :
    m7hr1_03aa_odBoxOk 2
      ⟨795, 799, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_154 :
    m7hr1_03aa_odBoxOk 2
      ⟨799, 803, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_155 :
    m7hr1_03aa_odBoxOk 2
      ⟨803, 807, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_156 :
    m7hr1_03aa_odBoxOk 2
      ⟨807, 811, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_157 :
    m7hr1_03aa_odBoxOk 2
      ⟨811, 815, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_158 :
    m7hr1_03aa_odBoxOk 2
      ⟨815, 819, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_159 :
    m7hr1_03aa_odBoxOk 2
      ⟨819, 823, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_160 :
    m7hr1_03aa_odBoxOk 2
      ⟨823, 827, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_161 :
    m7hr1_03aa_odBoxOk 2
      ⟨827, 831, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_162 :
    m7hr1_03aa_odBoxOk 2
      ⟨831, 835, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_163 :
    m7hr1_03aa_odBoxOk 2
      ⟨835, 839, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_164 :
    m7hr1_03aa_odBoxOk 2
      ⟨839, 843, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_165 :
    m7hr1_03aa_odBoxOk 2
      ⟨843, 847, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_166 :
    m7hr1_03aa_odBoxOk 2
      ⟨847, 851, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_167 :
    m7hr1_03aa_odBoxOk 2
      ⟨851, 855, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_168 :
    m7hr1_03aa_odBoxOk 2
      ⟨855, 859, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_169 :
    m7hr1_03aa_odBoxOk 2
      ⟨859, 863, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_170 :
    m7hr1_03aa_odBoxOk 2
      ⟨863, 867, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_171 :
    m7hr1_03aa_odBoxOk 2
      ⟨867, 871, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_172 :
    m7hr1_03aa_odBoxOk 2
      ⟨871, 875, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_173 :
    m7hr1_03aa_odBoxOk 2
      ⟨875, 879, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_174 :
    m7hr1_03aa_odBoxOk 2
      ⟨879, 883, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_175 :
    m7hr1_03aa_odBoxOk 2
      ⟨883, 887, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_176 :
    m7hr1_03aa_odBoxOk 2
      ⟨887, 891, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_177 :
    m7hr1_03aa_odBoxOk 2
      ⟨891, 895, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_178 :
    m7hr1_03aa_odBoxOk 2
      ⟨895, 899, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_179 :
    m7hr1_03aa_odBoxOk 2
      ⟨899, 903, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_180 :
    m7hr1_03aa_odBoxOk 2
      ⟨903, 907, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_181 :
    m7hr1_03aa_odBoxOk 2
      ⟨907, 911, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_182 :
    m7hr1_03aa_odBoxOk 2
      ⟨911, 915, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_183 :
    m7hr1_03aa_odBoxOk 2
      ⟨915, 919, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_184 :
    m7hr1_03aa_odBoxOk 2
      ⟨919, 923, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_185 :
    m7hr1_03aa_odBoxOk 2
      ⟨923, 927, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_186 :
    m7hr1_03aa_odBoxOk 2
      ⟨927, 931, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_187 :
    m7hr1_03aa_odBoxOk 2
      ⟨931, 935, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_188 :
    m7hr1_03aa_odBoxOk 2
      ⟨935, 939, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_189 :
    m7hr1_03aa_odBoxOk 2
      ⟨939, 943, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_190 :
    m7hr1_03aa_odBoxOk 2
      ⟨943, 951, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_191 :
    m7hr1_03aa_odBoxOk 2
      ⟨951, 959, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_192 :
    m7hr1_03aa_odBoxOk 2
      ⟨959, 967, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_193 :
    m7hr1_03aa_odBoxOk 2
      ⟨967, 975, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_194 :
    m7hr1_03aa_odBoxOk 2
      ⟨975, 983, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_195 :
    m7hr1_03aa_odBoxOk 2
      ⟨983, 991, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_196 :
    m7hr1_03aa_odBoxOk 2
      ⟨991, 999, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_197 :
    m7hr1_03aa_odBoxOk 2
      ⟨999, 1007, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_198 :
    m7hr1_03aa_odBoxOk 2
      ⟨1007, 1015, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_199 :
    m7hr1_03aa_odBoxOk 2
      ⟨1015, 1023, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_200 :
    m7hr1_03aa_odBoxOk 2
      ⟨1023, 1031, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_201 :
    m7hr1_03aa_odBoxOk 2
      ⟨1031, 1039, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_202 :
    m7hr1_03aa_odBoxOk 2
      ⟨1039, 1047, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_203 :
    m7hr1_03aa_odBoxOk 2
      ⟨1047, 1055, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_204 :
    m7hr1_03aa_odBoxOk 2
      ⟨1055, 1071, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_205 :
    m7hr1_03aa_odBoxOk 2
      ⟨1071, 1087, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_206 :
    m7hr1_03aa_odBoxOk 2
      ⟨1087, 1103, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_207 :
    m7hr1_03aa_odBoxOk 2
      ⟨1103, 1119, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_208 :
    m7hr1_03aa_odBoxOk 2
      ⟨1119, 1135, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_209 :
    m7hr1_03aa_odBoxOk 2
      ⟨1135, 1151, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_210 :
    m7hr1_03aa_odBoxOk 2
      ⟨1151, 1167, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_211 :
    m7hr1_03aa_odBoxOk 2
      ⟨1167, 1183, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_212 :
    m7hr1_03aa_odBoxOk 2
      ⟨1183, 1199, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_213 :
    m7hr1_03aa_odBoxOk 2
      ⟨1199, 1215, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_214 :
    m7hr1_03aa_odBoxOk 2
      ⟨1215, 1231, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_215 :
    m7hr1_03aa_odBoxOk 2
      ⟨1231, 1247, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_216 :
    m7hr1_03aa_odBoxOk 2
      ⟨1247, 1263, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_217 :
    m7hr1_03aa_odBoxOk 2
      ⟨1263, 1295, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_218 :
    m7hr1_03aa_odBoxOk 2
      ⟨1295, 1327, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_219 :
    m7hr1_03aa_odBoxOk 2
      ⟨1327, 1359, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_220 :
    m7hr1_03aa_odBoxOk 2
      ⟨1359, 1391, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_221 :
    m7hr1_03aa_odBoxOk 2
      ⟨1391, 1423, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_222 :
    m7hr1_03aa_odBoxOk 2
      ⟨1423, 1455, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_223 :
    m7hr1_03aa_odBoxOk 2
      ⟨1455, 1487, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_224 :
    m7hr1_03aa_odBoxOk 2
      ⟨1487, 1519, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_225 :
    m7hr1_03aa_odBoxOk 2
      ⟨1519, 1551, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_226 :
    m7hr1_03aa_odBoxOk 2
      ⟨1551, 1583, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_227 :
    m7hr1_03aa_odBoxOk 2
      ⟨1583, 1615, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_228 :
    m7hr1_03aa_odBoxOk 2
      ⟨1615, 1647, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_229 :
    m7hr1_03aa_odBoxOk 2
      ⟨1647, 1711, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_230 :
    m7hr1_03aa_odBoxOk 2
      ⟨1711, 1775, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_231 :
    m7hr1_03aa_odBoxOk 2
      ⟨1775, 1839, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_232 :
    m7hr1_03aa_odBoxOk 2
      ⟨1839, 1903, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_233 :
    m7hr1_03aa_odBoxOk 2
      ⟨1903, 1967, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_234 :
    m7hr1_03aa_odBoxOk 2
      ⟨1967, 2031, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_235 :
    m7hr1_03aa_odBoxOk 2
      ⟨2031, 2095, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_236 :
    m7hr1_03aa_odBoxOk 2
      ⟨2095, 2159, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_237 :
    m7hr1_03aa_odBoxOk 2
      ⟨2159, 2223, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_238 :
    m7hr1_03aa_odBoxOk 2
      ⟨2223, 2287, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_239 :
    m7hr1_03aa_odBoxOk 2
      ⟨2287, 2351, 128, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_240 :
    m7hr1_03aa_odBoxOk 2
      ⟨2351, 2479, 128, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_241 :
    m7hr1_03aa_odBoxOk 2
      ⟨2479, 2607, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_242 :
    m7hr1_03aa_odBoxOk 2
      ⟨2607, 2735, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_243 :
    m7hr1_03aa_odBoxOk 2
      ⟨2735, 2863, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_244 :
    m7hr1_03aa_odBoxOk 2
      ⟨2863, 2991, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_245 :
    m7hr1_03aa_odBoxOk 2
      ⟨2991, 3119, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_246 :
    m7hr1_03aa_odBoxOk 2
      ⟨3119, 3247, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_247 :
    m7hr1_03aa_odBoxOk 2
      ⟨3247, 3375, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_248 :
    m7hr1_03aa_odBoxOk 2
      ⟨3375, 3503, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_249 :
    m7hr1_03aa_odBoxOk 2
      ⟨3503, 3631, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_250 :
    m7hr1_03aa_odBoxOk 2
      ⟨3631, 3887, 128, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_251 :
    m7hr1_03aa_odBoxOk 2
      ⟨3887, 4143, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_252 :
    m7hr1_03aa_odBoxOk 2
      ⟨4143, 4399, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_253 :
    m7hr1_03aa_odBoxOk 2
      ⟨4399, 4655, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_254 :
    m7hr1_03aa_odBoxOk 2
      ⟨4655, 4911, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_255 :
    m7hr1_03aa_odBoxOk 2
      ⟨4911, 5167, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_256 :
    m7hr1_03aa_odBoxOk 2
      ⟨5167, 5423, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_257 :
    m7hr1_03aa_odBoxOk 2
      ⟨5423, 5679, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_258 :
    m7hr1_03aa_odBoxOk 2
      ⟨5679, 6144, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr1_03aa_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aa_pPos m7hr1_03aa_pNeg m7hr1_03aa_pPosCol m7hr1_03aa_pNegCol
      4114 4117 10920 10926 8000 2
      48 1
      540 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aa_pPos m7hr1_03aa_pNeg m7hr1_03aa_pPosCol m7hr1_03aa_pNegCol
      4114 4117 10920 10926 8000 2
      48 1
      3 1 (m7hr1_03aa_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_59 <|
  hr
private theorem m7hr1_03aa_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aa_pPos m7hr1_03aa_pNeg m7hr1_03aa_pPosCol m7hr1_03aa_pNegCol
      4114 4117 10920 10926 8000 2
      48 1
      663 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aa_pPos m7hr1_03aa_pNeg m7hr1_03aa_pPosCol m7hr1_03aa_pNegCol
      4114 4117 10920 10926 8000 2
      48 1
      540 128 (m7hr1_03aa_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_119 <|
  hr
private theorem m7hr1_03aa_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aa_pPos m7hr1_03aa_pNeg m7hr1_03aa_pPosCol m7hr1_03aa_pNegCol
      4114 4117 10920 10926 8000 2
      48 1
      903 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aa_pPos m7hr1_03aa_pNeg m7hr1_03aa_pPosCol m7hr1_03aa_pNegCol
      4114 4117 10920 10926 8000 2
      48 1
      663 128 (m7hr1_03aa_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_179 <|
  hr
private theorem m7hr1_03aa_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aa_pPos m7hr1_03aa_pNeg m7hr1_03aa_pPosCol m7hr1_03aa_pNegCol
      4114 4117 10920 10926 8000 2
      48 1
      2351 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aa_pPos m7hr1_03aa_pNeg m7hr1_03aa_pPosCol m7hr1_03aa_pNegCol
      4114 4117 10920 10926 8000 2
      48 1
      903 128 (m7hr1_03aa_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_239 <|
  hr
private theorem m7hr1_03aa_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aa_pPos m7hr1_03aa_pNeg m7hr1_03aa_pPosCol m7hr1_03aa_pNegCol
      4114 4117 10920 10926 8000 2
      48 1
      2351 128 m7hr1_03aa_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr1_03aa_od2_258 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hr1_03aa_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr1_03aa_pPos m7hr1_03aa_pNeg m7hr1_03aa_pPosCol m7hr1_03aa_pNegCol
      4114 4117 10920 10926 8000 2
      48 1
      3 1 m7hr1_03aa_od2_boxes = true :=
  m7hr1_03aa_od2_ok_s0 <|
  m7hr1_03aa_od2_ok_s1 <|
  m7hr1_03aa_od2_ok_s2 <|
  m7hr1_03aa_od2_ok_s3 <|
  m7hr1_03aa_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
