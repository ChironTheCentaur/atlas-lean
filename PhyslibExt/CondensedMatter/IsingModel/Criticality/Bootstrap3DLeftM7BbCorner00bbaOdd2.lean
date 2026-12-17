/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00bbaCore

/-!
# Mixed Odd Chunk 2 for `[0.51425,0.515]x[1.355625,1.356562]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m7bbco_00bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbco_00bba_od2_0 :
    m7bbco_00bba_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_1 :
    m7bbco_00bba_odBoxOk 2
      ⟨49, 50, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_2 :
    m7bbco_00bba_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_3 :
    m7bbco_00bba_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_4 :
    m7bbco_00bba_odBoxOk 2
      ⟨52, 53, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_5 :
    m7bbco_00bba_odBoxOk 2
      ⟨53, 54, 16, 45, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_6 :
    m7bbco_00bba_odBoxOk 2
      ⟨108, 109, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_7 :
    m7bbco_00bba_odBoxOk 2
      ⟨109, 110, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_8 :
    m7bbco_00bba_odBoxOk 2
      ⟨110, 111, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_9 :
    m7bbco_00bba_odBoxOk 2
      ⟨111, 112, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_10 :
    m7bbco_00bba_odBoxOk 2
      ⟨224, 225, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_11 :
    m7bbco_00bba_odBoxOk 2
      ⟨225, 226, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_12 :
    m7bbco_00bba_odBoxOk 2
      ⟨226, 227, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_13 :
    m7bbco_00bba_odBoxOk 2
      ⟨227, 228, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_14 :
    m7bbco_00bba_odBoxOk 2
      ⟨228, 229, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_15 :
    m7bbco_00bba_odBoxOk 2
      ⟨229, 230, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_16 :
    m7bbco_00bba_odBoxOk 2
      ⟨230, 231, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_17 :
    m7bbco_00bba_odBoxOk 2
      ⟨231, 232, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_18 :
    m7bbco_00bba_odBoxOk 2
      ⟨232, 233, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_19 :
    m7bbco_00bba_odBoxOk 2
      ⟨233, 234, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_20 :
    m7bbco_00bba_odBoxOk 2
      ⟨234, 235, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_21 :
    m7bbco_00bba_odBoxOk 2
      ⟨235, 236, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_22 :
    m7bbco_00bba_odBoxOk 2
      ⟨236, 237, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_23 :
    m7bbco_00bba_odBoxOk 2
      ⟨237, 238, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_24 :
    m7bbco_00bba_odBoxOk 2
      ⟨238, 239, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_25 :
    m7bbco_00bba_odBoxOk 2
      ⟨239, 240, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_26 :
    m7bbco_00bba_odBoxOk 2
      ⟨240, 241, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_27 :
    m7bbco_00bba_odBoxOk 2
      ⟨241, 242, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_28 :
    m7bbco_00bba_odBoxOk 2
      ⟨242, 243, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_29 :
    m7bbco_00bba_odBoxOk 2
      ⟨243, 244, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_30 :
    m7bbco_00bba_odBoxOk 2
      ⟨244, 245, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_31 :
    m7bbco_00bba_odBoxOk 2
      ⟨245, 246, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_32 :
    m7bbco_00bba_odBoxOk 2
      ⟨246, 247, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_33 :
    m7bbco_00bba_odBoxOk 2
      ⟨247, 248, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_34 :
    m7bbco_00bba_odBoxOk 2
      ⟨248, 249, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_35 :
    m7bbco_00bba_odBoxOk 2
      ⟨249, 250, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_36 :
    m7bbco_00bba_odBoxOk 2
      ⟨250, 251, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_37 :
    m7bbco_00bba_odBoxOk 2
      ⟨251, 252, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_38 :
    m7bbco_00bba_odBoxOk 2
      ⟨252, 253, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_39 :
    m7bbco_00bba_odBoxOk 2
      ⟨253, 254, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_40 :
    m7bbco_00bba_odBoxOk 2
      ⟨254, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_41 :
    m7bbco_00bba_odBoxOk 2
      ⟨255, 256, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_42 :
    m7bbco_00bba_odBoxOk 2
      ⟨256, 257, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_43 :
    m7bbco_00bba_odBoxOk 2
      ⟨257, 258, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_44 :
    m7bbco_00bba_odBoxOk 2
      ⟨258, 259, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_45 :
    m7bbco_00bba_odBoxOk 2
      ⟨259, 260, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_46 :
    m7bbco_00bba_odBoxOk 2
      ⟨260, 261, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_47 :
    m7bbco_00bba_odBoxOk 2
      ⟨261, 262, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_48 :
    m7bbco_00bba_odBoxOk 2
      ⟨262, 263, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_49 :
    m7bbco_00bba_odBoxOk 2
      ⟨263, 264, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_50 :
    m7bbco_00bba_odBoxOk 2
      ⟨264, 265, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_51 :
    m7bbco_00bba_odBoxOk 2
      ⟨265, 266, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_52 :
    m7bbco_00bba_odBoxOk 2
      ⟨532, 533, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_53 :
    m7bbco_00bba_odBoxOk 2
      ⟨533, 534, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_54 :
    m7bbco_00bba_odBoxOk 2
      ⟨534, 535, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_55 :
    m7bbco_00bba_odBoxOk 2
      ⟨535, 536, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_56 :
    m7bbco_00bba_odBoxOk 2
      ⟨536, 537, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_57 :
    m7bbco_00bba_odBoxOk 2
      ⟨537, 538, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_58 :
    m7bbco_00bba_odBoxOk 2
      ⟨538, 539, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_59 :
    m7bbco_00bba_odBoxOk 2
      ⟨539, 540, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_60 :
    m7bbco_00bba_odBoxOk 2
      ⟨540, 541, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_61 :
    m7bbco_00bba_odBoxOk 2
      ⟨541, 542, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_62 :
    m7bbco_00bba_odBoxOk 2
      ⟨542, 543, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_63 :
    m7bbco_00bba_odBoxOk 2
      ⟨543, 544, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_64 :
    m7bbco_00bba_odBoxOk 2
      ⟨544, 545, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_65 :
    m7bbco_00bba_odBoxOk 2
      ⟨545, 546, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_66 :
    m7bbco_00bba_odBoxOk 2
      ⟨546, 547, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_67 :
    m7bbco_00bba_odBoxOk 2
      ⟨547, 548, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_68 :
    m7bbco_00bba_odBoxOk 2
      ⟨548, 549, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_69 :
    m7bbco_00bba_odBoxOk 2
      ⟨549, 550, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_70 :
    m7bbco_00bba_odBoxOk 2
      ⟨550, 551, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_71 :
    m7bbco_00bba_odBoxOk 2
      ⟨551, 552, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_72 :
    m7bbco_00bba_odBoxOk 2
      ⟨552, 553, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_73 :
    m7bbco_00bba_odBoxOk 2
      ⟨553, 554, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_74 :
    m7bbco_00bba_odBoxOk 2
      ⟨554, 555, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_75 :
    m7bbco_00bba_odBoxOk 2
      ⟨555, 556, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_76 :
    m7bbco_00bba_odBoxOk 2
      ⟨556, 557, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_77 :
    m7bbco_00bba_odBoxOk 2
      ⟨557, 558, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_78 :
    m7bbco_00bba_odBoxOk 2
      ⟨558, 559, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_79 :
    m7bbco_00bba_odBoxOk 2
      ⟨559, 560, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_80 :
    m7bbco_00bba_odBoxOk 2
      ⟨560, 561, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_81 :
    m7bbco_00bba_odBoxOk 2
      ⟨561, 562, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_82 :
    m7bbco_00bba_odBoxOk 2
      ⟨562, 563, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_83 :
    m7bbco_00bba_odBoxOk 2
      ⟨563, 564, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_84 :
    m7bbco_00bba_odBoxOk 2
      ⟨564, 565, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_85 :
    m7bbco_00bba_odBoxOk 2
      ⟨565, 567, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_86 :
    m7bbco_00bba_odBoxOk 2
      ⟨567, 569, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_87 :
    m7bbco_00bba_odBoxOk 2
      ⟨569, 571, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_88 :
    m7bbco_00bba_odBoxOk 2
      ⟨571, 573, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_89 :
    m7bbco_00bba_odBoxOk 2
      ⟨573, 575, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_90 :
    m7bbco_00bba_odBoxOk 2
      ⟨575, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_91 :
    m7bbco_00bba_odBoxOk 2
      ⟨577, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_92 :
    m7bbco_00bba_odBoxOk 2
      ⟨579, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_93 :
    m7bbco_00bba_odBoxOk 2
      ⟨581, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_94 :
    m7bbco_00bba_odBoxOk 2
      ⟨583, 585, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_95 :
    m7bbco_00bba_odBoxOk 2
      ⟨585, 587, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_96 :
    m7bbco_00bba_odBoxOk 2
      ⟨587, 589, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_97 :
    m7bbco_00bba_odBoxOk 2
      ⟨589, 591, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_98 :
    m7bbco_00bba_odBoxOk 2
      ⟨591, 593, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_99 :
    m7bbco_00bba_odBoxOk 2
      ⟨593, 595, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_100 :
    m7bbco_00bba_odBoxOk 2
      ⟨595, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_101 :
    m7bbco_00bba_odBoxOk 2
      ⟨599, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_102 :
    m7bbco_00bba_odBoxOk 2
      ⟨603, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_103 :
    m7bbco_00bba_odBoxOk 2
      ⟨607, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_104 :
    m7bbco_00bba_odBoxOk 2
      ⟨611, 615, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_105 :
    m7bbco_00bba_odBoxOk 2
      ⟨615, 619, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_106 :
    m7bbco_00bba_odBoxOk 2
      ⟨619, 623, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_107 :
    m7bbco_00bba_odBoxOk 2
      ⟨623, 627, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_108 :
    m7bbco_00bba_odBoxOk 2
      ⟨627, 631, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_109 :
    m7bbco_00bba_odBoxOk 2
      ⟨631, 635, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_110 :
    m7bbco_00bba_odBoxOk 2
      ⟨635, 639, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_111 :
    m7bbco_00bba_odBoxOk 2
      ⟨639, 643, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_112 :
    m7bbco_00bba_odBoxOk 2
      ⟨643, 647, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_113 :
    m7bbco_00bba_odBoxOk 2
      ⟨647, 651, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_114 :
    m7bbco_00bba_odBoxOk 2
      ⟨651, 655, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_115 :
    m7bbco_00bba_odBoxOk 2
      ⟨655, 659, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_116 :
    m7bbco_00bba_odBoxOk 2
      ⟨659, 663, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_117 :
    m7bbco_00bba_odBoxOk 2
      ⟨663, 667, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_118 :
    m7bbco_00bba_odBoxOk 2
      ⟨667, 671, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_119 :
    m7bbco_00bba_odBoxOk 2
      ⟨671, 675, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_120 :
    m7bbco_00bba_odBoxOk 2
      ⟨675, 679, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_121 :
    m7bbco_00bba_odBoxOk 2
      ⟨679, 687, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_122 :
    m7bbco_00bba_odBoxOk 2
      ⟨687, 695, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_123 :
    m7bbco_00bba_odBoxOk 2
      ⟨695, 703, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_124 :
    m7bbco_00bba_odBoxOk 2
      ⟨703, 711, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_125 :
    m7bbco_00bba_odBoxOk 2
      ⟨711, 719, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_126 :
    m7bbco_00bba_odBoxOk 2
      ⟨719, 727, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_127 :
    m7bbco_00bba_odBoxOk 2
      ⟨727, 735, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_128 :
    m7bbco_00bba_odBoxOk 2
      ⟨735, 743, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_129 :
    m7bbco_00bba_odBoxOk 2
      ⟨743, 751, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_130 :
    m7bbco_00bba_odBoxOk 2
      ⟨751, 759, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_131 :
    m7bbco_00bba_odBoxOk 2
      ⟨759, 767, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_132 :
    m7bbco_00bba_odBoxOk 2
      ⟨767, 775, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_133 :
    m7bbco_00bba_odBoxOk 2
      ⟨775, 783, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_134 :
    m7bbco_00bba_odBoxOk 2
      ⟨783, 791, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_135 :
    m7bbco_00bba_odBoxOk 2
      ⟨791, 799, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_136 :
    m7bbco_00bba_odBoxOk 2
      ⟨799, 807, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_137 :
    m7bbco_00bba_odBoxOk 2
      ⟨807, 815, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_138 :
    m7bbco_00bba_odBoxOk 2
      ⟨815, 823, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_139 :
    m7bbco_00bba_odBoxOk 2
      ⟨823, 831, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_140 :
    m7bbco_00bba_odBoxOk 2
      ⟨831, 839, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_141 :
    m7bbco_00bba_odBoxOk 2
      ⟨839, 847, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_142 :
    m7bbco_00bba_odBoxOk 2
      ⟨847, 855, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_143 :
    m7bbco_00bba_odBoxOk 2
      ⟨855, 863, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_144 :
    m7bbco_00bba_odBoxOk 2
      ⟨863, 871, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_145 :
    m7bbco_00bba_odBoxOk 2
      ⟨871, 879, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_146 :
    m7bbco_00bba_odBoxOk 2
      ⟨879, 887, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_147 :
    m7bbco_00bba_odBoxOk 2
      ⟨887, 895, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_148 :
    m7bbco_00bba_odBoxOk 2
      ⟨895, 903, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_149 :
    m7bbco_00bba_odBoxOk 2
      ⟨903, 911, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_150 :
    m7bbco_00bba_odBoxOk 2
      ⟨911, 919, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_151 :
    m7bbco_00bba_odBoxOk 2
      ⟨919, 927, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_152 :
    m7bbco_00bba_odBoxOk 2
      ⟨927, 935, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_153 :
    m7bbco_00bba_odBoxOk 2
      ⟨935, 943, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_154 :
    m7bbco_00bba_odBoxOk 2
      ⟨943, 951, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_155 :
    m7bbco_00bba_odBoxOk 2
      ⟨951, 959, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_156 :
    m7bbco_00bba_odBoxOk 2
      ⟨959, 967, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_157 :
    m7bbco_00bba_odBoxOk 2
      ⟨967, 975, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_158 :
    m7bbco_00bba_odBoxOk 2
      ⟨975, 983, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_159 :
    m7bbco_00bba_odBoxOk 2
      ⟨983, 991, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_160 :
    m7bbco_00bba_odBoxOk 2
      ⟨991, 999, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_161 :
    m7bbco_00bba_odBoxOk 2
      ⟨999, 1007, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_162 :
    m7bbco_00bba_odBoxOk 2
      ⟨1007, 1015, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_163 :
    m7bbco_00bba_odBoxOk 2
      ⟨1015, 1023, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_164 :
    m7bbco_00bba_odBoxOk 2
      ⟨1023, 1031, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_165 :
    m7bbco_00bba_odBoxOk 2
      ⟨1031, 1047, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_166 :
    m7bbco_00bba_odBoxOk 2
      ⟨1047, 1063, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_167 :
    m7bbco_00bba_odBoxOk 2
      ⟨1063, 1079, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_168 :
    m7bbco_00bba_odBoxOk 2
      ⟨1079, 1095, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_169 :
    m7bbco_00bba_odBoxOk 2
      ⟨1095, 1111, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_170 :
    m7bbco_00bba_odBoxOk 2
      ⟨1111, 1127, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_171 :
    m7bbco_00bba_odBoxOk 2
      ⟨1127, 1143, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_172 :
    m7bbco_00bba_odBoxOk 2
      ⟨1143, 1159, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_173 :
    m7bbco_00bba_odBoxOk 2
      ⟨1159, 1175, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_174 :
    m7bbco_00bba_odBoxOk 2
      ⟨1175, 1191, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_175 :
    m7bbco_00bba_odBoxOk 2
      ⟨1191, 1207, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_176 :
    m7bbco_00bba_odBoxOk 2
      ⟨1207, 1223, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_177 :
    m7bbco_00bba_odBoxOk 2
      ⟨1223, 1239, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_178 :
    m7bbco_00bba_odBoxOk 2
      ⟨1239, 1255, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_179 :
    m7bbco_00bba_odBoxOk 2
      ⟨1255, 1271, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_180 :
    m7bbco_00bba_odBoxOk 2
      ⟨1271, 1303, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_181 :
    m7bbco_00bba_odBoxOk 2
      ⟨1303, 1335, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_182 :
    m7bbco_00bba_odBoxOk 2
      ⟨1335, 1367, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_183 :
    m7bbco_00bba_odBoxOk 2
      ⟨1367, 1399, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_184 :
    m7bbco_00bba_odBoxOk 2
      ⟨1399, 1431, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_185 :
    m7bbco_00bba_odBoxOk 2
      ⟨1431, 1463, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_186 :
    m7bbco_00bba_odBoxOk 2
      ⟨1463, 1495, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_187 :
    m7bbco_00bba_odBoxOk 2
      ⟨1495, 1527, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_188 :
    m7bbco_00bba_odBoxOk 2
      ⟨1527, 1559, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_189 :
    m7bbco_00bba_odBoxOk 2
      ⟨1559, 1591, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_190 :
    m7bbco_00bba_odBoxOk 2
      ⟨1591, 1623, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_191 :
    m7bbco_00bba_odBoxOk 2
      ⟨1623, 1655, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_192 :
    m7bbco_00bba_odBoxOk 2
      ⟨1655, 1719, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_193 :
    m7bbco_00bba_odBoxOk 2
      ⟨1719, 1783, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_194 :
    m7bbco_00bba_odBoxOk 2
      ⟨1783, 1847, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_195 :
    m7bbco_00bba_odBoxOk 2
      ⟨1847, 1911, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_196 :
    m7bbco_00bba_odBoxOk 2
      ⟨1911, 1975, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_197 :
    m7bbco_00bba_odBoxOk 2
      ⟨1975, 2039, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_198 :
    m7bbco_00bba_odBoxOk 2
      ⟨2039, 2103, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_199 :
    m7bbco_00bba_odBoxOk 2
      ⟨2103, 2167, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_200 :
    m7bbco_00bba_odBoxOk 2
      ⟨2167, 2231, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_201 :
    m7bbco_00bba_odBoxOk 2
      ⟨2231, 2295, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_202 :
    m7bbco_00bba_odBoxOk 2
      ⟨2295, 2359, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_203 :
    m7bbco_00bba_odBoxOk 2
      ⟨2359, 2487, 128, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_204 :
    m7bbco_00bba_odBoxOk 2
      ⟨2487, 2615, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_205 :
    m7bbco_00bba_odBoxOk 2
      ⟨2615, 2743, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_206 :
    m7bbco_00bba_odBoxOk 2
      ⟨2743, 2871, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_207 :
    m7bbco_00bba_odBoxOk 2
      ⟨2871, 2999, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_208 :
    m7bbco_00bba_odBoxOk 2
      ⟨2999, 3127, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_209 :
    m7bbco_00bba_odBoxOk 2
      ⟨3127, 3255, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_210 :
    m7bbco_00bba_odBoxOk 2
      ⟨3255, 3383, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_211 :
    m7bbco_00bba_odBoxOk 2
      ⟨3383, 3511, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_212 :
    m7bbco_00bba_odBoxOk 2
      ⟨3511, 3639, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_213 :
    m7bbco_00bba_odBoxOk 2
      ⟨3639, 3895, 128, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_214 :
    m7bbco_00bba_odBoxOk 2
      ⟨3895, 4151, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_215 :
    m7bbco_00bba_odBoxOk 2
      ⟨4151, 4407, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_216 :
    m7bbco_00bba_odBoxOk 2
      ⟨4407, 4663, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_217 :
    m7bbco_00bba_odBoxOk 2
      ⟨4663, 4919, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_218 :
    m7bbco_00bba_odBoxOk 2
      ⟨4919, 5175, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_219 :
    m7bbco_00bba_odBoxOk 2
      ⟨5175, 5431, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_220 :
    m7bbco_00bba_odBoxOk 2
      ⟨5431, 5687, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_221 :
    m7bbco_00bba_odBoxOk 2
      ⟨5687, 6144, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 2
      48 1
      540 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 2
      48 1
      3 1 (m7bbco_00bba_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_59 <|
  hr
private theorem m7bbco_00bba_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 2
      48 1
      675 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 2
      48 1
      540 128 (m7bbco_00bba_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_119 <|
  hr
private theorem m7bbco_00bba_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 2
      48 1
      1271 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 2
      48 1
      675 128 (m7bbco_00bba_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_179 <|
  hr
private theorem m7bbco_00bba_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 2
      48 1
      1271 128 m7bbco_00bba_od2_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od2_221 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbco_00bba_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 2
      48 1
      3 1 m7bbco_00bba_od2_boxes = true :=
  m7bbco_00bba_od2_ok_s0 <|
  m7bbco_00bba_od2_ok_s1 <|
  m7bbco_00bba_od2_ok_s2 <|
  m7bbco_00bba_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
