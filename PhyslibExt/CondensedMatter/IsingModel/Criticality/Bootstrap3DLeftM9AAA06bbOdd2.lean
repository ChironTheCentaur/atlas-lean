/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA06bbCore

/-!
# Mixed Odd Chunk 2 for `[0.5165,0.517]x[1.363906,1.364688]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m9aaa_06bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_06bb_od2_0 :
    m9aaa_06bb_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_1 :
    m9aaa_06bb_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_2 :
    m9aaa_06bb_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_3 :
    m9aaa_06bb_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_4 :
    m9aaa_06bb_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_5 :
    m9aaa_06bb_odBoxOk 2
      ⟨54, 55, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_6 :
    m9aaa_06bb_odBoxOk 2
      ⟨110, 111, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_7 :
    m9aaa_06bb_odBoxOk 2
      ⟨111, 112, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_8 :
    m9aaa_06bb_odBoxOk 2
      ⟨224, 225, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_9 :
    m9aaa_06bb_odBoxOk 2
      ⟨225, 226, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_10 :
    m9aaa_06bb_odBoxOk 2
      ⟨226, 227, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_11 :
    m9aaa_06bb_odBoxOk 2
      ⟨227, 228, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_12 :
    m9aaa_06bb_odBoxOk 2
      ⟨228, 229, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_13 :
    m9aaa_06bb_odBoxOk 2
      ⟨229, 230, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_14 :
    m9aaa_06bb_odBoxOk 2
      ⟨230, 231, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_15 :
    m9aaa_06bb_odBoxOk 2
      ⟨231, 232, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_16 :
    m9aaa_06bb_odBoxOk 2
      ⟨232, 233, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_17 :
    m9aaa_06bb_odBoxOk 2
      ⟨233, 234, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_18 :
    m9aaa_06bb_odBoxOk 2
      ⟨234, 235, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_19 :
    m9aaa_06bb_odBoxOk 2
      ⟨235, 236, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_20 :
    m9aaa_06bb_odBoxOk 2
      ⟨236, 237, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_21 :
    m9aaa_06bb_odBoxOk 2
      ⟨237, 238, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_22 :
    m9aaa_06bb_odBoxOk 2
      ⟨238, 239, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_23 :
    m9aaa_06bb_odBoxOk 2
      ⟨239, 240, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_24 :
    m9aaa_06bb_odBoxOk 2
      ⟨240, 241, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_25 :
    m9aaa_06bb_odBoxOk 2
      ⟨241, 242, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_26 :
    m9aaa_06bb_odBoxOk 2
      ⟨242, 243, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_27 :
    m9aaa_06bb_odBoxOk 2
      ⟨243, 244, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_28 :
    m9aaa_06bb_odBoxOk 2
      ⟨244, 245, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_29 :
    m9aaa_06bb_odBoxOk 2
      ⟨245, 246, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_30 :
    m9aaa_06bb_odBoxOk 2
      ⟨246, 247, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_31 :
    m9aaa_06bb_odBoxOk 2
      ⟨247, 248, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_32 :
    m9aaa_06bb_odBoxOk 2
      ⟨248, 249, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_33 :
    m9aaa_06bb_odBoxOk 2
      ⟨249, 250, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_34 :
    m9aaa_06bb_odBoxOk 2
      ⟨250, 251, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_35 :
    m9aaa_06bb_odBoxOk 2
      ⟨251, 252, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_36 :
    m9aaa_06bb_odBoxOk 2
      ⟨252, 253, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_37 :
    m9aaa_06bb_odBoxOk 2
      ⟨253, 254, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_38 :
    m9aaa_06bb_odBoxOk 2
      ⟨254, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_39 :
    m9aaa_06bb_odBoxOk 2
      ⟨255, 256, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_40 :
    m9aaa_06bb_odBoxOk 2
      ⟨256, 257, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_41 :
    m9aaa_06bb_odBoxOk 2
      ⟨257, 258, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_42 :
    m9aaa_06bb_odBoxOk 2
      ⟨258, 259, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_43 :
    m9aaa_06bb_odBoxOk 2
      ⟨259, 260, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_44 :
    m9aaa_06bb_odBoxOk 2
      ⟨260, 261, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_45 :
    m9aaa_06bb_odBoxOk 2
      ⟨261, 262, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_46 :
    m9aaa_06bb_odBoxOk 2
      ⟨262, 263, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_47 :
    m9aaa_06bb_odBoxOk 2
      ⟨263, 264, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_48 :
    m9aaa_06bb_odBoxOk 2
      ⟨264, 265, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_49 :
    m9aaa_06bb_odBoxOk 2
      ⟨265, 266, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_50 :
    m9aaa_06bb_odBoxOk 2
      ⟨266, 267, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_51 :
    m9aaa_06bb_odBoxOk 2
      ⟨267, 268, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_52 :
    m9aaa_06bb_odBoxOk 2
      ⟨268, 269, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_53 :
    m9aaa_06bb_odBoxOk 2
      ⟨269, 270, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_54 :
    m9aaa_06bb_odBoxOk 2
      ⟨270, 271, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_55 :
    m9aaa_06bb_odBoxOk 2
      ⟨542, 543, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_56 :
    m9aaa_06bb_odBoxOk 2
      ⟨543, 544, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_57 :
    m9aaa_06bb_odBoxOk 2
      ⟨544, 545, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_58 :
    m9aaa_06bb_odBoxOk 2
      ⟨545, 546, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_59 :
    m9aaa_06bb_odBoxOk 2
      ⟨546, 547, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_60 :
    m9aaa_06bb_odBoxOk 2
      ⟨547, 548, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_61 :
    m9aaa_06bb_odBoxOk 2
      ⟨548, 549, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_62 :
    m9aaa_06bb_odBoxOk 2
      ⟨549, 550, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_63 :
    m9aaa_06bb_odBoxOk 2
      ⟨550, 551, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_64 :
    m9aaa_06bb_odBoxOk 2
      ⟨551, 552, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_65 :
    m9aaa_06bb_odBoxOk 2
      ⟨552, 553, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_66 :
    m9aaa_06bb_odBoxOk 2
      ⟨553, 554, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_67 :
    m9aaa_06bb_odBoxOk 2
      ⟨554, 555, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_68 :
    m9aaa_06bb_odBoxOk 2
      ⟨555, 556, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_69 :
    m9aaa_06bb_odBoxOk 2
      ⟨556, 557, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_70 :
    m9aaa_06bb_odBoxOk 2
      ⟨557, 558, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_71 :
    m9aaa_06bb_odBoxOk 2
      ⟨558, 559, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_72 :
    m9aaa_06bb_odBoxOk 2
      ⟨559, 560, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_73 :
    m9aaa_06bb_odBoxOk 2
      ⟨560, 561, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_74 :
    m9aaa_06bb_odBoxOk 2
      ⟨561, 562, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_75 :
    m9aaa_06bb_odBoxOk 2
      ⟨562, 563, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_76 :
    m9aaa_06bb_odBoxOk 2
      ⟨563, 564, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_77 :
    m9aaa_06bb_odBoxOk 2
      ⟨564, 565, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_78 :
    m9aaa_06bb_odBoxOk 2
      ⟨565, 566, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_79 :
    m9aaa_06bb_odBoxOk 2
      ⟨566, 567, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_80 :
    m9aaa_06bb_odBoxOk 2
      ⟨567, 568, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_81 :
    m9aaa_06bb_odBoxOk 2
      ⟨568, 569, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_82 :
    m9aaa_06bb_odBoxOk 2
      ⟨569, 570, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_83 :
    m9aaa_06bb_odBoxOk 2
      ⟨570, 571, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_84 :
    m9aaa_06bb_odBoxOk 2
      ⟨571, 572, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_85 :
    m9aaa_06bb_odBoxOk 2
      ⟨572, 573, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_86 :
    m9aaa_06bb_odBoxOk 2
      ⟨573, 575, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_87 :
    m9aaa_06bb_odBoxOk 2
      ⟨575, 577, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_88 :
    m9aaa_06bb_odBoxOk 2
      ⟨577, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_89 :
    m9aaa_06bb_odBoxOk 2
      ⟨579, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_90 :
    m9aaa_06bb_odBoxOk 2
      ⟨581, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_91 :
    m9aaa_06bb_odBoxOk 2
      ⟨583, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_92 :
    m9aaa_06bb_odBoxOk 2
      ⟨585, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_93 :
    m9aaa_06bb_odBoxOk 2
      ⟨587, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_94 :
    m9aaa_06bb_odBoxOk 2
      ⟨589, 591, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_95 :
    m9aaa_06bb_odBoxOk 2
      ⟨591, 593, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_96 :
    m9aaa_06bb_odBoxOk 2
      ⟨593, 595, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_97 :
    m9aaa_06bb_odBoxOk 2
      ⟨595, 597, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_98 :
    m9aaa_06bb_odBoxOk 2
      ⟨597, 599, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_99 :
    m9aaa_06bb_odBoxOk 2
      ⟨599, 601, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_100 :
    m9aaa_06bb_odBoxOk 2
      ⟨601, 603, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_101 :
    m9aaa_06bb_odBoxOk 2
      ⟨603, 605, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_102 :
    m9aaa_06bb_odBoxOk 2
      ⟨605, 609, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_103 :
    m9aaa_06bb_odBoxOk 2
      ⟨609, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_104 :
    m9aaa_06bb_odBoxOk 2
      ⟨613, 617, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_105 :
    m9aaa_06bb_odBoxOk 2
      ⟨617, 621, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_106 :
    m9aaa_06bb_odBoxOk 2
      ⟨621, 625, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_107 :
    m9aaa_06bb_odBoxOk 2
      ⟨625, 629, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_108 :
    m9aaa_06bb_odBoxOk 2
      ⟨629, 633, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_109 :
    m9aaa_06bb_odBoxOk 2
      ⟨633, 637, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_110 :
    m9aaa_06bb_odBoxOk 2
      ⟨637, 641, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_111 :
    m9aaa_06bb_odBoxOk 2
      ⟨641, 645, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_112 :
    m9aaa_06bb_odBoxOk 2
      ⟨645, 649, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_113 :
    m9aaa_06bb_odBoxOk 2
      ⟨649, 653, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_114 :
    m9aaa_06bb_odBoxOk 2
      ⟨653, 657, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_115 :
    m9aaa_06bb_odBoxOk 2
      ⟨657, 661, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_116 :
    m9aaa_06bb_odBoxOk 2
      ⟨661, 665, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_117 :
    m9aaa_06bb_odBoxOk 2
      ⟨665, 669, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_118 :
    m9aaa_06bb_odBoxOk 2
      ⟨669, 673, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_119 :
    m9aaa_06bb_odBoxOk 2
      ⟨673, 677, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_120 :
    m9aaa_06bb_odBoxOk 2
      ⟨677, 681, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_121 :
    m9aaa_06bb_odBoxOk 2
      ⟨681, 685, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_122 :
    m9aaa_06bb_odBoxOk 2
      ⟨685, 689, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_123 :
    m9aaa_06bb_odBoxOk 2
      ⟨689, 693, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_124 :
    m9aaa_06bb_odBoxOk 2
      ⟨693, 697, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_125 :
    m9aaa_06bb_odBoxOk 2
      ⟨697, 701, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_126 :
    m9aaa_06bb_odBoxOk 2
      ⟨701, 705, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_127 :
    m9aaa_06bb_odBoxOk 2
      ⟨705, 709, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_128 :
    m9aaa_06bb_odBoxOk 2
      ⟨709, 717, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_129 :
    m9aaa_06bb_odBoxOk 2
      ⟨717, 725, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_130 :
    m9aaa_06bb_odBoxOk 2
      ⟨725, 733, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_131 :
    m9aaa_06bb_odBoxOk 2
      ⟨733, 741, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_132 :
    m9aaa_06bb_odBoxOk 2
      ⟨741, 749, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_133 :
    m9aaa_06bb_odBoxOk 2
      ⟨749, 757, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_134 :
    m9aaa_06bb_odBoxOk 2
      ⟨757, 765, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_135 :
    m9aaa_06bb_odBoxOk 2
      ⟨765, 773, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_136 :
    m9aaa_06bb_odBoxOk 2
      ⟨773, 781, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_137 :
    m9aaa_06bb_odBoxOk 2
      ⟨781, 789, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_138 :
    m9aaa_06bb_odBoxOk 2
      ⟨789, 797, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_139 :
    m9aaa_06bb_odBoxOk 2
      ⟨797, 805, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_140 :
    m9aaa_06bb_odBoxOk 2
      ⟨805, 813, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_141 :
    m9aaa_06bb_odBoxOk 2
      ⟨813, 821, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_142 :
    m9aaa_06bb_odBoxOk 2
      ⟨821, 829, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_143 :
    m9aaa_06bb_odBoxOk 2
      ⟨829, 837, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_144 :
    m9aaa_06bb_odBoxOk 2
      ⟨837, 845, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_145 :
    m9aaa_06bb_odBoxOk 2
      ⟨845, 853, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_146 :
    m9aaa_06bb_odBoxOk 2
      ⟨853, 861, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_147 :
    m9aaa_06bb_odBoxOk 2
      ⟨861, 869, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_148 :
    m9aaa_06bb_odBoxOk 2
      ⟨869, 877, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_149 :
    m9aaa_06bb_odBoxOk 2
      ⟨877, 885, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_150 :
    m9aaa_06bb_odBoxOk 2
      ⟨885, 893, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_151 :
    m9aaa_06bb_odBoxOk 2
      ⟨893, 901, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_152 :
    m9aaa_06bb_odBoxOk 2
      ⟨901, 909, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_153 :
    m9aaa_06bb_odBoxOk 2
      ⟨909, 917, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_154 :
    m9aaa_06bb_odBoxOk 2
      ⟨917, 925, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_155 :
    m9aaa_06bb_odBoxOk 2
      ⟨925, 933, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_156 :
    m9aaa_06bb_odBoxOk 2
      ⟨933, 941, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_157 :
    m9aaa_06bb_odBoxOk 2
      ⟨941, 949, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_158 :
    m9aaa_06bb_odBoxOk 2
      ⟨949, 957, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_159 :
    m9aaa_06bb_odBoxOk 2
      ⟨957, 965, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_160 :
    m9aaa_06bb_odBoxOk 2
      ⟨965, 973, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_161 :
    m9aaa_06bb_odBoxOk 2
      ⟨973, 981, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_162 :
    m9aaa_06bb_odBoxOk 2
      ⟨981, 989, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_163 :
    m9aaa_06bb_odBoxOk 2
      ⟨989, 997, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_164 :
    m9aaa_06bb_odBoxOk 2
      ⟨997, 1005, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_165 :
    m9aaa_06bb_odBoxOk 2
      ⟨1005, 1013, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_166 :
    m9aaa_06bb_odBoxOk 2
      ⟨1013, 1021, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_167 :
    m9aaa_06bb_odBoxOk 2
      ⟨1021, 1029, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_168 :
    m9aaa_06bb_odBoxOk 2
      ⟨1029, 1037, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_169 :
    m9aaa_06bb_odBoxOk 2
      ⟨1037, 1045, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_170 :
    m9aaa_06bb_odBoxOk 2
      ⟨1045, 1053, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_171 :
    m9aaa_06bb_odBoxOk 2
      ⟨1053, 1069, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_172 :
    m9aaa_06bb_odBoxOk 2
      ⟨1069, 1085, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_173 :
    m9aaa_06bb_odBoxOk 2
      ⟨1085, 1101, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_174 :
    m9aaa_06bb_odBoxOk 2
      ⟨1101, 1117, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_175 :
    m9aaa_06bb_odBoxOk 2
      ⟨1117, 1133, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_176 :
    m9aaa_06bb_odBoxOk 2
      ⟨1133, 1149, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_177 :
    m9aaa_06bb_odBoxOk 2
      ⟨1149, 1165, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_178 :
    m9aaa_06bb_odBoxOk 2
      ⟨1165, 1181, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_179 :
    m9aaa_06bb_odBoxOk 2
      ⟨1181, 1197, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_180 :
    m9aaa_06bb_odBoxOk 2
      ⟨1197, 1213, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_181 :
    m9aaa_06bb_odBoxOk 2
      ⟨1213, 1229, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_182 :
    m9aaa_06bb_odBoxOk 2
      ⟨1229, 1245, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_183 :
    m9aaa_06bb_odBoxOk 2
      ⟨1245, 1261, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_184 :
    m9aaa_06bb_odBoxOk 2
      ⟨1261, 1277, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_185 :
    m9aaa_06bb_odBoxOk 2
      ⟨1277, 1293, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_186 :
    m9aaa_06bb_odBoxOk 2
      ⟨1293, 1309, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_187 :
    m9aaa_06bb_odBoxOk 2
      ⟨1309, 1325, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_188 :
    m9aaa_06bb_odBoxOk 2
      ⟨1325, 1341, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_189 :
    m9aaa_06bb_odBoxOk 2
      ⟨1341, 1357, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_190 :
    m9aaa_06bb_odBoxOk 2
      ⟨1357, 1373, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_191 :
    m9aaa_06bb_odBoxOk 2
      ⟨1373, 1405, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_192 :
    m9aaa_06bb_odBoxOk 2
      ⟨1405, 1437, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_193 :
    m9aaa_06bb_odBoxOk 2
      ⟨1437, 1469, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_194 :
    m9aaa_06bb_odBoxOk 2
      ⟨1469, 1501, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_195 :
    m9aaa_06bb_odBoxOk 2
      ⟨1501, 1533, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_196 :
    m9aaa_06bb_odBoxOk 2
      ⟨1533, 1565, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_197 :
    m9aaa_06bb_odBoxOk 2
      ⟨1565, 1597, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_198 :
    m9aaa_06bb_odBoxOk 2
      ⟨1597, 1629, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_199 :
    m9aaa_06bb_odBoxOk 2
      ⟨1629, 1661, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_200 :
    m9aaa_06bb_odBoxOk 2
      ⟨1661, 1693, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_201 :
    m9aaa_06bb_odBoxOk 2
      ⟨1693, 1725, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_202 :
    m9aaa_06bb_odBoxOk 2
      ⟨1725, 1757, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_203 :
    m9aaa_06bb_odBoxOk 2
      ⟨1757, 1789, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_204 :
    m9aaa_06bb_odBoxOk 2
      ⟨1789, 1821, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_205 :
    m9aaa_06bb_odBoxOk 2
      ⟨1821, 1853, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_206 :
    m9aaa_06bb_odBoxOk 2
      ⟨1853, 1885, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_207 :
    m9aaa_06bb_odBoxOk 2
      ⟨1885, 1917, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_208 :
    m9aaa_06bb_odBoxOk 2
      ⟨1917, 1949, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_209 :
    m9aaa_06bb_odBoxOk 2
      ⟨1949, 1981, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_210 :
    m9aaa_06bb_odBoxOk 2
      ⟨1981, 2045, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_211 :
    m9aaa_06bb_odBoxOk 2
      ⟨2045, 2109, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_212 :
    m9aaa_06bb_odBoxOk 2
      ⟨2109, 2173, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_213 :
    m9aaa_06bb_odBoxOk 2
      ⟨2173, 2237, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_214 :
    m9aaa_06bb_odBoxOk 2
      ⟨2237, 2301, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_215 :
    m9aaa_06bb_odBoxOk 2
      ⟨2301, 2365, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_216 :
    m9aaa_06bb_odBoxOk 2
      ⟨2365, 2429, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_217 :
    m9aaa_06bb_odBoxOk 2
      ⟨2429, 2493, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_218 :
    m9aaa_06bb_odBoxOk 2
      ⟨2493, 2557, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_219 :
    m9aaa_06bb_odBoxOk 2
      ⟨2557, 2621, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_220 :
    m9aaa_06bb_odBoxOk 2
      ⟨2621, 2685, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_221 :
    m9aaa_06bb_odBoxOk 2
      ⟨2685, 2749, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_222 :
    m9aaa_06bb_odBoxOk 2
      ⟨2749, 2813, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_223 :
    m9aaa_06bb_odBoxOk 2
      ⟨2813, 2877, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_224 :
    m9aaa_06bb_odBoxOk 2
      ⟨2877, 2941, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_225 :
    m9aaa_06bb_odBoxOk 2
      ⟨2941, 3005, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_226 :
    m9aaa_06bb_odBoxOk 2
      ⟨3005, 3069, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_227 :
    m9aaa_06bb_odBoxOk 2
      ⟨3069, 3197, 128, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_228 :
    m9aaa_06bb_odBoxOk 2
      ⟨3197, 3325, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_229 :
    m9aaa_06bb_odBoxOk 2
      ⟨3325, 3453, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_230 :
    m9aaa_06bb_odBoxOk 2
      ⟨3453, 3581, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_231 :
    m9aaa_06bb_odBoxOk 2
      ⟨3581, 3709, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_232 :
    m9aaa_06bb_odBoxOk 2
      ⟨3709, 3837, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_233 :
    m9aaa_06bb_odBoxOk 2
      ⟨3837, 3965, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_234 :
    m9aaa_06bb_odBoxOk 2
      ⟨3965, 4093, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_235 :
    m9aaa_06bb_odBoxOk 2
      ⟨4093, 4221, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_236 :
    m9aaa_06bb_odBoxOk 2
      ⟨4221, 4349, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_237 :
    m9aaa_06bb_odBoxOk 2
      ⟨4349, 4477, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_238 :
    m9aaa_06bb_odBoxOk 2
      ⟨4477, 4605, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_239 :
    m9aaa_06bb_odBoxOk 2
      ⟨4605, 4733, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_240 :
    m9aaa_06bb_odBoxOk 2
      ⟨4733, 4861, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_241 :
    m9aaa_06bb_odBoxOk 2
      ⟨4861, 4989, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_242 :
    m9aaa_06bb_odBoxOk 2
      ⟨4989, 5117, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_243 :
    m9aaa_06bb_odBoxOk 2
      ⟨5117, 5245, 128, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_244 :
    m9aaa_06bb_odBoxOk 2
      ⟨5245, 5501, 128, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_245 :
    m9aaa_06bb_odBoxOk 2
      ⟨5501, 5757, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_246 :
    m9aaa_06bb_odBoxOk 2
      ⟨11514, 11901, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_247 :
    m9aaa_06bb_odBoxOk 2
      ⟨11901, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_06bb_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_06bb_pPos m9aaa_06bb_pNeg m9aaa_06bb_pPosCol m9aaa_06bb_pNegCol
      16528 16544 43645 43670 32000 2
      48 1
      547 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_06bb_pPos m9aaa_06bb_pNeg m9aaa_06bb_pPosCol m9aaa_06bb_pNegCol
      16528 16544 43645 43670 32000 2
      48 1
      3 1 (m9aaa_06bb_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_59 <|
  hr
private theorem m9aaa_06bb_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_06bb_pPos m9aaa_06bb_pNeg m9aaa_06bb_pPosCol m9aaa_06bb_pNegCol
      16528 16544 43645 43670 32000 2
      48 1
      677 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_06bb_pPos m9aaa_06bb_pNeg m9aaa_06bb_pPosCol m9aaa_06bb_pNegCol
      16528 16544 43645 43670 32000 2
      48 1
      547 128 (m9aaa_06bb_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_119 <|
  hr
private theorem m9aaa_06bb_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_06bb_pPos m9aaa_06bb_pNeg m9aaa_06bb_pPosCol m9aaa_06bb_pNegCol
      16528 16544 43645 43670 32000 2
      48 1
      1197 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_06bb_pPos m9aaa_06bb_pNeg m9aaa_06bb_pPosCol m9aaa_06bb_pNegCol
      16528 16544 43645 43670 32000 2
      48 1
      677 128 (m9aaa_06bb_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_179 <|
  hr
private theorem m9aaa_06bb_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_06bb_pPos m9aaa_06bb_pNeg m9aaa_06bb_pPosCol m9aaa_06bb_pNegCol
      16528 16544 43645 43670 32000 2
      48 1
      4733 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_06bb_pPos m9aaa_06bb_pNeg m9aaa_06bb_pPosCol m9aaa_06bb_pNegCol
      16528 16544 43645 43670 32000 2
      48 1
      1197 128 (m9aaa_06bb_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_239 <|
  hr
private theorem m9aaa_06bb_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_06bb_pPos m9aaa_06bb_pNeg m9aaa_06bb_pPosCol m9aaa_06bb_pNegCol
      16528 16544 43645 43670 32000 2
      48 1
      4733 128 m9aaa_06bb_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_06bb_od2_247 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aaa_06bb_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_06bb_pPos m9aaa_06bb_pNeg m9aaa_06bb_pPosCol m9aaa_06bb_pNegCol
      16528 16544 43645 43670 32000 2
      48 1
      3 1 m9aaa_06bb_od2_boxes = true :=
  m9aaa_06bb_od2_ok_s0 <|
  m9aaa_06bb_od2_ok_s1 <|
  m9aaa_06bb_od2_ok_s2 <|
  m9aaa_06bb_od2_ok_s3 <|
  m9aaa_06bb_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
