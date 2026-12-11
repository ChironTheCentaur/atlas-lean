/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR04aCore

/-!
# Mixed Odd Chunk 2 for `[0.5177,0.5184]x[1.380667,1.381375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b5ar_04a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5ar_04a_od2_0 :
    b5ar_04a_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_1 :
    b5ar_04a_odBoxOk 2
      ⟨50, 51, 16, 45, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_2 :
    b5ar_04a_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_3 :
    b5ar_04a_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_4 :
    b5ar_04a_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_5 :
    b5ar_04a_odBoxOk 2
      ⟨54, 55, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_6 :
    b5ar_04a_odBoxOk 2
      ⟨110, 111, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_7 :
    b5ar_04a_odBoxOk 2
      ⟨111, 112, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_8 :
    b5ar_04a_odBoxOk 2
      ⟨112, 113, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_9 :
    b5ar_04a_odBoxOk 2
      ⟨113, 114, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_10 :
    b5ar_04a_odBoxOk 2
      ⟨228, 229, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_11 :
    b5ar_04a_odBoxOk 2
      ⟨229, 230, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_12 :
    b5ar_04a_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_13 :
    b5ar_04a_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_14 :
    b5ar_04a_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_15 :
    b5ar_04a_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_16 :
    b5ar_04a_odBoxOk 2
      ⟨234, 235, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_17 :
    b5ar_04a_odBoxOk 2
      ⟨235, 236, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_18 :
    b5ar_04a_odBoxOk 2
      ⟨236, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_19 :
    b5ar_04a_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_20 :
    b5ar_04a_odBoxOk 2
      ⟨238, 239, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_21 :
    b5ar_04a_odBoxOk 2
      ⟨239, 240, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_22 :
    b5ar_04a_odBoxOk 2
      ⟨240, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_23 :
    b5ar_04a_odBoxOk 2
      ⟨241, 242, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_24 :
    b5ar_04a_odBoxOk 2
      ⟨242, 243, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_25 :
    b5ar_04a_odBoxOk 2
      ⟨243, 244, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_26 :
    b5ar_04a_odBoxOk 2
      ⟨244, 245, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_27 :
    b5ar_04a_odBoxOk 2
      ⟨245, 246, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_28 :
    b5ar_04a_odBoxOk 2
      ⟨246, 247, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_29 :
    b5ar_04a_odBoxOk 2
      ⟨247, 248, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_30 :
    b5ar_04a_odBoxOk 2
      ⟨248, 249, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_31 :
    b5ar_04a_odBoxOk 2
      ⟨249, 250, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_32 :
    b5ar_04a_odBoxOk 2
      ⟨250, 251, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_33 :
    b5ar_04a_odBoxOk 2
      ⟨251, 252, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_34 :
    b5ar_04a_odBoxOk 2
      ⟨252, 253, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_35 :
    b5ar_04a_odBoxOk 2
      ⟨253, 254, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_36 :
    b5ar_04a_odBoxOk 2
      ⟨254, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_37 :
    b5ar_04a_odBoxOk 2
      ⟨255, 256, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_38 :
    b5ar_04a_odBoxOk 2
      ⟨256, 257, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_39 :
    b5ar_04a_odBoxOk 2
      ⟨257, 258, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_40 :
    b5ar_04a_odBoxOk 2
      ⟨258, 259, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_41 :
    b5ar_04a_odBoxOk 2
      ⟨259, 260, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_42 :
    b5ar_04a_odBoxOk 2
      ⟨260, 261, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_43 :
    b5ar_04a_odBoxOk 2
      ⟨261, 262, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_44 :
    b5ar_04a_odBoxOk 2
      ⟨262, 263, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_45 :
    b5ar_04a_odBoxOk 2
      ⟨263, 264, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_46 :
    b5ar_04a_odBoxOk 2
      ⟨264, 265, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_47 :
    b5ar_04a_odBoxOk 2
      ⟨265, 266, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_48 :
    b5ar_04a_odBoxOk 2
      ⟨266, 267, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_49 :
    b5ar_04a_odBoxOk 2
      ⟨267, 268, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_50 :
    b5ar_04a_odBoxOk 2
      ⟨268, 269, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_51 :
    b5ar_04a_odBoxOk 2
      ⟨269, 270, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_52 :
    b5ar_04a_odBoxOk 2
      ⟨270, 271, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_53 :
    b5ar_04a_odBoxOk 2
      ⟨271, 272, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_54 :
    b5ar_04a_odBoxOk 2
      ⟨272, 273, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_55 :
    b5ar_04a_odBoxOk 2
      ⟨273, 274, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_56 :
    b5ar_04a_odBoxOk 2
      ⟨548, 549, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_57 :
    b5ar_04a_odBoxOk 2
      ⟨549, 550, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_58 :
    b5ar_04a_odBoxOk 2
      ⟨550, 551, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_59 :
    b5ar_04a_odBoxOk 2
      ⟨551, 552, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_60 :
    b5ar_04a_odBoxOk 2
      ⟨552, 553, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_61 :
    b5ar_04a_odBoxOk 2
      ⟨553, 554, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_62 :
    b5ar_04a_odBoxOk 2
      ⟨554, 555, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_63 :
    b5ar_04a_odBoxOk 2
      ⟨555, 556, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_64 :
    b5ar_04a_odBoxOk 2
      ⟨556, 557, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_65 :
    b5ar_04a_odBoxOk 2
      ⟨557, 558, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_66 :
    b5ar_04a_odBoxOk 2
      ⟨558, 559, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_67 :
    b5ar_04a_odBoxOk 2
      ⟨559, 560, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_68 :
    b5ar_04a_odBoxOk 2
      ⟨560, 561, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_69 :
    b5ar_04a_odBoxOk 2
      ⟨561, 562, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_70 :
    b5ar_04a_odBoxOk 2
      ⟨562, 563, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_71 :
    b5ar_04a_odBoxOk 2
      ⟨563, 564, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_72 :
    b5ar_04a_odBoxOk 2
      ⟨564, 565, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_73 :
    b5ar_04a_odBoxOk 2
      ⟨565, 566, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_74 :
    b5ar_04a_odBoxOk 2
      ⟨566, 567, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_75 :
    b5ar_04a_odBoxOk 2
      ⟨567, 568, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_76 :
    b5ar_04a_odBoxOk 2
      ⟨568, 569, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_77 :
    b5ar_04a_odBoxOk 2
      ⟨569, 570, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_78 :
    b5ar_04a_odBoxOk 2
      ⟨570, 571, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_79 :
    b5ar_04a_odBoxOk 2
      ⟨571, 572, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_80 :
    b5ar_04a_odBoxOk 2
      ⟨572, 573, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_81 :
    b5ar_04a_odBoxOk 2
      ⟨573, 574, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_82 :
    b5ar_04a_odBoxOk 2
      ⟨574, 575, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_83 :
    b5ar_04a_odBoxOk 2
      ⟨575, 576, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_84 :
    b5ar_04a_odBoxOk 2
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_85 :
    b5ar_04a_odBoxOk 2
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_86 :
    b5ar_04a_odBoxOk 2
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_87 :
    b5ar_04a_odBoxOk 2
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_88 :
    b5ar_04a_odBoxOk 2
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_89 :
    b5ar_04a_odBoxOk 2
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_90 :
    b5ar_04a_odBoxOk 2
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_91 :
    b5ar_04a_odBoxOk 2
      ⟨583, 585, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_92 :
    b5ar_04a_odBoxOk 2
      ⟨585, 587, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_93 :
    b5ar_04a_odBoxOk 2
      ⟨587, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_94 :
    b5ar_04a_odBoxOk 2
      ⟨589, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_95 :
    b5ar_04a_odBoxOk 2
      ⟨591, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_96 :
    b5ar_04a_odBoxOk 2
      ⟨593, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_97 :
    b5ar_04a_odBoxOk 2
      ⟨595, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_98 :
    b5ar_04a_odBoxOk 2
      ⟨597, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_99 :
    b5ar_04a_odBoxOk 2
      ⟨599, 601, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_100 :
    b5ar_04a_odBoxOk 2
      ⟨601, 603, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_101 :
    b5ar_04a_odBoxOk 2
      ⟨603, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_102 :
    b5ar_04a_odBoxOk 2
      ⟨605, 607, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_103 :
    b5ar_04a_odBoxOk 2
      ⟨607, 609, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_104 :
    b5ar_04a_odBoxOk 2
      ⟨609, 611, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_105 :
    b5ar_04a_odBoxOk 2
      ⟨611, 613, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_106 :
    b5ar_04a_odBoxOk 2
      ⟨613, 615, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_107 :
    b5ar_04a_odBoxOk 2
      ⟨615, 617, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_108 :
    b5ar_04a_odBoxOk 2
      ⟨617, 619, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_109 :
    b5ar_04a_odBoxOk 2
      ⟨619, 621, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_110 :
    b5ar_04a_odBoxOk 2
      ⟨621, 623, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_111 :
    b5ar_04a_odBoxOk 2
      ⟨623, 625, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_112 :
    b5ar_04a_odBoxOk 2
      ⟨625, 629, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_113 :
    b5ar_04a_odBoxOk 2
      ⟨629, 633, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_114 :
    b5ar_04a_odBoxOk 2
      ⟨633, 637, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_115 :
    b5ar_04a_odBoxOk 2
      ⟨637, 641, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_116 :
    b5ar_04a_odBoxOk 2
      ⟨641, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_117 :
    b5ar_04a_odBoxOk 2
      ⟨645, 649, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_118 :
    b5ar_04a_odBoxOk 2
      ⟨649, 653, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_119 :
    b5ar_04a_odBoxOk 2
      ⟨653, 657, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_120 :
    b5ar_04a_odBoxOk 2
      ⟨657, 661, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_121 :
    b5ar_04a_odBoxOk 2
      ⟨661, 665, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_122 :
    b5ar_04a_odBoxOk 2
      ⟨665, 669, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_123 :
    b5ar_04a_odBoxOk 2
      ⟨669, 673, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_124 :
    b5ar_04a_odBoxOk 2
      ⟨673, 677, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_125 :
    b5ar_04a_odBoxOk 2
      ⟨677, 681, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_126 :
    b5ar_04a_odBoxOk 2
      ⟨681, 685, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_127 :
    b5ar_04a_odBoxOk 2
      ⟨685, 689, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_128 :
    b5ar_04a_odBoxOk 2
      ⟨689, 693, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_129 :
    b5ar_04a_odBoxOk 2
      ⟨693, 697, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_130 :
    b5ar_04a_odBoxOk 2
      ⟨697, 701, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_131 :
    b5ar_04a_odBoxOk 2
      ⟨701, 705, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_132 :
    b5ar_04a_odBoxOk 2
      ⟨705, 709, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_133 :
    b5ar_04a_odBoxOk 2
      ⟨709, 713, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_134 :
    b5ar_04a_odBoxOk 2
      ⟨713, 717, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_135 :
    b5ar_04a_odBoxOk 2
      ⟨717, 721, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_136 :
    b5ar_04a_odBoxOk 2
      ⟨721, 725, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_137 :
    b5ar_04a_odBoxOk 2
      ⟨725, 729, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_138 :
    b5ar_04a_odBoxOk 2
      ⟨729, 733, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_139 :
    b5ar_04a_odBoxOk 2
      ⟨733, 737, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_140 :
    b5ar_04a_odBoxOk 2
      ⟨737, 741, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_141 :
    b5ar_04a_odBoxOk 2
      ⟨741, 745, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_142 :
    b5ar_04a_odBoxOk 2
      ⟨745, 749, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_143 :
    b5ar_04a_odBoxOk 2
      ⟨749, 753, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_144 :
    b5ar_04a_odBoxOk 2
      ⟨753, 757, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_145 :
    b5ar_04a_odBoxOk 2
      ⟨757, 761, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_146 :
    b5ar_04a_odBoxOk 2
      ⟨761, 765, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_147 :
    b5ar_04a_odBoxOk 2
      ⟨765, 769, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_148 :
    b5ar_04a_odBoxOk 2
      ⟨769, 773, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_149 :
    b5ar_04a_odBoxOk 2
      ⟨773, 777, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_150 :
    b5ar_04a_odBoxOk 2
      ⟨777, 781, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_151 :
    b5ar_04a_odBoxOk 2
      ⟨781, 785, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_152 :
    b5ar_04a_odBoxOk 2
      ⟨785, 789, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_153 :
    b5ar_04a_odBoxOk 2
      ⟨789, 793, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_154 :
    b5ar_04a_odBoxOk 2
      ⟨793, 797, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_155 :
    b5ar_04a_odBoxOk 2
      ⟨797, 801, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_156 :
    b5ar_04a_odBoxOk 2
      ⟨801, 805, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_157 :
    b5ar_04a_odBoxOk 2
      ⟨805, 809, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_158 :
    b5ar_04a_odBoxOk 2
      ⟨809, 813, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_159 :
    b5ar_04a_odBoxOk 2
      ⟨813, 817, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_160 :
    b5ar_04a_odBoxOk 2
      ⟨817, 821, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_161 :
    b5ar_04a_odBoxOk 2
      ⟨821, 825, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_162 :
    b5ar_04a_odBoxOk 2
      ⟨825, 829, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_163 :
    b5ar_04a_odBoxOk 2
      ⟨829, 833, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_164 :
    b5ar_04a_odBoxOk 2
      ⟨833, 837, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_165 :
    b5ar_04a_odBoxOk 2
      ⟨837, 841, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_166 :
    b5ar_04a_odBoxOk 2
      ⟨841, 845, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_167 :
    b5ar_04a_odBoxOk 2
      ⟨845, 849, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_168 :
    b5ar_04a_odBoxOk 2
      ⟨849, 853, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_169 :
    b5ar_04a_odBoxOk 2
      ⟨853, 857, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_170 :
    b5ar_04a_odBoxOk 2
      ⟨857, 861, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_171 :
    b5ar_04a_odBoxOk 2
      ⟨861, 865, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_172 :
    b5ar_04a_odBoxOk 2
      ⟨865, 869, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_173 :
    b5ar_04a_odBoxOk 2
      ⟨869, 873, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_174 :
    b5ar_04a_odBoxOk 2
      ⟨873, 877, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_175 :
    b5ar_04a_odBoxOk 2
      ⟨877, 881, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_176 :
    b5ar_04a_odBoxOk 2
      ⟨881, 885, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_177 :
    b5ar_04a_odBoxOk 2
      ⟨885, 889, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_178 :
    b5ar_04a_odBoxOk 2
      ⟨889, 893, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_179 :
    b5ar_04a_odBoxOk 2
      ⟨893, 897, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_180 :
    b5ar_04a_odBoxOk 2
      ⟨897, 901, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_181 :
    b5ar_04a_odBoxOk 2
      ⟨901, 905, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_182 :
    b5ar_04a_odBoxOk 2
      ⟨905, 909, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_183 :
    b5ar_04a_odBoxOk 2
      ⟨909, 913, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_184 :
    b5ar_04a_odBoxOk 2
      ⟨913, 917, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_185 :
    b5ar_04a_odBoxOk 2
      ⟨917, 921, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_186 :
    b5ar_04a_odBoxOk 2
      ⟨921, 925, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_187 :
    b5ar_04a_odBoxOk 2
      ⟨925, 929, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_188 :
    b5ar_04a_odBoxOk 2
      ⟨929, 933, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_189 :
    b5ar_04a_odBoxOk 2
      ⟨933, 937, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_190 :
    b5ar_04a_odBoxOk 2
      ⟨937, 941, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_191 :
    b5ar_04a_odBoxOk 2
      ⟨941, 949, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_192 :
    b5ar_04a_odBoxOk 2
      ⟨949, 957, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_193 :
    b5ar_04a_odBoxOk 2
      ⟨957, 965, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_194 :
    b5ar_04a_odBoxOk 2
      ⟨965, 973, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_195 :
    b5ar_04a_odBoxOk 2
      ⟨973, 981, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_196 :
    b5ar_04a_odBoxOk 2
      ⟨981, 989, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_197 :
    b5ar_04a_odBoxOk 2
      ⟨989, 997, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_198 :
    b5ar_04a_odBoxOk 2
      ⟨997, 1005, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_199 :
    b5ar_04a_odBoxOk 2
      ⟨1005, 1013, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_200 :
    b5ar_04a_odBoxOk 2
      ⟨1013, 1021, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_201 :
    b5ar_04a_odBoxOk 2
      ⟨1021, 1029, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_202 :
    b5ar_04a_odBoxOk 2
      ⟨1029, 1037, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_203 :
    b5ar_04a_odBoxOk 2
      ⟨1037, 1045, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_204 :
    b5ar_04a_odBoxOk 2
      ⟨1045, 1053, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_205 :
    b5ar_04a_odBoxOk 2
      ⟨1053, 1061, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_206 :
    b5ar_04a_odBoxOk 2
      ⟨1061, 1069, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_207 :
    b5ar_04a_odBoxOk 2
      ⟨1069, 1077, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_208 :
    b5ar_04a_odBoxOk 2
      ⟨1077, 1085, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_209 :
    b5ar_04a_odBoxOk 2
      ⟨1085, 1093, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_210 :
    b5ar_04a_odBoxOk 2
      ⟨1093, 1101, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_211 :
    b5ar_04a_odBoxOk 2
      ⟨1101, 1117, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_212 :
    b5ar_04a_odBoxOk 2
      ⟨1117, 1133, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_213 :
    b5ar_04a_odBoxOk 2
      ⟨1133, 1149, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_214 :
    b5ar_04a_odBoxOk 2
      ⟨1149, 1165, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_215 :
    b5ar_04a_odBoxOk 2
      ⟨1165, 1181, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_216 :
    b5ar_04a_odBoxOk 2
      ⟨1181, 1197, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_217 :
    b5ar_04a_odBoxOk 2
      ⟨1197, 1213, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_218 :
    b5ar_04a_odBoxOk 2
      ⟨1213, 1229, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_219 :
    b5ar_04a_odBoxOk 2
      ⟨1229, 1245, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_220 :
    b5ar_04a_odBoxOk 2
      ⟨1245, 1261, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_221 :
    b5ar_04a_odBoxOk 2
      ⟨1261, 1277, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_222 :
    b5ar_04a_odBoxOk 2
      ⟨1277, 1293, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_223 :
    b5ar_04a_odBoxOk 2
      ⟨1293, 1309, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_224 :
    b5ar_04a_odBoxOk 2
      ⟨1309, 1325, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_225 :
    b5ar_04a_odBoxOk 2
      ⟨1325, 1341, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_226 :
    b5ar_04a_odBoxOk 2
      ⟨1341, 1357, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_227 :
    b5ar_04a_odBoxOk 2
      ⟨1357, 1373, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_228 :
    b5ar_04a_odBoxOk 2
      ⟨1373, 1389, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_229 :
    b5ar_04a_odBoxOk 2
      ⟨1389, 1405, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_230 :
    b5ar_04a_odBoxOk 2
      ⟨1405, 1437, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_231 :
    b5ar_04a_odBoxOk 2
      ⟨1437, 1469, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_232 :
    b5ar_04a_odBoxOk 2
      ⟨1469, 1501, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_233 :
    b5ar_04a_odBoxOk 2
      ⟨1501, 1533, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_234 :
    b5ar_04a_odBoxOk 2
      ⟨1533, 1565, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_235 :
    b5ar_04a_odBoxOk 2
      ⟨1565, 1597, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_236 :
    b5ar_04a_odBoxOk 2
      ⟨1597, 1629, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_237 :
    b5ar_04a_odBoxOk 2
      ⟨1629, 1661, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_238 :
    b5ar_04a_odBoxOk 2
      ⟨1661, 1693, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_239 :
    b5ar_04a_odBoxOk 2
      ⟨1693, 1725, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_240 :
    b5ar_04a_odBoxOk 2
      ⟨1725, 1757, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_241 :
    b5ar_04a_odBoxOk 2
      ⟨1757, 1789, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_242 :
    b5ar_04a_odBoxOk 2
      ⟨1789, 1821, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_243 :
    b5ar_04a_odBoxOk 2
      ⟨1821, 1853, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_244 :
    b5ar_04a_odBoxOk 2
      ⟨1853, 1885, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_245 :
    b5ar_04a_odBoxOk 2
      ⟨1885, 1917, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_246 :
    b5ar_04a_odBoxOk 2
      ⟨1917, 1949, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_247 :
    b5ar_04a_odBoxOk 2
      ⟨1949, 1981, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_248 :
    b5ar_04a_odBoxOk 2
      ⟨1981, 2013, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_249 :
    b5ar_04a_odBoxOk 2
      ⟨2013, 2077, 128, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_250 :
    b5ar_04a_odBoxOk 2
      ⟨2077, 2141, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_251 :
    b5ar_04a_odBoxOk 2
      ⟨2141, 2205, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_252 :
    b5ar_04a_odBoxOk 2
      ⟨2205, 2269, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_253 :
    b5ar_04a_odBoxOk 2
      ⟨2269, 2333, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_254 :
    b5ar_04a_odBoxOk 2
      ⟨2333, 2397, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_255 :
    b5ar_04a_odBoxOk 2
      ⟨2397, 2461, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_256 :
    b5ar_04a_odBoxOk 2
      ⟨2461, 2525, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_257 :
    b5ar_04a_odBoxOk 2
      ⟨2525, 2589, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_258 :
    b5ar_04a_odBoxOk 2
      ⟨2589, 2653, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_259 :
    b5ar_04a_odBoxOk 2
      ⟨2653, 2717, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_260 :
    b5ar_04a_odBoxOk 2
      ⟨2717, 2781, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_261 :
    b5ar_04a_odBoxOk 2
      ⟨2781, 2845, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_262 :
    b5ar_04a_odBoxOk 2
      ⟨2845, 2909, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_263 :
    b5ar_04a_odBoxOk 2
      ⟨2909, 2973, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_264 :
    b5ar_04a_odBoxOk 2
      ⟨2973, 3037, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_265 :
    b5ar_04a_odBoxOk 2
      ⟨3037, 3101, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_266 :
    b5ar_04a_odBoxOk 2
      ⟨3101, 3165, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_267 :
    b5ar_04a_odBoxOk 2
      ⟨3165, 3293, 128, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_268 :
    b5ar_04a_odBoxOk 2
      ⟨3293, 3421, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_269 :
    b5ar_04a_odBoxOk 2
      ⟨3421, 3549, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_270 :
    b5ar_04a_odBoxOk 2
      ⟨3549, 3677, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_271 :
    b5ar_04a_odBoxOk 2
      ⟨3677, 3805, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_272 :
    b5ar_04a_odBoxOk 2
      ⟨3805, 3933, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_273 :
    b5ar_04a_odBoxOk 2
      ⟨3933, 4061, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_274 :
    b5ar_04a_odBoxOk 2
      ⟨4061, 4189, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_275 :
    b5ar_04a_odBoxOk 2
      ⟨4189, 4317, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_276 :
    b5ar_04a_odBoxOk 2
      ⟨4317, 4445, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_277 :
    b5ar_04a_odBoxOk 2
      ⟨4445, 4573, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_278 :
    b5ar_04a_odBoxOk 2
      ⟨4573, 4701, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_279 :
    b5ar_04a_odBoxOk 2
      ⟨4701, 4829, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_280 :
    b5ar_04a_odBoxOk 2
      ⟨4829, 4957, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_281 :
    b5ar_04a_odBoxOk 2
      ⟨4957, 5085, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_282 :
    b5ar_04a_odBoxOk 2
      ⟨5085, 5213, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_283 :
    b5ar_04a_odBoxOk 2
      ⟨5213, 5341, 128, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_284 :
    b5ar_04a_odBoxOk 2
      ⟨5341, 5597, 128, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_285 :
    b5ar_04a_odBoxOk 2
      ⟨5597, 5853, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_286 :
    b5ar_04a_odBoxOk 2
      ⟨11706, 11997, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_287 :
    b5ar_04a_odBoxOk 2
      ⟨11997, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04a_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04a_pPos b5ar_04a_pNeg b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 2
      48 1
      552 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04a_pPos b5ar_04a_pNeg b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 2
      48 1
      3 1 (b5ar_04a_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_59 <|
  hr
private theorem b5ar_04a_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04a_pPos b5ar_04a_pNeg b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 2
      48 1
      657 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04a_pPos b5ar_04a_pNeg b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 2
      48 1
      552 128 (b5ar_04a_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_119 <|
  hr
private theorem b5ar_04a_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04a_pPos b5ar_04a_pNeg b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 2
      48 1
      897 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04a_pPos b5ar_04a_pNeg b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 2
      48 1
      657 128 (b5ar_04a_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_179 <|
  hr
private theorem b5ar_04a_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04a_pPos b5ar_04a_pNeg b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 2
      48 1
      1725 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04a_pPos b5ar_04a_pNeg b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 2
      48 1
      897 128 (b5ar_04a_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_239 <|
  hr
private theorem b5ar_04a_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04a_pPos b5ar_04a_pNeg b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 2
      48 1
      1725 128 b5ar_04a_od2_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04a_od2_287 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5ar_04a_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04a_pPos b5ar_04a_pNeg b5ar_04a_pPosCol b5ar_04a_pNegCol
      62124 62208 165680 165765 120000 2
      48 1
      3 1 b5ar_04a_od2_boxes = true :=
  b5ar_04a_od2_ok_s0 <|
  b5ar_04a_od2_ok_s1 <|
  b5ar_04a_od2_ok_s2 <|
  b5ar_04a_od2_ok_s3 <|
  b5ar_04a_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
