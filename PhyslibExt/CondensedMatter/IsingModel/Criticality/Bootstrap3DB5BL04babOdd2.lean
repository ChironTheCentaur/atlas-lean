/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04babCore

/-!
# Mixed Odd Chunk 2 for `[0.518225,0.5184]x[1.3835,1.383969]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `b5bl_04bab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_04bab_od2_0 :
    b5bl_04bab_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_1 :
    b5bl_04bab_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_2 :
    b5bl_04bab_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_3 :
    b5bl_04bab_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_4 :
    b5bl_04bab_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_5 :
    b5bl_04bab_odBoxOk 2
      ⟨54, 55, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_6 :
    b5bl_04bab_odBoxOk 2
      ⟨55, 56, 16, 45, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_7 :
    b5bl_04bab_odBoxOk 2
      ⟨112, 113, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_8 :
    b5bl_04bab_odBoxOk 2
      ⟨113, 114, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_9 :
    b5bl_04bab_odBoxOk 2
      ⟨114, 115, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_10 :
    b5bl_04bab_odBoxOk 2
      ⟨230, 231, 64, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_11 :
    b5bl_04bab_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_12 :
    b5bl_04bab_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_13 :
    b5bl_04bab_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_14 :
    b5bl_04bab_odBoxOk 2
      ⟨234, 235, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_15 :
    b5bl_04bab_odBoxOk 2
      ⟨235, 236, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_16 :
    b5bl_04bab_odBoxOk 2
      ⟨236, 237, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_17 :
    b5bl_04bab_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_18 :
    b5bl_04bab_odBoxOk 2
      ⟨238, 239, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_19 :
    b5bl_04bab_odBoxOk 2
      ⟨239, 240, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_20 :
    b5bl_04bab_odBoxOk 2
      ⟨240, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_21 :
    b5bl_04bab_odBoxOk 2
      ⟨241, 242, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_22 :
    b5bl_04bab_odBoxOk 2
      ⟨242, 243, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_23 :
    b5bl_04bab_odBoxOk 2
      ⟨243, 244, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_24 :
    b5bl_04bab_odBoxOk 2
      ⟨244, 245, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_25 :
    b5bl_04bab_odBoxOk 2
      ⟨245, 246, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_26 :
    b5bl_04bab_odBoxOk 2
      ⟨246, 247, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_27 :
    b5bl_04bab_odBoxOk 2
      ⟨247, 248, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_28 :
    b5bl_04bab_odBoxOk 2
      ⟨248, 249, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_29 :
    b5bl_04bab_odBoxOk 2
      ⟨249, 250, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_30 :
    b5bl_04bab_odBoxOk 2
      ⟨250, 251, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_31 :
    b5bl_04bab_odBoxOk 2
      ⟨251, 252, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_32 :
    b5bl_04bab_odBoxOk 2
      ⟨252, 253, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_33 :
    b5bl_04bab_odBoxOk 2
      ⟨253, 254, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_34 :
    b5bl_04bab_odBoxOk 2
      ⟨254, 255, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_35 :
    b5bl_04bab_odBoxOk 2
      ⟨255, 256, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_36 :
    b5bl_04bab_odBoxOk 2
      ⟨256, 257, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_37 :
    b5bl_04bab_odBoxOk 2
      ⟨257, 258, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_38 :
    b5bl_04bab_odBoxOk 2
      ⟨258, 259, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_39 :
    b5bl_04bab_odBoxOk 2
      ⟨259, 260, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_40 :
    b5bl_04bab_odBoxOk 2
      ⟨260, 261, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_41 :
    b5bl_04bab_odBoxOk 2
      ⟨261, 262, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_42 :
    b5bl_04bab_odBoxOk 2
      ⟨262, 263, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_43 :
    b5bl_04bab_odBoxOk 2
      ⟨263, 264, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_44 :
    b5bl_04bab_odBoxOk 2
      ⟨264, 265, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_45 :
    b5bl_04bab_odBoxOk 2
      ⟨265, 266, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_46 :
    b5bl_04bab_odBoxOk 2
      ⟨266, 267, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_47 :
    b5bl_04bab_odBoxOk 2
      ⟨267, 268, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_48 :
    b5bl_04bab_odBoxOk 2
      ⟨268, 269, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_49 :
    b5bl_04bab_odBoxOk 2
      ⟨269, 270, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_50 :
    b5bl_04bab_odBoxOk 2
      ⟨270, 271, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_51 :
    b5bl_04bab_odBoxOk 2
      ⟨271, 272, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_52 :
    b5bl_04bab_odBoxOk 2
      ⟨272, 273, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_53 :
    b5bl_04bab_odBoxOk 2
      ⟨546, 547, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_54 :
    b5bl_04bab_odBoxOk 2
      ⟨547, 548, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_55 :
    b5bl_04bab_odBoxOk 2
      ⟨548, 549, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_56 :
    b5bl_04bab_odBoxOk 2
      ⟨549, 550, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_57 :
    b5bl_04bab_odBoxOk 2
      ⟨550, 551, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_58 :
    b5bl_04bab_odBoxOk 2
      ⟨551, 552, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_59 :
    b5bl_04bab_odBoxOk 2
      ⟨552, 553, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_60 :
    b5bl_04bab_odBoxOk 2
      ⟨553, 554, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_61 :
    b5bl_04bab_odBoxOk 2
      ⟨554, 555, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_62 :
    b5bl_04bab_odBoxOk 2
      ⟨555, 556, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_63 :
    b5bl_04bab_odBoxOk 2
      ⟨556, 557, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_64 :
    b5bl_04bab_odBoxOk 2
      ⟨557, 558, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_65 :
    b5bl_04bab_odBoxOk 2
      ⟨558, 559, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_66 :
    b5bl_04bab_odBoxOk 2
      ⟨559, 560, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_67 :
    b5bl_04bab_odBoxOk 2
      ⟨560, 561, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_68 :
    b5bl_04bab_odBoxOk 2
      ⟨561, 562, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_69 :
    b5bl_04bab_odBoxOk 2
      ⟨562, 563, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_70 :
    b5bl_04bab_odBoxOk 2
      ⟨563, 564, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_71 :
    b5bl_04bab_odBoxOk 2
      ⟨564, 565, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_72 :
    b5bl_04bab_odBoxOk 2
      ⟨565, 566, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_73 :
    b5bl_04bab_odBoxOk 2
      ⟨566, 567, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_74 :
    b5bl_04bab_odBoxOk 2
      ⟨567, 568, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_75 :
    b5bl_04bab_odBoxOk 2
      ⟨568, 569, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_76 :
    b5bl_04bab_odBoxOk 2
      ⟨569, 570, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_77 :
    b5bl_04bab_odBoxOk 2
      ⟨570, 571, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_78 :
    b5bl_04bab_odBoxOk 2
      ⟨571, 572, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_79 :
    b5bl_04bab_odBoxOk 2
      ⟨572, 573, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_80 :
    b5bl_04bab_odBoxOk 2
      ⟨573, 574, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_81 :
    b5bl_04bab_odBoxOk 2
      ⟨574, 575, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_82 :
    b5bl_04bab_odBoxOk 2
      ⟨575, 576, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_83 :
    b5bl_04bab_odBoxOk 2
      ⟨576, 577, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_84 :
    b5bl_04bab_odBoxOk 2
      ⟨577, 578, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_85 :
    b5bl_04bab_odBoxOk 2
      ⟨578, 579, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_86 :
    b5bl_04bab_odBoxOk 2
      ⟨579, 580, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_87 :
    b5bl_04bab_odBoxOk 2
      ⟨580, 581, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_88 :
    b5bl_04bab_odBoxOk 2
      ⟨581, 582, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_89 :
    b5bl_04bab_odBoxOk 2
      ⟨582, 583, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_90 :
    b5bl_04bab_odBoxOk 2
      ⟨583, 584, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_91 :
    b5bl_04bab_odBoxOk 2
      ⟨584, 585, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_92 :
    b5bl_04bab_odBoxOk 2
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_93 :
    b5bl_04bab_odBoxOk 2
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_94 :
    b5bl_04bab_odBoxOk 2
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_95 :
    b5bl_04bab_odBoxOk 2
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_96 :
    b5bl_04bab_odBoxOk 2
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_97 :
    b5bl_04bab_odBoxOk 2
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_98 :
    b5bl_04bab_odBoxOk 2
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_99 :
    b5bl_04bab_odBoxOk 2
      ⟨592, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_100 :
    b5bl_04bab_odBoxOk 2
      ⟨593, 594, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_101 :
    b5bl_04bab_odBoxOk 2
      ⟨594, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_102 :
    b5bl_04bab_odBoxOk 2
      ⟨595, 596, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_103 :
    b5bl_04bab_odBoxOk 2
      ⟨596, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_104 :
    b5bl_04bab_odBoxOk 2
      ⟨597, 598, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_105 :
    b5bl_04bab_odBoxOk 2
      ⟨598, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_106 :
    b5bl_04bab_odBoxOk 2
      ⟨599, 600, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_107 :
    b5bl_04bab_odBoxOk 2
      ⟨600, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_108 :
    b5bl_04bab_odBoxOk 2
      ⟨601, 602, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_109 :
    b5bl_04bab_odBoxOk 2
      ⟨301, 302, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_110 :
    b5bl_04bab_odBoxOk 2
      ⟨302, 303, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_111 :
    b5bl_04bab_odBoxOk 2
      ⟨303, 304, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_112 :
    b5bl_04bab_odBoxOk 2
      ⟨304, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_113 :
    b5bl_04bab_odBoxOk 2
      ⟨305, 306, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_114 :
    b5bl_04bab_odBoxOk 2
      ⟨306, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_115 :
    b5bl_04bab_odBoxOk 2
      ⟨307, 308, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_116 :
    b5bl_04bab_odBoxOk 2
      ⟨308, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_117 :
    b5bl_04bab_odBoxOk 2
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_118 :
    b5bl_04bab_odBoxOk 2
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_119 :
    b5bl_04bab_odBoxOk 2
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_120 :
    b5bl_04bab_odBoxOk 2
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_121 :
    b5bl_04bab_odBoxOk 2
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_122 :
    b5bl_04bab_odBoxOk 2
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_123 :
    b5bl_04bab_odBoxOk 2
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_124 :
    b5bl_04bab_odBoxOk 2
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_125 :
    b5bl_04bab_odBoxOk 2
      ⟨317, 318, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_126 :
    b5bl_04bab_odBoxOk 2
      ⟨318, 319, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_127 :
    b5bl_04bab_odBoxOk 2
      ⟨319, 320, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_128 :
    b5bl_04bab_odBoxOk 2
      ⟨320, 321, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_129 :
    b5bl_04bab_odBoxOk 2
      ⟨321, 322, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_130 :
    b5bl_04bab_odBoxOk 2
      ⟨322, 323, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_131 :
    b5bl_04bab_odBoxOk 2
      ⟨323, 324, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_132 :
    b5bl_04bab_odBoxOk 2
      ⟨324, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_133 :
    b5bl_04bab_odBoxOk 2
      ⟨325, 326, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_134 :
    b5bl_04bab_odBoxOk 2
      ⟨326, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_135 :
    b5bl_04bab_odBoxOk 2
      ⟨327, 328, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_136 :
    b5bl_04bab_odBoxOk 2
      ⟨164, 165, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_137 :
    b5bl_04bab_odBoxOk 2
      ⟨165, 166, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_138 :
    b5bl_04bab_odBoxOk 2
      ⟨166, 167, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_139 :
    b5bl_04bab_odBoxOk 2
      ⟨167, 168, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_140 :
    b5bl_04bab_odBoxOk 2
      ⟨168, 169, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_141 :
    b5bl_04bab_odBoxOk 2
      ⟨169, 170, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_142 :
    b5bl_04bab_odBoxOk 2
      ⟨170, 171, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_143 :
    b5bl_04bab_odBoxOk 2
      ⟨171, 172, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_144 :
    b5bl_04bab_odBoxOk 2
      ⟨172, 173, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_145 :
    b5bl_04bab_odBoxOk 2
      ⟨173, 174, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_146 :
    b5bl_04bab_odBoxOk 2
      ⟨174, 175, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_147 :
    b5bl_04bab_odBoxOk 2
      ⟨175, 176, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_148 :
    b5bl_04bab_odBoxOk 2
      ⟨176, 177, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_149 :
    b5bl_04bab_odBoxOk 2
      ⟨177, 178, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_150 :
    b5bl_04bab_odBoxOk 2
      ⟨178, 179, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_151 :
    b5bl_04bab_odBoxOk 2
      ⟨179, 180, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_152 :
    b5bl_04bab_odBoxOk 2
      ⟨180, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_153 :
    b5bl_04bab_odBoxOk 2
      ⟨181, 182, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_154 :
    b5bl_04bab_odBoxOk 2
      ⟨182, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_155 :
    b5bl_04bab_odBoxOk 2
      ⟨183, 184, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_156 :
    b5bl_04bab_odBoxOk 2
      ⟨184, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_157 :
    b5bl_04bab_odBoxOk 2
      ⟨185, 186, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_158 :
    b5bl_04bab_odBoxOk 2
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_159 :
    b5bl_04bab_odBoxOk 2
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_160 :
    b5bl_04bab_odBoxOk 2
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_161 :
    b5bl_04bab_odBoxOk 2
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_162 :
    b5bl_04bab_odBoxOk 2
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_163 :
    b5bl_04bab_odBoxOk 2
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_164 :
    b5bl_04bab_odBoxOk 2
      ⟨192, 193, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_165 :
    b5bl_04bab_odBoxOk 2
      ⟨193, 194, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_166 :
    b5bl_04bab_odBoxOk 2
      ⟨194, 195, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_167 :
    b5bl_04bab_odBoxOk 2
      ⟨195, 196, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_168 :
    b5bl_04bab_odBoxOk 2
      ⟨196, 197, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_169 :
    b5bl_04bab_odBoxOk 2
      ⟨197, 198, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_170 :
    b5bl_04bab_odBoxOk 2
      ⟨198, 199, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_171 :
    b5bl_04bab_odBoxOk 2
      ⟨199, 200, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_172 :
    b5bl_04bab_odBoxOk 2
      ⟨200, 201, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_173 :
    b5bl_04bab_odBoxOk 2
      ⟨201, 202, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_174 :
    b5bl_04bab_odBoxOk 2
      ⟨202, 203, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_175 :
    b5bl_04bab_odBoxOk 2
      ⟨203, 204, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_176 :
    b5bl_04bab_odBoxOk 2
      ⟨408, 409, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_177 :
    b5bl_04bab_odBoxOk 2
      ⟨409, 410, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_178 :
    b5bl_04bab_odBoxOk 2
      ⟨410, 411, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_179 :
    b5bl_04bab_odBoxOk 2
      ⟨411, 412, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_180 :
    b5bl_04bab_odBoxOk 2
      ⟨412, 413, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_181 :
    b5bl_04bab_odBoxOk 2
      ⟨413, 414, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_182 :
    b5bl_04bab_odBoxOk 2
      ⟨414, 415, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_183 :
    b5bl_04bab_odBoxOk 2
      ⟨415, 416, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_184 :
    b5bl_04bab_odBoxOk 2
      ⟨416, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_185 :
    b5bl_04bab_odBoxOk 2
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_186 :
    b5bl_04bab_odBoxOk 2
      ⟨418, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_187 :
    b5bl_04bab_odBoxOk 2
      ⟨419, 420, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_188 :
    b5bl_04bab_odBoxOk 2
      ⟨420, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_189 :
    b5bl_04bab_odBoxOk 2
      ⟨421, 422, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_190 :
    b5bl_04bab_odBoxOk 2
      ⟨422, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_191 :
    b5bl_04bab_odBoxOk 2
      ⟨423, 424, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_192 :
    b5bl_04bab_odBoxOk 2
      ⟨424, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_193 :
    b5bl_04bab_odBoxOk 2
      ⟨425, 426, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_194 :
    b5bl_04bab_odBoxOk 2
      ⟨426, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_195 :
    b5bl_04bab_odBoxOk 2
      ⟨427, 428, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_196 :
    b5bl_04bab_odBoxOk 2
      ⟨428, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_197 :
    b5bl_04bab_odBoxOk 2
      ⟨429, 430, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_198 :
    b5bl_04bab_odBoxOk 2
      ⟨430, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_199 :
    b5bl_04bab_odBoxOk 2
      ⟨431, 432, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_200 :
    b5bl_04bab_odBoxOk 2
      ⟨432, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_201 :
    b5bl_04bab_odBoxOk 2
      ⟨433, 434, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_202 :
    b5bl_04bab_odBoxOk 2
      ⟨434, 435, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_203 :
    b5bl_04bab_odBoxOk 2
      ⟨435, 436, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_204 :
    b5bl_04bab_odBoxOk 2
      ⟨436, 437, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_205 :
    b5bl_04bab_odBoxOk 2
      ⟨437, 438, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_206 :
    b5bl_04bab_odBoxOk 2
      ⟨438, 439, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_207 :
    b5bl_04bab_odBoxOk 2
      ⟨439, 440, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_208 :
    b5bl_04bab_odBoxOk 2
      ⟨220, 221, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_209 :
    b5bl_04bab_odBoxOk 2
      ⟨221, 222, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_210 :
    b5bl_04bab_odBoxOk 2
      ⟨222, 223, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_211 :
    b5bl_04bab_odBoxOk 2
      ⟨223, 224, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_212 :
    b5bl_04bab_odBoxOk 2
      ⟨224, 225, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_213 :
    b5bl_04bab_odBoxOk 2
      ⟨225, 226, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_214 :
    b5bl_04bab_odBoxOk 2
      ⟨226, 227, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_215 :
    b5bl_04bab_odBoxOk 2
      ⟨227, 228, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_216 :
    b5bl_04bab_odBoxOk 2
      ⟨228, 229, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_217 :
    b5bl_04bab_odBoxOk 2
      ⟨229, 230, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_218 :
    b5bl_04bab_odBoxOk 2
      ⟨230, 231, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_219 :
    b5bl_04bab_odBoxOk 2
      ⟨231, 232, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_220 :
    b5bl_04bab_odBoxOk 2
      ⟨232, 233, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_221 :
    b5bl_04bab_odBoxOk 2
      ⟨233, 234, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_222 :
    b5bl_04bab_odBoxOk 2
      ⟨234, 235, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_223 :
    b5bl_04bab_odBoxOk 2
      ⟨235, 236, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_224 :
    b5bl_04bab_odBoxOk 2
      ⟨236, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_225 :
    b5bl_04bab_odBoxOk 2
      ⟨237, 238, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_226 :
    b5bl_04bab_odBoxOk 2
      ⟨238, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_227 :
    b5bl_04bab_odBoxOk 2
      ⟨239, 240, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_228 :
    b5bl_04bab_odBoxOk 2
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_229 :
    b5bl_04bab_odBoxOk 2
      ⟨121, 122, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_230 :
    b5bl_04bab_odBoxOk 2
      ⟨122, 123, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_231 :
    b5bl_04bab_odBoxOk 2
      ⟨123, 124, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_232 :
    b5bl_04bab_odBoxOk 2
      ⟨124, 125, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_233 :
    b5bl_04bab_odBoxOk 2
      ⟨125, 126, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_234 :
    b5bl_04bab_odBoxOk 2
      ⟨126, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_235 :
    b5bl_04bab_odBoxOk 2
      ⟨127, 128, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_236 :
    b5bl_04bab_odBoxOk 2
      ⟨128, 129, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_237 :
    b5bl_04bab_odBoxOk 2
      ⟨129, 130, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_238 :
    b5bl_04bab_odBoxOk 2
      ⟨130, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_239 :
    b5bl_04bab_odBoxOk 2
      ⟨131, 132, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_240 :
    b5bl_04bab_odBoxOk 2
      ⟨132, 133, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_241 :
    b5bl_04bab_odBoxOk 2
      ⟨133, 134, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_242 :
    b5bl_04bab_odBoxOk 2
      ⟨134, 135, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_243 :
    b5bl_04bab_odBoxOk 2
      ⟨135, 136, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_244 :
    b5bl_04bab_odBoxOk 2
      ⟨136, 137, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_245 :
    b5bl_04bab_odBoxOk 2
      ⟨137, 138, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_246 :
    b5bl_04bab_odBoxOk 2
      ⟨69, 70, 8, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_247 :
    b5bl_04bab_odBoxOk 2
      ⟨70, 71, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_248 :
    b5bl_04bab_odBoxOk 2
      ⟨71, 72, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_249 :
    b5bl_04bab_odBoxOk 2
      ⟨72, 73, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_250 :
    b5bl_04bab_odBoxOk 2
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_251 :
    b5bl_04bab_odBoxOk 2
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_252 :
    b5bl_04bab_odBoxOk 2
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_253 :
    b5bl_04bab_odBoxOk 2
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_254 :
    b5bl_04bab_odBoxOk 2
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_255 :
    b5bl_04bab_odBoxOk 2
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_256 :
    b5bl_04bab_odBoxOk 2
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_257 :
    b5bl_04bab_odBoxOk 2
      ⟨80, 81, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_258 :
    b5bl_04bab_odBoxOk 2
      ⟨81, 82, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_259 :
    b5bl_04bab_odBoxOk 2
      ⟨82, 83, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_260 :
    b5bl_04bab_odBoxOk 2
      ⟨83, 84, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_261 :
    b5bl_04bab_odBoxOk 2
      ⟨84, 85, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_262 :
    b5bl_04bab_odBoxOk 2
      ⟨85, 86, 8, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_263 :
    b5bl_04bab_odBoxOk 2
      ⟨86, 87, 8, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_264 :
    b5bl_04bab_odBoxOk 2
      ⟨87, 88, 8, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_265 :
    b5bl_04bab_odBoxOk 2
      ⟨44, 45, 4, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_266 :
    b5bl_04bab_odBoxOk 2
      ⟨45, 46, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_267 :
    b5bl_04bab_odBoxOk 2
      ⟨46, 47, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_268 :
    b5bl_04bab_odBoxOk 2
      ⟨47, 48, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_269 :
    b5bl_04bab_odBoxOk 2
      ⟨48, 49, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_270 :
    b5bl_04bab_odBoxOk 2
      ⟨49, 50, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_271 :
    b5bl_04bab_odBoxOk 2
      ⟨50, 51, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_272 :
    b5bl_04bab_odBoxOk 2
      ⟨51, 52, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_273 :
    b5bl_04bab_odBoxOk 2
      ⟨52, 53, 4, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_274 :
    b5bl_04bab_odBoxOk 2
      ⟨53, 54, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_275 :
    b5bl_04bab_odBoxOk 2
      ⟨54, 55, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_276 :
    b5bl_04bab_odBoxOk 2
      ⟨55, 56, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_277 :
    b5bl_04bab_odBoxOk 2
      ⟨56, 57, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_278 :
    b5bl_04bab_odBoxOk 2
      ⟨57, 58, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_279 :
    b5bl_04bab_odBoxOk 2
      ⟨58, 59, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_280 :
    b5bl_04bab_odBoxOk 2
      ⟨59, 60, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_281 :
    b5bl_04bab_odBoxOk 2
      ⟨60, 61, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_282 :
    b5bl_04bab_odBoxOk 2
      ⟨61, 62, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_283 :
    b5bl_04bab_odBoxOk 2
      ⟨62, 63, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_284 :
    b5bl_04bab_odBoxOk 2
      ⟨63, 65, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_285 :
    b5bl_04bab_odBoxOk 2
      ⟨65, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_286 :
    b5bl_04bab_odBoxOk 2
      ⟨67, 69, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_287 :
    b5bl_04bab_odBoxOk 2
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_288 :
    b5bl_04bab_odBoxOk 2
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_289 :
    b5bl_04bab_odBoxOk 2
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_290 :
    b5bl_04bab_odBoxOk 2
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_291 :
    b5bl_04bab_odBoxOk 2
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_292 :
    b5bl_04bab_odBoxOk 2
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_293 :
    b5bl_04bab_odBoxOk 2
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_294 :
    b5bl_04bab_odBoxOk 2
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_295 :
    b5bl_04bab_odBoxOk 2
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_296 :
    b5bl_04bab_odBoxOk 2
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_297 :
    b5bl_04bab_odBoxOk 2
      ⟨89, 91, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_298 :
    b5bl_04bab_odBoxOk 2
      ⟨91, 93, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_299 :
    b5bl_04bab_odBoxOk 2
      ⟨93, 95, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_300 :
    b5bl_04bab_odBoxOk 2
      ⟨95, 97, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_301 :
    b5bl_04bab_odBoxOk 2
      ⟨97, 99, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_302 :
    b5bl_04bab_odBoxOk 2
      ⟨99, 101, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_303 :
    b5bl_04bab_odBoxOk 2
      ⟨101, 105, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_304 :
    b5bl_04bab_odBoxOk 2
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_305 :
    b5bl_04bab_odBoxOk 2
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_306 :
    b5bl_04bab_odBoxOk 2
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_307 :
    b5bl_04bab_odBoxOk 2
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_308 :
    b5bl_04bab_odBoxOk 2
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_309 :
    b5bl_04bab_odBoxOk 2
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_310 :
    b5bl_04bab_odBoxOk 2
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_311 :
    b5bl_04bab_odBoxOk 2
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_312 :
    b5bl_04bab_odBoxOk 2
      ⟨137, 141, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_313 :
    b5bl_04bab_odBoxOk 2
      ⟨141, 145, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_314 :
    b5bl_04bab_odBoxOk 2
      ⟨145, 149, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_315 :
    b5bl_04bab_odBoxOk 2
      ⟨149, 153, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_316 :
    b5bl_04bab_odBoxOk 2
      ⟨153, 157, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_317 :
    b5bl_04bab_odBoxOk 2
      ⟨157, 161, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_318 :
    b5bl_04bab_odBoxOk 2
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_319 :
    b5bl_04bab_odBoxOk 2
      ⟨165, 169, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_320 :
    b5bl_04bab_odBoxOk 2
      ⟨169, 173, 4, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_321 :
    b5bl_04bab_odBoxOk 2
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_322 :
    b5bl_04bab_odBoxOk 2
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_323 :
    b5bl_04bab_odBoxOk 2
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04bab_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 2
      48 1
      553 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 2
      48 1
      3 1 (b5bl_04bab_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_59 <|
  hr
private theorem b5bl_04bab_od2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 2
      48 1
      312 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 2
      48 1
      553 128 (b5bl_04bab_od2_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_119 <|
  hr
private theorem b5bl_04bab_od2_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 2
      48 1
      412 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 2
      48 1
      312 64 (b5bl_04bab_od2_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_179 <|
  hr
private theorem b5bl_04bab_od2_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 2
      48 1
      132 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 2
      48 1
      412 64 (b5bl_04bab_od2_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_239 <|
  hr
private theorem b5bl_04bab_od2_ok_s4 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 2
      48 1
      95 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 2
      48 1
      132 16 (b5bl_04bab_od2_boxes_c4 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_283 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_284 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_285 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_286 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_287 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_288 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_289 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_290 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_291 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_292 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_293 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_294 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_295 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_296 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_297 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_298 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_299 <|
  hr
private theorem b5bl_04bab_od2_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 2
      48 1
      95 4 b5bl_04bab_od2_boxes_c5 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_300 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_301 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_302 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_303 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_304 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_305 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_306 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_307 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_308 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_309 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_310 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_311 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_312 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_313 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_314 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_315 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_316 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_317 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_318 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_319 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_320 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_321 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_322 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04bab_od2_323 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bl_04bab_od2_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04bab_pPos b5bl_04bab_pNeg b5bl_04bab_pPosCol b5bl_04bab_pNegCol
      82916 82944 221360 221435 160000 2
      48 1
      3 1 b5bl_04bab_od2_boxes = true :=
  b5bl_04bab_od2_ok_s0 <|
  b5bl_04bab_od2_ok_s1 <|
  b5bl_04bab_od2_ok_s2 <|
  b5bl_04bab_od2_ok_s3 <|
  b5bl_04bab_od2_ok_s4 <|
  b5bl_04bab_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
