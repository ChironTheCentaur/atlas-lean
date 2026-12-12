/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06U01baCore

/-!
# Mixed Odd Chunk 3 for `[0.5165,0.51675]x[1.396,1.3965]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t06u_01ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06u_01ba_od3_0 :
    m9t06u_01ba_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_1 :
    m9t06u_01ba_odBoxOk 3
      ⟨257, 259, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_2 :
    m9t06u_01ba_odBoxOk 3
      ⟨259, 261, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_3 :
    m9t06u_01ba_odBoxOk 3
      ⟨261, 263, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_4 :
    m9t06u_01ba_odBoxOk 3
      ⟨263, 265, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_5 :
    m9t06u_01ba_odBoxOk 3
      ⟨265, 267, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_6 :
    m9t06u_01ba_odBoxOk 3
      ⟨267, 269, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_7 :
    m9t06u_01ba_odBoxOk 3
      ⟨269, 271, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_8 :
    m9t06u_01ba_odBoxOk 3
      ⟨271, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_9 :
    m9t06u_01ba_odBoxOk 3
      ⟨273, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_10 :
    m9t06u_01ba_odBoxOk 3
      ⟨275, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_11 :
    m9t06u_01ba_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_12 :
    m9t06u_01ba_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_13 :
    m9t06u_01ba_odBoxOk 3
      ⟨281, 283, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_14 :
    m9t06u_01ba_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_15 :
    m9t06u_01ba_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_16 :
    m9t06u_01ba_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_17 :
    m9t06u_01ba_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_18 :
    m9t06u_01ba_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_19 :
    m9t06u_01ba_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_20 :
    m9t06u_01ba_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_21 :
    m9t06u_01ba_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_22 :
    m9t06u_01ba_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_23 :
    m9t06u_01ba_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_24 :
    m9t06u_01ba_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_25 :
    m9t06u_01ba_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_26 :
    m9t06u_01ba_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_27 :
    m9t06u_01ba_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_28 :
    m9t06u_01ba_odBoxOk 3
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_29 :
    m9t06u_01ba_odBoxOk 3
      ⟨586, 587, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_30 :
    m9t06u_01ba_odBoxOk 3
      ⟨587, 588, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_31 :
    m9t06u_01ba_odBoxOk 3
      ⟨588, 589, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_32 :
    m9t06u_01ba_odBoxOk 3
      ⟨589, 590, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_33 :
    m9t06u_01ba_odBoxOk 3
      ⟨590, 591, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_34 :
    m9t06u_01ba_odBoxOk 3
      ⟨591, 592, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_35 :
    m9t06u_01ba_odBoxOk 3
      ⟨592, 593, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_36 :
    m9t06u_01ba_odBoxOk 3
      ⟨593, 594, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_37 :
    m9t06u_01ba_odBoxOk 3
      ⟨594, 595, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_38 :
    m9t06u_01ba_odBoxOk 3
      ⟨595, 596, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_39 :
    m9t06u_01ba_odBoxOk 3
      ⟨596, 597, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_40 :
    m9t06u_01ba_odBoxOk 3
      ⟨597, 598, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_41 :
    m9t06u_01ba_odBoxOk 3
      ⟨598, 599, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_42 :
    m9t06u_01ba_odBoxOk 3
      ⟨599, 600, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_43 :
    m9t06u_01ba_odBoxOk 3
      ⟨600, 601, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_44 :
    m9t06u_01ba_odBoxOk 3
      ⟨601, 602, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_45 :
    m9t06u_01ba_odBoxOk 3
      ⟨602, 603, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_46 :
    m9t06u_01ba_odBoxOk 3
      ⟨603, 604, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_47 :
    m9t06u_01ba_odBoxOk 3
      ⟨604, 605, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_48 :
    m9t06u_01ba_odBoxOk 3
      ⟨605, 606, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_49 :
    m9t06u_01ba_odBoxOk 3
      ⟨606, 607, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_50 :
    m9t06u_01ba_odBoxOk 3
      ⟨607, 608, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_51 :
    m9t06u_01ba_odBoxOk 3
      ⟨608, 609, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_52 :
    m9t06u_01ba_odBoxOk 3
      ⟨609, 610, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_53 :
    m9t06u_01ba_odBoxOk 3
      ⟨610, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_54 :
    m9t06u_01ba_odBoxOk 3
      ⟨611, 612, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_55 :
    m9t06u_01ba_odBoxOk 3
      ⟨306, 307, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_56 :
    m9t06u_01ba_odBoxOk 3
      ⟨307, 308, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_57 :
    m9t06u_01ba_odBoxOk 3
      ⟨308, 309, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_58 :
    m9t06u_01ba_odBoxOk 3
      ⟨309, 310, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_59 :
    m9t06u_01ba_odBoxOk 3
      ⟨310, 311, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_60 :
    m9t06u_01ba_odBoxOk 3
      ⟨311, 312, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_61 :
    m9t06u_01ba_odBoxOk 3
      ⟨312, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_62 :
    m9t06u_01ba_odBoxOk 3
      ⟨313, 314, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_63 :
    m9t06u_01ba_odBoxOk 3
      ⟨314, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_64 :
    m9t06u_01ba_odBoxOk 3
      ⟨315, 316, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_65 :
    m9t06u_01ba_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_66 :
    m9t06u_01ba_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_67 :
    m9t06u_01ba_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_68 :
    m9t06u_01ba_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_69 :
    m9t06u_01ba_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_70 :
    m9t06u_01ba_odBoxOk 3
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_71 :
    m9t06u_01ba_odBoxOk 3
      ⟨161, 162, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_72 :
    m9t06u_01ba_odBoxOk 3
      ⟨162, 163, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_73 :
    m9t06u_01ba_odBoxOk 3
      ⟨163, 164, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_74 :
    m9t06u_01ba_odBoxOk 3
      ⟨164, 165, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_75 :
    m9t06u_01ba_odBoxOk 3
      ⟨165, 166, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_76 :
    m9t06u_01ba_odBoxOk 3
      ⟨166, 167, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_77 :
    m9t06u_01ba_odBoxOk 3
      ⟨167, 168, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_78 :
    m9t06u_01ba_odBoxOk 3
      ⟨168, 169, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_79 :
    m9t06u_01ba_odBoxOk 3
      ⟨169, 170, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_80 :
    m9t06u_01ba_odBoxOk 3
      ⟨170, 171, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_81 :
    m9t06u_01ba_odBoxOk 3
      ⟨171, 172, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_82 :
    m9t06u_01ba_odBoxOk 3
      ⟨172, 173, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_83 :
    m9t06u_01ba_odBoxOk 3
      ⟨173, 174, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_84 :
    m9t06u_01ba_odBoxOk 3
      ⟨174, 175, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_85 :
    m9t06u_01ba_odBoxOk 3
      ⟨175, 176, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_86 :
    m9t06u_01ba_odBoxOk 3
      ⟨176, 177, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_87 :
    m9t06u_01ba_odBoxOk 3
      ⟨177, 178, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_88 :
    m9t06u_01ba_odBoxOk 3
      ⟨178, 179, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_89 :
    m9t06u_01ba_odBoxOk 3
      ⟨179, 180, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_90 :
    m9t06u_01ba_odBoxOk 3
      ⟨180, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_91 :
    m9t06u_01ba_odBoxOk 3
      ⟨181, 182, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_92 :
    m9t06u_01ba_odBoxOk 3
      ⟨182, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_93 :
    m9t06u_01ba_odBoxOk 3
      ⟨183, 184, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_94 :
    m9t06u_01ba_odBoxOk 3
      ⟨184, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_95 :
    m9t06u_01ba_odBoxOk 3
      ⟨185, 186, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_96 :
    m9t06u_01ba_odBoxOk 3
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_97 :
    m9t06u_01ba_odBoxOk 3
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_98 :
    m9t06u_01ba_odBoxOk 3
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_99 :
    m9t06u_01ba_odBoxOk 3
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_100 :
    m9t06u_01ba_odBoxOk 3
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_101 :
    m9t06u_01ba_odBoxOk 3
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_102 :
    m9t06u_01ba_odBoxOk 3
      ⟨192, 193, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_103 :
    m9t06u_01ba_odBoxOk 3
      ⟨193, 194, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_104 :
    m9t06u_01ba_odBoxOk 3
      ⟨194, 195, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_105 :
    m9t06u_01ba_odBoxOk 3
      ⟨195, 196, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_106 :
    m9t06u_01ba_odBoxOk 3
      ⟨196, 197, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_107 :
    m9t06u_01ba_odBoxOk 3
      ⟨197, 198, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_108 :
    m9t06u_01ba_odBoxOk 3
      ⟨198, 199, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_109 :
    m9t06u_01ba_odBoxOk 3
      ⟨199, 200, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_110 :
    m9t06u_01ba_odBoxOk 3
      ⟨200, 201, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_111 :
    m9t06u_01ba_odBoxOk 3
      ⟨201, 202, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_112 :
    m9t06u_01ba_odBoxOk 3
      ⟨202, 203, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_113 :
    m9t06u_01ba_odBoxOk 3
      ⟨203, 204, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_114 :
    m9t06u_01ba_odBoxOk 3
      ⟨204, 205, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_115 :
    m9t06u_01ba_odBoxOk 3
      ⟨205, 206, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_116 :
    m9t06u_01ba_odBoxOk 3
      ⟨206, 207, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_117 :
    m9t06u_01ba_odBoxOk 3
      ⟨207, 208, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_118 :
    m9t06u_01ba_odBoxOk 3
      ⟨208, 209, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_119 :
    m9t06u_01ba_odBoxOk 3
      ⟨209, 210, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_120 :
    m9t06u_01ba_odBoxOk 3
      ⟨210, 211, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_121 :
    m9t06u_01ba_odBoxOk 3
      ⟨211, 212, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_122 :
    m9t06u_01ba_odBoxOk 3
      ⟨212, 213, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_123 :
    m9t06u_01ba_odBoxOk 3
      ⟨213, 214, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_124 :
    m9t06u_01ba_odBoxOk 3
      ⟨214, 215, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_125 :
    m9t06u_01ba_odBoxOk 3
      ⟨215, 216, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_126 :
    m9t06u_01ba_odBoxOk 3
      ⟨216, 217, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_127 :
    m9t06u_01ba_odBoxOk 3
      ⟨217, 218, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_128 :
    m9t06u_01ba_odBoxOk 3
      ⟨218, 219, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_129 :
    m9t06u_01ba_odBoxOk 3
      ⟨219, 220, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_130 :
    m9t06u_01ba_odBoxOk 3
      ⟨220, 221, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_131 :
    m9t06u_01ba_odBoxOk 3
      ⟨221, 222, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_132 :
    m9t06u_01ba_odBoxOk 3
      ⟨222, 223, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_133 :
    m9t06u_01ba_odBoxOk 3
      ⟨223, 224, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_134 :
    m9t06u_01ba_odBoxOk 3
      ⟨224, 225, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_135 :
    m9t06u_01ba_odBoxOk 3
      ⟨225, 226, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_136 :
    m9t06u_01ba_odBoxOk 3
      ⟨226, 227, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_137 :
    m9t06u_01ba_odBoxOk 3
      ⟨227, 228, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_138 :
    m9t06u_01ba_odBoxOk 3
      ⟨228, 229, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_139 :
    m9t06u_01ba_odBoxOk 3
      ⟨229, 230, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_140 :
    m9t06u_01ba_odBoxOk 3
      ⟨230, 231, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_141 :
    m9t06u_01ba_odBoxOk 3
      ⟨231, 232, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_142 :
    m9t06u_01ba_odBoxOk 3
      ⟨232, 233, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_143 :
    m9t06u_01ba_odBoxOk 3
      ⟨233, 234, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_144 :
    m9t06u_01ba_odBoxOk 3
      ⟨234, 235, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_145 :
    m9t06u_01ba_odBoxOk 3
      ⟨235, 236, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_146 :
    m9t06u_01ba_odBoxOk 3
      ⟨236, 237, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_147 :
    m9t06u_01ba_odBoxOk 3
      ⟨237, 238, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_148 :
    m9t06u_01ba_odBoxOk 3
      ⟨238, 239, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_149 :
    m9t06u_01ba_odBoxOk 3
      ⟨239, 240, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_150 :
    m9t06u_01ba_odBoxOk 3
      ⟨240, 241, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_151 :
    m9t06u_01ba_odBoxOk 3
      ⟨241, 242, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_152 :
    m9t06u_01ba_odBoxOk 3
      ⟨242, 243, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_153 :
    m9t06u_01ba_odBoxOk 3
      ⟨243, 244, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_154 :
    m9t06u_01ba_odBoxOk 3
      ⟨244, 245, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_155 :
    m9t06u_01ba_odBoxOk 3
      ⟨245, 246, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_156 :
    m9t06u_01ba_odBoxOk 3
      ⟨246, 247, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_157 :
    m9t06u_01ba_odBoxOk 3
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_158 :
    m9t06u_01ba_odBoxOk 3
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_159 :
    m9t06u_01ba_odBoxOk 3
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_160 :
    m9t06u_01ba_odBoxOk 3
      ⟨250, 251, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_161 :
    m9t06u_01ba_odBoxOk 3
      ⟨251, 252, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_162 :
    m9t06u_01ba_odBoxOk 3
      ⟨252, 253, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_163 :
    m9t06u_01ba_odBoxOk 3
      ⟨253, 254, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_164 :
    m9t06u_01ba_odBoxOk 3
      ⟨254, 255, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_165 :
    m9t06u_01ba_odBoxOk 3
      ⟨255, 256, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_166 :
    m9t06u_01ba_odBoxOk 3
      ⟨256, 257, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_167 :
    m9t06u_01ba_odBoxOk 3
      ⟨257, 258, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_168 :
    m9t06u_01ba_odBoxOk 3
      ⟨258, 259, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_169 :
    m9t06u_01ba_odBoxOk 3
      ⟨259, 260, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_170 :
    m9t06u_01ba_odBoxOk 3
      ⟨260, 261, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_171 :
    m9t06u_01ba_odBoxOk 3
      ⟨261, 262, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_172 :
    m9t06u_01ba_odBoxOk 3
      ⟨262, 263, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_173 :
    m9t06u_01ba_odBoxOk 3
      ⟨263, 264, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_174 :
    m9t06u_01ba_odBoxOk 3
      ⟨264, 265, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_175 :
    m9t06u_01ba_odBoxOk 3
      ⟨265, 266, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_176 :
    m9t06u_01ba_odBoxOk 3
      ⟨266, 267, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_177 :
    m9t06u_01ba_odBoxOk 3
      ⟨267, 268, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_178 :
    m9t06u_01ba_odBoxOk 3
      ⟨268, 269, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_179 :
    m9t06u_01ba_odBoxOk 3
      ⟨269, 270, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_180 :
    m9t06u_01ba_odBoxOk 3
      ⟨270, 271, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_181 :
    m9t06u_01ba_odBoxOk 3
      ⟨271, 272, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_182 :
    m9t06u_01ba_odBoxOk 3
      ⟨272, 273, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_183 :
    m9t06u_01ba_odBoxOk 3
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_184 :
    m9t06u_01ba_odBoxOk 3
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_185 :
    m9t06u_01ba_odBoxOk 3
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_186 :
    m9t06u_01ba_odBoxOk 3
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_187 :
    m9t06u_01ba_odBoxOk 3
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_188 :
    m9t06u_01ba_odBoxOk 3
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_189 :
    m9t06u_01ba_odBoxOk 3
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_190 :
    m9t06u_01ba_odBoxOk 3
      ⟨280, 281, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_191 :
    m9t06u_01ba_odBoxOk 3
      ⟨281, 282, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_192 :
    m9t06u_01ba_odBoxOk 3
      ⟨282, 283, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_193 :
    m9t06u_01ba_odBoxOk 3
      ⟨283, 284, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_194 :
    m9t06u_01ba_odBoxOk 3
      ⟨284, 285, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_195 :
    m9t06u_01ba_odBoxOk 3
      ⟨285, 286, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_196 :
    m9t06u_01ba_odBoxOk 3
      ⟨286, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_197 :
    m9t06u_01ba_odBoxOk 3
      ⟨287, 288, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_198 :
    m9t06u_01ba_odBoxOk 3
      ⟨288, 289, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_199 :
    m9t06u_01ba_odBoxOk 3
      ⟨289, 290, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_200 :
    m9t06u_01ba_odBoxOk 3
      ⟨290, 291, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_201 :
    m9t06u_01ba_odBoxOk 3
      ⟨291, 292, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_202 :
    m9t06u_01ba_odBoxOk 3
      ⟨146, 147, 16, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_203 :
    m9t06u_01ba_odBoxOk 3
      ⟨147, 148, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_204 :
    m9t06u_01ba_odBoxOk 3
      ⟨148, 149, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_205 :
    m9t06u_01ba_odBoxOk 3
      ⟨149, 150, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_206 :
    m9t06u_01ba_odBoxOk 3
      ⟨150, 151, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_207 :
    m9t06u_01ba_odBoxOk 3
      ⟨151, 152, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_208 :
    m9t06u_01ba_odBoxOk 3
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_209 :
    m9t06u_01ba_odBoxOk 3
      ⟨153, 154, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_210 :
    m9t06u_01ba_odBoxOk 3
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_211 :
    m9t06u_01ba_odBoxOk 3
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_212 :
    m9t06u_01ba_odBoxOk 3
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_213 :
    m9t06u_01ba_odBoxOk 3
      ⟨157, 158, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_214 :
    m9t06u_01ba_odBoxOk 3
      ⟨158, 159, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_215 :
    m9t06u_01ba_odBoxOk 3
      ⟨159, 160, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_216 :
    m9t06u_01ba_odBoxOk 3
      ⟨160, 161, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_217 :
    m9t06u_01ba_odBoxOk 3
      ⟨161, 162, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_218 :
    m9t06u_01ba_odBoxOk 3
      ⟨162, 163, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_219 :
    m9t06u_01ba_odBoxOk 3
      ⟨163, 164, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_220 :
    m9t06u_01ba_odBoxOk 3
      ⟨164, 165, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_221 :
    m9t06u_01ba_odBoxOk 3
      ⟨165, 167, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_222 :
    m9t06u_01ba_odBoxOk 3
      ⟨167, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_223 :
    m9t06u_01ba_odBoxOk 3
      ⟨169, 171, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_224 :
    m9t06u_01ba_odBoxOk 3
      ⟨171, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_225 :
    m9t06u_01ba_odBoxOk 3
      ⟨173, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_226 :
    m9t06u_01ba_odBoxOk 3
      ⟨175, 177, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_227 :
    m9t06u_01ba_odBoxOk 3
      ⟨177, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_228 :
    m9t06u_01ba_odBoxOk 3
      ⟨179, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_229 :
    m9t06u_01ba_odBoxOk 3
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_230 :
    m9t06u_01ba_odBoxOk 3
      ⟨183, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_231 :
    m9t06u_01ba_odBoxOk 3
      ⟨185, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_232 :
    m9t06u_01ba_odBoxOk 3
      ⟨187, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_233 :
    m9t06u_01ba_odBoxOk 3
      ⟨189, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_234 :
    m9t06u_01ba_odBoxOk 3
      ⟨191, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_235 :
    m9t06u_01ba_odBoxOk 3
      ⟨193, 195, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_236 :
    m9t06u_01ba_odBoxOk 3
      ⟨195, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_237 :
    m9t06u_01ba_odBoxOk 3
      ⟨197, 201, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_238 :
    m9t06u_01ba_odBoxOk 3
      ⟨201, 205, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_239 :
    m9t06u_01ba_odBoxOk 3
      ⟨205, 209, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_240 :
    m9t06u_01ba_odBoxOk 3
      ⟨209, 213, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_241 :
    m9t06u_01ba_odBoxOk 3
      ⟨213, 217, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_242 :
    m9t06u_01ba_odBoxOk 3
      ⟨217, 221, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_243 :
    m9t06u_01ba_odBoxOk 3
      ⟨221, 225, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_244 :
    m9t06u_01ba_odBoxOk 3
      ⟨225, 229, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_245 :
    m9t06u_01ba_odBoxOk 3
      ⟨229, 233, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_246 :
    m9t06u_01ba_odBoxOk 3
      ⟨233, 237, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_247 :
    m9t06u_01ba_odBoxOk 3
      ⟨237, 241, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_248 :
    m9t06u_01ba_odBoxOk 3
      ⟨241, 245, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_249 :
    m9t06u_01ba_odBoxOk 3
      ⟨245, 249, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_250 :
    m9t06u_01ba_odBoxOk 3
      ⟨249, 253, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_251 :
    m9t06u_01ba_odBoxOk 3
      ⟨253, 261, 16, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_252 :
    m9t06u_01ba_odBoxOk 3
      ⟨261, 269, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_253 :
    m9t06u_01ba_odBoxOk 3
      ⟨269, 277, 16, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_254 :
    m9t06u_01ba_odBoxOk 3
      ⟨277, 285, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_255 :
    m9t06u_01ba_odBoxOk 3
      ⟨285, 293, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_256 :
    m9t06u_01ba_odBoxOk 3
      ⟨293, 301, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_257 :
    m9t06u_01ba_odBoxOk 3
      ⟨301, 309, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_258 :
    m9t06u_01ba_odBoxOk 3
      ⟨309, 317, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_259 :
    m9t06u_01ba_odBoxOk 3
      ⟨317, 325, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_260 :
    m9t06u_01ba_odBoxOk 3
      ⟨325, 333, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_261 :
    m9t06u_01ba_odBoxOk 3
      ⟨333, 341, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_262 :
    m9t06u_01ba_odBoxOk 3
      ⟨341, 349, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_263 :
    m9t06u_01ba_odBoxOk 3
      ⟨349, 357, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_264 :
    m9t06u_01ba_odBoxOk 3
      ⟨357, 365, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_265 :
    m9t06u_01ba_odBoxOk 3
      ⟨365, 381, 16, 26, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_266 :
    m9t06u_01ba_odBoxOk 3
      ⟨381, 397, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_267 :
    m9t06u_01ba_odBoxOk 3
      ⟨397, 413, 16, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_268 :
    m9t06u_01ba_odBoxOk 3
      ⟨413, 429, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_269 :
    m9t06u_01ba_odBoxOk 3
      ⟨429, 445, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_270 :
    m9t06u_01ba_odBoxOk 3
      ⟨445, 461, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_271 :
    m9t06u_01ba_odBoxOk 3
      ⟨461, 477, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_272 :
    m9t06u_01ba_odBoxOk 3
      ⟨477, 493, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_273 :
    m9t06u_01ba_odBoxOk 3
      ⟨493, 509, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_274 :
    m9t06u_01ba_odBoxOk 3
      ⟨509, 525, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_275 :
    m9t06u_01ba_odBoxOk 3
      ⟨525, 541, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_276 :
    m9t06u_01ba_odBoxOk 3
      ⟨541, 557, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_277 :
    m9t06u_01ba_odBoxOk 3
      ⟨557, 573, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_278 :
    m9t06u_01ba_odBoxOk 3
      ⟨573, 605, 16, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_279 :
    m9t06u_01ba_odBoxOk 3
      ⟨605, 637, 16, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_280 :
    m9t06u_01ba_odBoxOk 3
      ⟨637, 669, 16, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_281 :
    m9t06u_01ba_odBoxOk 3
      ⟨669, 701, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_282 :
    m9t06u_01ba_odBoxOk 3
      ⟨701, 733, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_283 :
    m9t06u_01ba_odBoxOk 3
      ⟨733, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01ba_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_pPos m9t06u_01ba_pNeg m9t06u_01ba_pPosCol m9t06u_01ba_pNegCol
      2066 2067 5584 5586 4000 3
      48 1
      311 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_pPos m9t06u_01ba_pNeg m9t06u_01ba_pPosCol m9t06u_01ba_pNegCol
      2066 2067 5584 5586 4000 3
      48 1
      4 1 (m9t06u_01ba_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_59 <|
  hr
private theorem m9t06u_01ba_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_pPos m9t06u_01ba_pNeg m9t06u_01ba_pPosCol m9t06u_01ba_pNegCol
      2066 2067 5584 5586 4000 3
      48 1
      210 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_pPos m9t06u_01ba_pNeg m9t06u_01ba_pPosCol m9t06u_01ba_pNegCol
      2066 2067 5584 5586 4000 3
      48 1
      311 64 (m9t06u_01ba_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_119 <|
  hr
private theorem m9t06u_01ba_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_pPos m9t06u_01ba_pNeg m9t06u_01ba_pPosCol m9t06u_01ba_pNegCol
      2066 2067 5584 5586 4000 3
      48 1
      270 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_pPos m9t06u_01ba_pNeg m9t06u_01ba_pPosCol m9t06u_01ba_pNegCol
      2066 2067 5584 5586 4000 3
      48 1
      210 32 (m9t06u_01ba_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_179 <|
  hr
private theorem m9t06u_01ba_od3_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_pPos m9t06u_01ba_pNeg m9t06u_01ba_pPosCol m9t06u_01ba_pNegCol
      2066 2067 5584 5586 4000 3
      48 1
      209 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_pPos m9t06u_01ba_pNeg m9t06u_01ba_pPosCol m9t06u_01ba_pNegCol
      2066 2067 5584 5586 4000 3
      48 1
      270 32 (m9t06u_01ba_od3_boxes_c3 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_196 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_197 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_198 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_199 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_200 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_201 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_202 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_203 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_204 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_205 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_206 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_207 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_208 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_209 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_210 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_211 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_212 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_213 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_214 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_215 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_216 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_217 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_218 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_219 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_220 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_221 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_222 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_223 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_224 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_225 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_226 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_227 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_228 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_229 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_230 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_231 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_232 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_233 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_234 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_235 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_236 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_237 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_238 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_239 <|
  hr
private theorem m9t06u_01ba_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_pPos m9t06u_01ba_pNeg m9t06u_01ba_pPosCol m9t06u_01ba_pNegCol
      2066 2067 5584 5586 4000 3
      48 1
      209 16 m9t06u_01ba_od3_boxes_c4 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_240 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_241 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_242 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_243 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_244 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_245 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_246 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_247 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_248 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_249 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_250 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_251 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_252 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_253 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_254 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_255 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_256 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_257 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_258 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_259 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_260 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_261 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_262 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_263 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_264 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_265 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_266 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_267 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_268 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_269 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_270 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_271 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_272 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_273 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_274 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_275 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_276 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_277 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_278 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_279 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_280 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_281 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_282 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01ba_od3_283 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t06u_01ba_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01ba_pPos m9t06u_01ba_pNeg m9t06u_01ba_pPosCol m9t06u_01ba_pNegCol
      2066 2067 5584 5586 4000 3
      48 1
      4 1 m9t06u_01ba_od3_boxes = true :=
  m9t06u_01ba_od3_ok_s0 <|
  m9t06u_01ba_od3_ok_s1 <|
  m9t06u_01ba_od3_ok_s2 <|
  m9t06u_01ba_od3_ok_s3 <|
  m9t06u_01ba_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
