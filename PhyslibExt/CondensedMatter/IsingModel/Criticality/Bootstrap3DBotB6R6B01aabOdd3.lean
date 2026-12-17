/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R6B01aabCore

/-!
# Mixed Odd Chunk 3 for `[0.517744,0.517787]x[1.3998,1.3999]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r6b_01aab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r6b_01aab_od3_0 :
    b6r6b_01aab_odBoxOk 3
      ⟨256, 257, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_1 :
    b6r6b_01aab_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_2 :
    b6r6b_01aab_odBoxOk 3
      ⟨259, 261, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_3 :
    b6r6b_01aab_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_4 :
    b6r6b_01aab_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_5 :
    b6r6b_01aab_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_6 :
    b6r6b_01aab_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_7 :
    b6r6b_01aab_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_8 :
    b6r6b_01aab_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_9 :
    b6r6b_01aab_odBoxOk 3
      ⟨273, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_10 :
    b6r6b_01aab_odBoxOk 3
      ⟨275, 277, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_11 :
    b6r6b_01aab_odBoxOk 3
      ⟨277, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_12 :
    b6r6b_01aab_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_13 :
    b6r6b_01aab_odBoxOk 3
      ⟨281, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_14 :
    b6r6b_01aab_odBoxOk 3
      ⟨283, 285, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_15 :
    b6r6b_01aab_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_16 :
    b6r6b_01aab_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_17 :
    b6r6b_01aab_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_18 :
    b6r6b_01aab_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_19 :
    b6r6b_01aab_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_20 :
    b6r6b_01aab_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_21 :
    b6r6b_01aab_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_22 :
    b6r6b_01aab_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_23 :
    b6r6b_01aab_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_24 :
    b6r6b_01aab_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_25 :
    b6r6b_01aab_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_26 :
    b6r6b_01aab_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_27 :
    b6r6b_01aab_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_28 :
    b6r6b_01aab_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_29 :
    b6r6b_01aab_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_30 :
    b6r6b_01aab_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_31 :
    b6r6b_01aab_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_32 :
    b6r6b_01aab_odBoxOk 3
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_33 :
    b6r6b_01aab_odBoxOk 3
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_34 :
    b6r6b_01aab_odBoxOk 3
      ⟨592, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_35 :
    b6r6b_01aab_odBoxOk 3
      ⟨593, 594, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_36 :
    b6r6b_01aab_odBoxOk 3
      ⟨594, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_37 :
    b6r6b_01aab_odBoxOk 3
      ⟨595, 596, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_38 :
    b6r6b_01aab_odBoxOk 3
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_39 :
    b6r6b_01aab_odBoxOk 3
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_40 :
    b6r6b_01aab_odBoxOk 3
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_41 :
    b6r6b_01aab_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_42 :
    b6r6b_01aab_odBoxOk 3
      ⟨600, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_43 :
    b6r6b_01aab_odBoxOk 3
      ⟨601, 602, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_44 :
    b6r6b_01aab_odBoxOk 3
      ⟨602, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_45 :
    b6r6b_01aab_odBoxOk 3
      ⟨603, 604, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_46 :
    b6r6b_01aab_odBoxOk 3
      ⟨302, 303, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_47 :
    b6r6b_01aab_odBoxOk 3
      ⟨303, 304, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_48 :
    b6r6b_01aab_odBoxOk 3
      ⟨304, 305, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_49 :
    b6r6b_01aab_odBoxOk 3
      ⟨305, 306, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_50 :
    b6r6b_01aab_odBoxOk 3
      ⟨306, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_51 :
    b6r6b_01aab_odBoxOk 3
      ⟨307, 308, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_52 :
    b6r6b_01aab_odBoxOk 3
      ⟨308, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_53 :
    b6r6b_01aab_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_54 :
    b6r6b_01aab_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_55 :
    b6r6b_01aab_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_56 :
    b6r6b_01aab_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_57 :
    b6r6b_01aab_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_58 :
    b6r6b_01aab_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_59 :
    b6r6b_01aab_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_60 :
    b6r6b_01aab_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_61 :
    b6r6b_01aab_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_62 :
    b6r6b_01aab_odBoxOk 3
      ⟨159, 160, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_63 :
    b6r6b_01aab_odBoxOk 3
      ⟨160, 161, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_64 :
    b6r6b_01aab_odBoxOk 3
      ⟨161, 162, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_65 :
    b6r6b_01aab_odBoxOk 3
      ⟨162, 163, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_66 :
    b6r6b_01aab_odBoxOk 3
      ⟨163, 164, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_67 :
    b6r6b_01aab_odBoxOk 3
      ⟨164, 165, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_68 :
    b6r6b_01aab_odBoxOk 3
      ⟨165, 166, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_69 :
    b6r6b_01aab_odBoxOk 3
      ⟨166, 167, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_70 :
    b6r6b_01aab_odBoxOk 3
      ⟨167, 168, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_71 :
    b6r6b_01aab_odBoxOk 3
      ⟨168, 169, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_72 :
    b6r6b_01aab_odBoxOk 3
      ⟨169, 170, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_73 :
    b6r6b_01aab_odBoxOk 3
      ⟨170, 171, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_74 :
    b6r6b_01aab_odBoxOk 3
      ⟨171, 172, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_75 :
    b6r6b_01aab_odBoxOk 3
      ⟨172, 173, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_76 :
    b6r6b_01aab_odBoxOk 3
      ⟨173, 174, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_77 :
    b6r6b_01aab_odBoxOk 3
      ⟨174, 175, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_78 :
    b6r6b_01aab_odBoxOk 3
      ⟨175, 176, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_79 :
    b6r6b_01aab_odBoxOk 3
      ⟨176, 177, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_80 :
    b6r6b_01aab_odBoxOk 3
      ⟨177, 178, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_81 :
    b6r6b_01aab_odBoxOk 3
      ⟨178, 179, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_82 :
    b6r6b_01aab_odBoxOk 3
      ⟨179, 180, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_83 :
    b6r6b_01aab_odBoxOk 3
      ⟨180, 181, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_84 :
    b6r6b_01aab_odBoxOk 3
      ⟨181, 182, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_85 :
    b6r6b_01aab_odBoxOk 3
      ⟨182, 183, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_86 :
    b6r6b_01aab_odBoxOk 3
      ⟨183, 184, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_87 :
    b6r6b_01aab_odBoxOk 3
      ⟨184, 185, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_88 :
    b6r6b_01aab_odBoxOk 3
      ⟨185, 186, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_89 :
    b6r6b_01aab_odBoxOk 3
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_90 :
    b6r6b_01aab_odBoxOk 3
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_91 :
    b6r6b_01aab_odBoxOk 3
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_92 :
    b6r6b_01aab_odBoxOk 3
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_93 :
    b6r6b_01aab_odBoxOk 3
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_94 :
    b6r6b_01aab_odBoxOk 3
      ⟨191, 192, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_95 :
    b6r6b_01aab_odBoxOk 3
      ⟨192, 193, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_96 :
    b6r6b_01aab_odBoxOk 3
      ⟨193, 194, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_97 :
    b6r6b_01aab_odBoxOk 3
      ⟨194, 195, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_98 :
    b6r6b_01aab_odBoxOk 3
      ⟨195, 196, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_99 :
    b6r6b_01aab_odBoxOk 3
      ⟨196, 197, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_100 :
    b6r6b_01aab_odBoxOk 3
      ⟨197, 199, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_101 :
    b6r6b_01aab_odBoxOk 3
      ⟨199, 201, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_102 :
    b6r6b_01aab_odBoxOk 3
      ⟨201, 203, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_103 :
    b6r6b_01aab_odBoxOk 3
      ⟨203, 205, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_104 :
    b6r6b_01aab_odBoxOk 3
      ⟨205, 207, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_105 :
    b6r6b_01aab_odBoxOk 3
      ⟨207, 209, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_106 :
    b6r6b_01aab_odBoxOk 3
      ⟨209, 211, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_107 :
    b6r6b_01aab_odBoxOk 3
      ⟨211, 213, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_108 :
    b6r6b_01aab_odBoxOk 3
      ⟨213, 215, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_109 :
    b6r6b_01aab_odBoxOk 3
      ⟨215, 217, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_110 :
    b6r6b_01aab_odBoxOk 3
      ⟨217, 219, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_111 :
    b6r6b_01aab_odBoxOk 3
      ⟨219, 221, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_112 :
    b6r6b_01aab_odBoxOk 3
      ⟨221, 223, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_113 :
    b6r6b_01aab_odBoxOk 3
      ⟨223, 225, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_114 :
    b6r6b_01aab_odBoxOk 3
      ⟨225, 229, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_115 :
    b6r6b_01aab_odBoxOk 3
      ⟨229, 233, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_116 :
    b6r6b_01aab_odBoxOk 3
      ⟨233, 237, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_117 :
    b6r6b_01aab_odBoxOk 3
      ⟨237, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_118 :
    b6r6b_01aab_odBoxOk 3
      ⟨241, 245, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_119 :
    b6r6b_01aab_odBoxOk 3
      ⟨245, 249, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_120 :
    b6r6b_01aab_odBoxOk 3
      ⟨249, 253, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_121 :
    b6r6b_01aab_odBoxOk 3
      ⟨253, 257, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_122 :
    b6r6b_01aab_odBoxOk 3
      ⟨257, 261, 32, 40, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_123 :
    b6r6b_01aab_odBoxOk 3
      ⟨261, 265, 32, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_124 :
    b6r6b_01aab_odBoxOk 3
      ⟨265, 269, 32, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_125 :
    b6r6b_01aab_odBoxOk 3
      ⟨269, 273, 32, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_126 :
    b6r6b_01aab_odBoxOk 3
      ⟨273, 277, 32, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_127 :
    b6r6b_01aab_odBoxOk 3
      ⟨277, 281, 32, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_128 :
    b6r6b_01aab_odBoxOk 3
      ⟨281, 285, 32, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_129 :
    b6r6b_01aab_odBoxOk 3
      ⟨285, 289, 32, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_130 :
    b6r6b_01aab_odBoxOk 3
      ⟨289, 293, 32, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_131 :
    b6r6b_01aab_odBoxOk 3
      ⟨293, 297, 32, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_132 :
    b6r6b_01aab_odBoxOk 3
      ⟨297, 305, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_133 :
    b6r6b_01aab_odBoxOk 3
      ⟨305, 313, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_134 :
    b6r6b_01aab_odBoxOk 3
      ⟨313, 321, 32, 39, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_135 :
    b6r6b_01aab_odBoxOk 3
      ⟨321, 329, 32, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_136 :
    b6r6b_01aab_odBoxOk 3
      ⟨329, 337, 32, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_137 :
    b6r6b_01aab_odBoxOk 3
      ⟨337, 345, 32, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_138 :
    b6r6b_01aab_odBoxOk 3
      ⟨345, 353, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_139 :
    b6r6b_01aab_odBoxOk 3
      ⟨353, 361, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_140 :
    b6r6b_01aab_odBoxOk 3
      ⟨361, 369, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_141 :
    b6r6b_01aab_odBoxOk 3
      ⟨369, 377, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_142 :
    b6r6b_01aab_odBoxOk 3
      ⟨377, 385, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_143 :
    b6r6b_01aab_odBoxOk 3
      ⟨385, 393, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_144 :
    b6r6b_01aab_odBoxOk 3
      ⟨393, 401, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_145 :
    b6r6b_01aab_odBoxOk 3
      ⟨401, 409, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_146 :
    b6r6b_01aab_odBoxOk 3
      ⟨409, 417, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_147 :
    b6r6b_01aab_odBoxOk 3
      ⟨417, 425, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_148 :
    b6r6b_01aab_odBoxOk 3
      ⟨425, 433, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_149 :
    b6r6b_01aab_odBoxOk 3
      ⟨433, 441, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_150 :
    b6r6b_01aab_odBoxOk 3
      ⟨441, 457, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_151 :
    b6r6b_01aab_odBoxOk 3
      ⟨457, 473, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_152 :
    b6r6b_01aab_odBoxOk 3
      ⟨473, 489, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_153 :
    b6r6b_01aab_odBoxOk 3
      ⟨489, 505, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_154 :
    b6r6b_01aab_odBoxOk 3
      ⟨505, 521, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_155 :
    b6r6b_01aab_odBoxOk 3
      ⟨521, 537, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_156 :
    b6r6b_01aab_odBoxOk 3
      ⟨537, 553, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_157 :
    b6r6b_01aab_odBoxOk 3
      ⟨553, 569, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_158 :
    b6r6b_01aab_odBoxOk 3
      ⟨569, 585, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_159 :
    b6r6b_01aab_odBoxOk 3
      ⟨585, 601, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_160 :
    b6r6b_01aab_odBoxOk 3
      ⟨601, 617, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_161 :
    b6r6b_01aab_odBoxOk 3
      ⟨617, 633, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_162 :
    b6r6b_01aab_odBoxOk 3
      ⟨633, 649, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_163 :
    b6r6b_01aab_odBoxOk 3
      ⟨649, 681, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_164 :
    b6r6b_01aab_odBoxOk 3
      ⟨681, 713, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_165 :
    b6r6b_01aab_odBoxOk 3
      ⟨713, 745, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_166 :
    b6r6b_01aab_odBoxOk 3
      ⟨745, 777, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_167 :
    b6r6b_01aab_odBoxOk 3
      ⟨777, 809, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_168 :
    b6r6b_01aab_odBoxOk 3
      ⟨809, 841, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_169 :
    b6r6b_01aab_odBoxOk 3
      ⟨841, 873, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_170 :
    b6r6b_01aab_odBoxOk 3
      ⟨873, 905, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_171 :
    b6r6b_01aab_odBoxOk 3
      ⟨905, 937, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_172 :
    b6r6b_01aab_odBoxOk 3
      ⟨937, 969, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_173 :
    b6r6b_01aab_odBoxOk 3
      ⟨969, 1001, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_174 :
    b6r6b_01aab_odBoxOk 3
      ⟨1001, 1065, 32, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_175 :
    b6r6b_01aab_odBoxOk 3
      ⟨1065, 1129, 32, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_176 :
    b6r6b_01aab_odBoxOk 3
      ⟨1129, 1193, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_177 :
    b6r6b_01aab_odBoxOk 3
      ⟨1193, 1257, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_178 :
    b6r6b_01aab_odBoxOk 3
      ⟨1257, 1321, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_179 :
    b6r6b_01aab_odBoxOk 3
      ⟨1321, 1385, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_180 :
    b6r6b_01aab_odBoxOk 3
      ⟨1385, 1449, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_181 :
    b6r6b_01aab_odBoxOk 3
      ⟨1449, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r6b_01aab_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r6b_01aab_pPos b6r6b_01aab_pNeg b6r6b_01aab_pPosCol b6r6b_01aab_pNegCol
      82839 82846 223968 223984 160000 3
      48 1
      316 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r6b_01aab_pPos b6r6b_01aab_pNeg b6r6b_01aab_pPosCol b6r6b_01aab_pNegCol
      82839 82846 223968 223984 160000 3
      48 1
      4 1 (b6r6b_01aab_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_59 <|
  hr
private theorem b6r6b_01aab_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r6b_01aab_pPos b6r6b_01aab_pNeg b6r6b_01aab_pPosCol b6r6b_01aab_pNegCol
      82839 82846 223968 223984 160000 3
      48 1
      249 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r6b_01aab_pPos b6r6b_01aab_pNeg b6r6b_01aab_pPosCol b6r6b_01aab_pNegCol
      82839 82846 223968 223984 160000 3
      48 1
      316 64 (b6r6b_01aab_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_119 <|
  hr
private theorem b6r6b_01aab_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r6b_01aab_pPos b6r6b_01aab_pNeg b6r6b_01aab_pPosCol b6r6b_01aab_pNegCol
      82839 82846 223968 223984 160000 3
      48 1
      1385 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r6b_01aab_pPos b6r6b_01aab_pNeg b6r6b_01aab_pPosCol b6r6b_01aab_pNegCol
      82839 82846 223968 223984 160000 3
      48 1
      249 32 (b6r6b_01aab_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_179 <|
  hr
private theorem b6r6b_01aab_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r6b_01aab_pPos b6r6b_01aab_pNeg b6r6b_01aab_pPosCol b6r6b_01aab_pNegCol
      82839 82846 223968 223984 160000 3
      48 1
      1385 32 b6r6b_01aab_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r6b_01aab_od3_181 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r6b_01aab_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r6b_01aab_pPos b6r6b_01aab_pNeg b6r6b_01aab_pPosCol b6r6b_01aab_pNegCol
      82839 82846 223968 223984 160000 3
      48 1
      4 1 b6r6b_01aab_od3_boxes = true :=
  b6r6b_01aab_od3_ok_s0 <|
  b6r6b_01aab_od3_ok_s1 <|
  b6r6b_01aab_od3_ok_s2 <|
  b6r6b_01aab_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
