/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BH07aCore

/-!
# Mixed Odd Chunk 3 for `[0.5177,0.51805]x[1.390688,1.3915]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b5bh_07a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bh_07a_od3_0 :
    b5bh_07a_odBoxOk 3
      ⟨256, 257, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_1 :
    b5bh_07a_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_2 :
    b5bh_07a_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_3 :
    b5bh_07a_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_4 :
    b5bh_07a_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_5 :
    b5bh_07a_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_6 :
    b5bh_07a_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_7 :
    b5bh_07a_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_8 :
    b5bh_07a_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_9 :
    b5bh_07a_odBoxOk 3
      ⟨273, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_10 :
    b5bh_07a_odBoxOk 3
      ⟨275, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_11 :
    b5bh_07a_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_12 :
    b5bh_07a_odBoxOk 3
      ⟨279, 281, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_13 :
    b5bh_07a_odBoxOk 3
      ⟨281, 282, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_14 :
    b5bh_07a_odBoxOk 3
      ⟨282, 283, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_15 :
    b5bh_07a_odBoxOk 3
      ⟨283, 284, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_16 :
    b5bh_07a_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_17 :
    b5bh_07a_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_18 :
    b5bh_07a_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_19 :
    b5bh_07a_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_20 :
    b5bh_07a_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_21 :
    b5bh_07a_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_22 :
    b5bh_07a_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_23 :
    b5bh_07a_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_24 :
    b5bh_07a_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_25 :
    b5bh_07a_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_26 :
    b5bh_07a_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_27 :
    b5bh_07a_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_28 :
    b5bh_07a_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_29 :
    b5bh_07a_odBoxOk 3
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_30 :
    b5bh_07a_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_31 :
    b5bh_07a_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_32 :
    b5bh_07a_odBoxOk 3
      ⟨588, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_33 :
    b5bh_07a_odBoxOk 3
      ⟨589, 590, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_34 :
    b5bh_07a_odBoxOk 3
      ⟨590, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_35 :
    b5bh_07a_odBoxOk 3
      ⟨591, 592, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_36 :
    b5bh_07a_odBoxOk 3
      ⟨592, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_37 :
    b5bh_07a_odBoxOk 3
      ⟨593, 594, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_38 :
    b5bh_07a_odBoxOk 3
      ⟨594, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_39 :
    b5bh_07a_odBoxOk 3
      ⟨595, 596, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_40 :
    b5bh_07a_odBoxOk 3
      ⟨596, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_41 :
    b5bh_07a_odBoxOk 3
      ⟨597, 598, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_42 :
    b5bh_07a_odBoxOk 3
      ⟨598, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_43 :
    b5bh_07a_odBoxOk 3
      ⟨599, 600, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_44 :
    b5bh_07a_odBoxOk 3
      ⟨300, 301, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_45 :
    b5bh_07a_odBoxOk 3
      ⟨301, 302, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_46 :
    b5bh_07a_odBoxOk 3
      ⟨302, 303, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_47 :
    b5bh_07a_odBoxOk 3
      ⟨303, 304, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_48 :
    b5bh_07a_odBoxOk 3
      ⟨304, 305, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_49 :
    b5bh_07a_odBoxOk 3
      ⟨305, 306, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_50 :
    b5bh_07a_odBoxOk 3
      ⟨306, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_51 :
    b5bh_07a_odBoxOk 3
      ⟨307, 308, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_52 :
    b5bh_07a_odBoxOk 3
      ⟨308, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_53 :
    b5bh_07a_odBoxOk 3
      ⟨309, 310, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_54 :
    b5bh_07a_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_55 :
    b5bh_07a_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_56 :
    b5bh_07a_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_57 :
    b5bh_07a_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_58 :
    b5bh_07a_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_59 :
    b5bh_07a_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_60 :
    b5bh_07a_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_61 :
    b5bh_07a_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_62 :
    b5bh_07a_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_63 :
    b5bh_07a_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_64 :
    b5bh_07a_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_65 :
    b5bh_07a_odBoxOk 3
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_66 :
    b5bh_07a_odBoxOk 3
      ⟨322, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_67 :
    b5bh_07a_odBoxOk 3
      ⟨323, 324, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_68 :
    b5bh_07a_odBoxOk 3
      ⟨324, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_69 :
    b5bh_07a_odBoxOk 3
      ⟨325, 326, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_70 :
    b5bh_07a_odBoxOk 3
      ⟨326, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_71 :
    b5bh_07a_odBoxOk 3
      ⟨327, 328, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_72 :
    b5bh_07a_odBoxOk 3
      ⟨328, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_73 :
    b5bh_07a_odBoxOk 3
      ⟨329, 330, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_74 :
    b5bh_07a_odBoxOk 3
      ⟨330, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_75 :
    b5bh_07a_odBoxOk 3
      ⟨331, 332, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_76 :
    b5bh_07a_odBoxOk 3
      ⟨332, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_77 :
    b5bh_07a_odBoxOk 3
      ⟨333, 334, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_78 :
    b5bh_07a_odBoxOk 3
      ⟨334, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_79 :
    b5bh_07a_odBoxOk 3
      ⟨335, 336, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_80 :
    b5bh_07a_odBoxOk 3
      ⟨336, 337, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_81 :
    b5bh_07a_odBoxOk 3
      ⟨337, 338, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_82 :
    b5bh_07a_odBoxOk 3
      ⟨338, 339, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_83 :
    b5bh_07a_odBoxOk 3
      ⟨339, 340, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_84 :
    b5bh_07a_odBoxOk 3
      ⟨340, 341, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_85 :
    b5bh_07a_odBoxOk 3
      ⟨341, 342, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_86 :
    b5bh_07a_odBoxOk 3
      ⟨342, 343, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_87 :
    b5bh_07a_odBoxOk 3
      ⟨343, 344, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_88 :
    b5bh_07a_odBoxOk 3
      ⟨344, 345, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_89 :
    b5bh_07a_odBoxOk 3
      ⟨345, 346, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_90 :
    b5bh_07a_odBoxOk 3
      ⟨346, 347, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_91 :
    b5bh_07a_odBoxOk 3
      ⟨347, 348, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_92 :
    b5bh_07a_odBoxOk 3
      ⟨348, 349, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_93 :
    b5bh_07a_odBoxOk 3
      ⟨349, 350, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_94 :
    b5bh_07a_odBoxOk 3
      ⟨350, 351, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_95 :
    b5bh_07a_odBoxOk 3
      ⟨351, 352, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_96 :
    b5bh_07a_odBoxOk 3
      ⟨352, 353, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_97 :
    b5bh_07a_odBoxOk 3
      ⟨353, 354, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_98 :
    b5bh_07a_odBoxOk 3
      ⟨354, 355, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_99 :
    b5bh_07a_odBoxOk 3
      ⟨355, 356, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_100 :
    b5bh_07a_odBoxOk 3
      ⟨178, 179, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_101 :
    b5bh_07a_odBoxOk 3
      ⟨179, 180, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_102 :
    b5bh_07a_odBoxOk 3
      ⟨180, 181, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_103 :
    b5bh_07a_odBoxOk 3
      ⟨181, 182, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_104 :
    b5bh_07a_odBoxOk 3
      ⟨182, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_105 :
    b5bh_07a_odBoxOk 3
      ⟨183, 184, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_106 :
    b5bh_07a_odBoxOk 3
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_107 :
    b5bh_07a_odBoxOk 3
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_108 :
    b5bh_07a_odBoxOk 3
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_109 :
    b5bh_07a_odBoxOk 3
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_110 :
    b5bh_07a_odBoxOk 3
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_111 :
    b5bh_07a_odBoxOk 3
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_112 :
    b5bh_07a_odBoxOk 3
      ⟨95, 96, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_113 :
    b5bh_07a_odBoxOk 3
      ⟨96, 97, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_114 :
    b5bh_07a_odBoxOk 3
      ⟨97, 98, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_115 :
    b5bh_07a_odBoxOk 3
      ⟨98, 99, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_116 :
    b5bh_07a_odBoxOk 3
      ⟨99, 100, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_117 :
    b5bh_07a_odBoxOk 3
      ⟨100, 101, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_118 :
    b5bh_07a_odBoxOk 3
      ⟨101, 102, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_119 :
    b5bh_07a_odBoxOk 3
      ⟨102, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_120 :
    b5bh_07a_odBoxOk 3
      ⟨103, 104, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_121 :
    b5bh_07a_odBoxOk 3
      ⟨104, 105, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_122 :
    b5bh_07a_odBoxOk 3
      ⟨105, 106, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_123 :
    b5bh_07a_odBoxOk 3
      ⟨106, 107, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_124 :
    b5bh_07a_odBoxOk 3
      ⟨107, 109, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_125 :
    b5bh_07a_odBoxOk 3
      ⟨109, 111, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_126 :
    b5bh_07a_odBoxOk 3
      ⟨111, 113, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_127 :
    b5bh_07a_odBoxOk 3
      ⟨113, 115, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_128 :
    b5bh_07a_odBoxOk 3
      ⟨115, 117, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_129 :
    b5bh_07a_odBoxOk 3
      ⟨117, 119, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_130 :
    b5bh_07a_odBoxOk 3
      ⟨119, 121, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_131 :
    b5bh_07a_odBoxOk 3
      ⟨121, 123, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_132 :
    b5bh_07a_odBoxOk 3
      ⟨123, 125, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_133 :
    b5bh_07a_odBoxOk 3
      ⟨125, 127, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_134 :
    b5bh_07a_odBoxOk 3
      ⟨127, 129, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_135 :
    b5bh_07a_odBoxOk 3
      ⟨129, 131, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_136 :
    b5bh_07a_odBoxOk 3
      ⟨131, 133, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_137 :
    b5bh_07a_odBoxOk 3
      ⟨133, 135, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_138 :
    b5bh_07a_odBoxOk 3
      ⟨135, 137, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_139 :
    b5bh_07a_odBoxOk 3
      ⟨137, 139, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_140 :
    b5bh_07a_odBoxOk 3
      ⟨139, 141, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_141 :
    b5bh_07a_odBoxOk 3
      ⟨141, 145, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_142 :
    b5bh_07a_odBoxOk 3
      ⟨145, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_143 :
    b5bh_07a_odBoxOk 3
      ⟨149, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_144 :
    b5bh_07a_odBoxOk 3
      ⟨153, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_145 :
    b5bh_07a_odBoxOk 3
      ⟨157, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_146 :
    b5bh_07a_odBoxOk 3
      ⟨161, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_147 :
    b5bh_07a_odBoxOk 3
      ⟨165, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_148 :
    b5bh_07a_odBoxOk 3
      ⟨169, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_149 :
    b5bh_07a_odBoxOk 3
      ⟨173, 177, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_150 :
    b5bh_07a_odBoxOk 3
      ⟨177, 181, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_151 :
    b5bh_07a_odBoxOk 3
      ⟨181, 185, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_152 :
    b5bh_07a_odBoxOk 3
      ⟨185, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_153 :
    b5bh_07a_odBoxOk 3
      ⟨189, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_154 :
    b5bh_07a_odBoxOk 3
      ⟨193, 197, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_155 :
    b5bh_07a_odBoxOk 3
      ⟨197, 201, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_156 :
    b5bh_07a_odBoxOk 3
      ⟨201, 205, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_157 :
    b5bh_07a_odBoxOk 3
      ⟨205, 209, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_158 :
    b5bh_07a_odBoxOk 3
      ⟨209, 213, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_159 :
    b5bh_07a_odBoxOk 3
      ⟨213, 217, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_160 :
    b5bh_07a_odBoxOk 3
      ⟨217, 221, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_161 :
    b5bh_07a_odBoxOk 3
      ⟨221, 225, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_162 :
    b5bh_07a_odBoxOk 3
      ⟨225, 233, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_163 :
    b5bh_07a_odBoxOk 3
      ⟨233, 241, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_164 :
    b5bh_07a_odBoxOk 3
      ⟨241, 249, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_165 :
    b5bh_07a_odBoxOk 3
      ⟨249, 257, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_166 :
    b5bh_07a_odBoxOk 3
      ⟨257, 265, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_167 :
    b5bh_07a_odBoxOk 3
      ⟨265, 273, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_168 :
    b5bh_07a_odBoxOk 3
      ⟨273, 281, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_169 :
    b5bh_07a_odBoxOk 3
      ⟨281, 289, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_170 :
    b5bh_07a_odBoxOk 3
      ⟨289, 297, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_171 :
    b5bh_07a_odBoxOk 3
      ⟨297, 305, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_172 :
    b5bh_07a_odBoxOk 3
      ⟨305, 313, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_173 :
    b5bh_07a_odBoxOk 3
      ⟨313, 321, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_174 :
    b5bh_07a_odBoxOk 3
      ⟨321, 337, 16, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_175 :
    b5bh_07a_odBoxOk 3
      ⟨337, 353, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_176 :
    b5bh_07a_odBoxOk 3
      ⟨353, 369, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_177 :
    b5bh_07a_odBoxOk 3
      ⟨369, 385, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_178 :
    b5bh_07a_odBoxOk 3
      ⟨385, 401, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_179 :
    b5bh_07a_odBoxOk 3
      ⟨401, 417, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_180 :
    b5bh_07a_odBoxOk 3
      ⟨417, 433, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_181 :
    b5bh_07a_odBoxOk 3
      ⟨433, 449, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_182 :
    b5bh_07a_odBoxOk 3
      ⟨449, 465, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_183 :
    b5bh_07a_odBoxOk 3
      ⟨465, 481, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_184 :
    b5bh_07a_odBoxOk 3
      ⟨481, 513, 16, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_185 :
    b5bh_07a_odBoxOk 3
      ⟨513, 545, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_186 :
    b5bh_07a_odBoxOk 3
      ⟨545, 577, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_187 :
    b5bh_07a_odBoxOk 3
      ⟨577, 609, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_188 :
    b5bh_07a_odBoxOk 3
      ⟨609, 641, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_189 :
    b5bh_07a_odBoxOk 3
      ⟨641, 673, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_190 :
    b5bh_07a_odBoxOk 3
      ⟨673, 705, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_191 :
    b5bh_07a_odBoxOk 3
      ⟨1410, 1473, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_192 :
    b5bh_07a_odBoxOk 3
      ⟨1473, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bh_07a_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07a_pPos b5bh_07a_pNeg b5bh_07a_pPosCol b5bh_07a_pNegCol
      41416 41444 111255 111320 80000 3
      48 1
      316 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07a_pPos b5bh_07a_pNeg b5bh_07a_pPosCol b5bh_07a_pNegCol
      41416 41444 111255 111320 80000 3
      48 1
      4 1 (b5bh_07a_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_59 <|
  hr
private theorem b5bh_07a_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07a_pPos b5bh_07a_pNeg b5bh_07a_pPosCol b5bh_07a_pNegCol
      41416 41444 111255 111320 80000 3
      48 1
      103 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07a_pPos b5bh_07a_pNeg b5bh_07a_pPosCol b5bh_07a_pNegCol
      41416 41444 111255 111320 80000 3
      48 1
      316 64 (b5bh_07a_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_119 <|
  hr
private theorem b5bh_07a_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07a_pPos b5bh_07a_pNeg b5bh_07a_pPosCol b5bh_07a_pNegCol
      41416 41444 111255 111320 80000 3
      48 1
      417 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07a_pPos b5bh_07a_pNeg b5bh_07a_pPosCol b5bh_07a_pNegCol
      41416 41444 111255 111320 80000 3
      48 1
      103 16 (b5bh_07a_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_179 <|
  hr
private theorem b5bh_07a_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07a_pPos b5bh_07a_pNeg b5bh_07a_pPosCol b5bh_07a_pNegCol
      41416 41444 111255 111320 80000 3
      48 1
      417 16 b5bh_07a_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bh_07a_od3_192 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bh_07a_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bh_07a_pPos b5bh_07a_pNeg b5bh_07a_pPosCol b5bh_07a_pNegCol
      41416 41444 111255 111320 80000 3
      48 1
      4 1 b5bh_07a_od3_boxes = true :=
  b5bh_07a_od3_ok_s0 <|
  b5bh_07a_od3_ok_s1 <|
  b5bh_07a_od3_ok_s2 <|
  b5bh_07a_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
