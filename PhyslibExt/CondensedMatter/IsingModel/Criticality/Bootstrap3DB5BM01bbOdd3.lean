/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BM01bbCore

/-!
# Mixed Odd Chunk 3 for `[0.51805,0.5184]x[1.38775,1.38825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b5bm_01bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bm_01bb_od3_0 :
    b5bm_01bb_odBoxOk 3
      ⟨256, 257, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_1 :
    b5bm_01bb_odBoxOk 3
      ⟨257, 259, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_2 :
    b5bm_01bb_odBoxOk 3
      ⟨259, 261, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_3 :
    b5bm_01bb_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_4 :
    b5bm_01bb_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_5 :
    b5bm_01bb_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_6 :
    b5bm_01bb_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_7 :
    b5bm_01bb_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_8 :
    b5bm_01bb_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_9 :
    b5bm_01bb_odBoxOk 3
      ⟨273, 275, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_10 :
    b5bm_01bb_odBoxOk 3
      ⟨275, 277, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_11 :
    b5bm_01bb_odBoxOk 3
      ⟨277, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_12 :
    b5bm_01bb_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_13 :
    b5bm_01bb_odBoxOk 3
      ⟨281, 282, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_14 :
    b5bm_01bb_odBoxOk 3
      ⟨282, 283, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_15 :
    b5bm_01bb_odBoxOk 3
      ⟨283, 284, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_16 :
    b5bm_01bb_odBoxOk 3
      ⟨284, 285, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_17 :
    b5bm_01bb_odBoxOk 3
      ⟨285, 286, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_18 :
    b5bm_01bb_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_19 :
    b5bm_01bb_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_20 :
    b5bm_01bb_odBoxOk 3
      ⟨576, 577, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_21 :
    b5bm_01bb_odBoxOk 3
      ⟨577, 578, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_22 :
    b5bm_01bb_odBoxOk 3
      ⟨578, 579, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_23 :
    b5bm_01bb_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_24 :
    b5bm_01bb_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_25 :
    b5bm_01bb_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_26 :
    b5bm_01bb_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_27 :
    b5bm_01bb_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_28 :
    b5bm_01bb_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_29 :
    b5bm_01bb_odBoxOk 3
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_30 :
    b5bm_01bb_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_31 :
    b5bm_01bb_odBoxOk 3
      ⟨587, 588, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_32 :
    b5bm_01bb_odBoxOk 3
      ⟨588, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_33 :
    b5bm_01bb_odBoxOk 3
      ⟨589, 590, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_34 :
    b5bm_01bb_odBoxOk 3
      ⟨590, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_35 :
    b5bm_01bb_odBoxOk 3
      ⟨591, 592, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_36 :
    b5bm_01bb_odBoxOk 3
      ⟨592, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_37 :
    b5bm_01bb_odBoxOk 3
      ⟨593, 594, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_38 :
    b5bm_01bb_odBoxOk 3
      ⟨297, 298, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_39 :
    b5bm_01bb_odBoxOk 3
      ⟨298, 299, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_40 :
    b5bm_01bb_odBoxOk 3
      ⟨299, 300, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_41 :
    b5bm_01bb_odBoxOk 3
      ⟨300, 301, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_42 :
    b5bm_01bb_odBoxOk 3
      ⟨301, 302, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_43 :
    b5bm_01bb_odBoxOk 3
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_44 :
    b5bm_01bb_odBoxOk 3
      ⟨303, 304, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_45 :
    b5bm_01bb_odBoxOk 3
      ⟨304, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_46 :
    b5bm_01bb_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_47 :
    b5bm_01bb_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_48 :
    b5bm_01bb_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_49 :
    b5bm_01bb_odBoxOk 3
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_50 :
    b5bm_01bb_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_51 :
    b5bm_01bb_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_52 :
    b5bm_01bb_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_53 :
    b5bm_01bb_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_54 :
    b5bm_01bb_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_55 :
    b5bm_01bb_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_56 :
    b5bm_01bb_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_57 :
    b5bm_01bb_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_58 :
    b5bm_01bb_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_59 :
    b5bm_01bb_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_60 :
    b5bm_01bb_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_61 :
    b5bm_01bb_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_62 :
    b5bm_01bb_odBoxOk 3
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_63 :
    b5bm_01bb_odBoxOk 3
      ⟨322, 323, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_64 :
    b5bm_01bb_odBoxOk 3
      ⟨323, 324, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_65 :
    b5bm_01bb_odBoxOk 3
      ⟨324, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_66 :
    b5bm_01bb_odBoxOk 3
      ⟨325, 326, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_67 :
    b5bm_01bb_odBoxOk 3
      ⟨326, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_68 :
    b5bm_01bb_odBoxOk 3
      ⟨327, 328, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_69 :
    b5bm_01bb_odBoxOk 3
      ⟨328, 329, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_70 :
    b5bm_01bb_odBoxOk 3
      ⟨329, 330, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_71 :
    b5bm_01bb_odBoxOk 3
      ⟨330, 331, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_72 :
    b5bm_01bb_odBoxOk 3
      ⟨331, 332, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_73 :
    b5bm_01bb_odBoxOk 3
      ⟨332, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_74 :
    b5bm_01bb_odBoxOk 3
      ⟨333, 334, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_75 :
    b5bm_01bb_odBoxOk 3
      ⟨334, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_76 :
    b5bm_01bb_odBoxOk 3
      ⟨335, 336, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_77 :
    b5bm_01bb_odBoxOk 3
      ⟨336, 337, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_78 :
    b5bm_01bb_odBoxOk 3
      ⟨337, 338, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_79 :
    b5bm_01bb_odBoxOk 3
      ⟨338, 339, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_80 :
    b5bm_01bb_odBoxOk 3
      ⟨339, 340, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_81 :
    b5bm_01bb_odBoxOk 3
      ⟨340, 341, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_82 :
    b5bm_01bb_odBoxOk 3
      ⟨341, 342, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_83 :
    b5bm_01bb_odBoxOk 3
      ⟨342, 343, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_84 :
    b5bm_01bb_odBoxOk 3
      ⟨343, 344, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_85 :
    b5bm_01bb_odBoxOk 3
      ⟨344, 345, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_86 :
    b5bm_01bb_odBoxOk 3
      ⟨345, 346, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_87 :
    b5bm_01bb_odBoxOk 3
      ⟨346, 347, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_88 :
    b5bm_01bb_odBoxOk 3
      ⟨347, 348, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_89 :
    b5bm_01bb_odBoxOk 3
      ⟨348, 349, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_90 :
    b5bm_01bb_odBoxOk 3
      ⟨349, 350, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_91 :
    b5bm_01bb_odBoxOk 3
      ⟨350, 351, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_92 :
    b5bm_01bb_odBoxOk 3
      ⟨351, 352, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_93 :
    b5bm_01bb_odBoxOk 3
      ⟨352, 353, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_94 :
    b5bm_01bb_odBoxOk 3
      ⟨353, 354, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_95 :
    b5bm_01bb_odBoxOk 3
      ⟨354, 355, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_96 :
    b5bm_01bb_odBoxOk 3
      ⟨355, 356, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_97 :
    b5bm_01bb_odBoxOk 3
      ⟨356, 357, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_98 :
    b5bm_01bb_odBoxOk 3
      ⟨357, 358, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_99 :
    b5bm_01bb_odBoxOk 3
      ⟨179, 180, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_100 :
    b5bm_01bb_odBoxOk 3
      ⟨180, 181, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_101 :
    b5bm_01bb_odBoxOk 3
      ⟨181, 182, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_102 :
    b5bm_01bb_odBoxOk 3
      ⟨182, 183, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_103 :
    b5bm_01bb_odBoxOk 3
      ⟨183, 184, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_104 :
    b5bm_01bb_odBoxOk 3
      ⟨184, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_105 :
    b5bm_01bb_odBoxOk 3
      ⟨185, 186, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_106 :
    b5bm_01bb_odBoxOk 3
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_107 :
    b5bm_01bb_odBoxOk 3
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_108 :
    b5bm_01bb_odBoxOk 3
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_109 :
    b5bm_01bb_odBoxOk 3
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_110 :
    b5bm_01bb_odBoxOk 3
      ⟨190, 191, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_111 :
    b5bm_01bb_odBoxOk 3
      ⟨191, 192, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_112 :
    b5bm_01bb_odBoxOk 3
      ⟨192, 193, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_113 :
    b5bm_01bb_odBoxOk 3
      ⟨193, 195, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_114 :
    b5bm_01bb_odBoxOk 3
      ⟨195, 197, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_115 :
    b5bm_01bb_odBoxOk 3
      ⟨197, 199, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_116 :
    b5bm_01bb_odBoxOk 3
      ⟨199, 201, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_117 :
    b5bm_01bb_odBoxOk 3
      ⟨201, 203, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_118 :
    b5bm_01bb_odBoxOk 3
      ⟨203, 205, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_119 :
    b5bm_01bb_odBoxOk 3
      ⟨205, 207, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_120 :
    b5bm_01bb_odBoxOk 3
      ⟨207, 209, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_121 :
    b5bm_01bb_odBoxOk 3
      ⟨209, 211, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_122 :
    b5bm_01bb_odBoxOk 3
      ⟨211, 213, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_123 :
    b5bm_01bb_odBoxOk 3
      ⟨213, 215, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_124 :
    b5bm_01bb_odBoxOk 3
      ⟨215, 217, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_125 :
    b5bm_01bb_odBoxOk 3
      ⟨217, 219, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_126 :
    b5bm_01bb_odBoxOk 3
      ⟨219, 223, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_127 :
    b5bm_01bb_odBoxOk 3
      ⟨223, 227, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_128 :
    b5bm_01bb_odBoxOk 3
      ⟨227, 231, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_129 :
    b5bm_01bb_odBoxOk 3
      ⟨231, 235, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_130 :
    b5bm_01bb_odBoxOk 3
      ⟨235, 239, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_131 :
    b5bm_01bb_odBoxOk 3
      ⟨239, 243, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_132 :
    b5bm_01bb_odBoxOk 3
      ⟨243, 247, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_133 :
    b5bm_01bb_odBoxOk 3
      ⟨247, 251, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_134 :
    b5bm_01bb_odBoxOk 3
      ⟨251, 255, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_135 :
    b5bm_01bb_odBoxOk 3
      ⟨255, 259, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_136 :
    b5bm_01bb_odBoxOk 3
      ⟨259, 263, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_137 :
    b5bm_01bb_odBoxOk 3
      ⟨263, 267, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_138 :
    b5bm_01bb_odBoxOk 3
      ⟨267, 271, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_139 :
    b5bm_01bb_odBoxOk 3
      ⟨271, 275, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_140 :
    b5bm_01bb_odBoxOk 3
      ⟨275, 279, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_141 :
    b5bm_01bb_odBoxOk 3
      ⟨279, 283, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_142 :
    b5bm_01bb_odBoxOk 3
      ⟨283, 287, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_143 :
    b5bm_01bb_odBoxOk 3
      ⟨287, 291, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_144 :
    b5bm_01bb_odBoxOk 3
      ⟨291, 299, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_145 :
    b5bm_01bb_odBoxOk 3
      ⟨299, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_146 :
    b5bm_01bb_odBoxOk 3
      ⟨307, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_147 :
    b5bm_01bb_odBoxOk 3
      ⟨315, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_148 :
    b5bm_01bb_odBoxOk 3
      ⟨323, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_149 :
    b5bm_01bb_odBoxOk 3
      ⟨331, 339, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_150 :
    b5bm_01bb_odBoxOk 3
      ⟨339, 347, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_151 :
    b5bm_01bb_odBoxOk 3
      ⟨347, 355, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_152 :
    b5bm_01bb_odBoxOk 3
      ⟨355, 363, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_153 :
    b5bm_01bb_odBoxOk 3
      ⟨363, 371, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_154 :
    b5bm_01bb_odBoxOk 3
      ⟨371, 379, 32, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_155 :
    b5bm_01bb_odBoxOk 3
      ⟨379, 387, 32, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_156 :
    b5bm_01bb_odBoxOk 3
      ⟨387, 395, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_157 :
    b5bm_01bb_odBoxOk 3
      ⟨395, 403, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_158 :
    b5bm_01bb_odBoxOk 3
      ⟨403, 411, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_159 :
    b5bm_01bb_odBoxOk 3
      ⟨411, 419, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_160 :
    b5bm_01bb_odBoxOk 3
      ⟨419, 427, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_161 :
    b5bm_01bb_odBoxOk 3
      ⟨427, 435, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_162 :
    b5bm_01bb_odBoxOk 3
      ⟨435, 443, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_163 :
    b5bm_01bb_odBoxOk 3
      ⟨443, 451, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_164 :
    b5bm_01bb_odBoxOk 3
      ⟨451, 467, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_165 :
    b5bm_01bb_odBoxOk 3
      ⟨467, 483, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_166 :
    b5bm_01bb_odBoxOk 3
      ⟨483, 499, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_167 :
    b5bm_01bb_odBoxOk 3
      ⟨499, 515, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_168 :
    b5bm_01bb_odBoxOk 3
      ⟨515, 531, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_169 :
    b5bm_01bb_odBoxOk 3
      ⟨531, 547, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_170 :
    b5bm_01bb_odBoxOk 3
      ⟨547, 563, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_171 :
    b5bm_01bb_odBoxOk 3
      ⟨563, 579, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_172 :
    b5bm_01bb_odBoxOk 3
      ⟨579, 595, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_173 :
    b5bm_01bb_odBoxOk 3
      ⟨595, 611, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_174 :
    b5bm_01bb_odBoxOk 3
      ⟨611, 627, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_175 :
    b5bm_01bb_odBoxOk 3
      ⟨627, 643, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_176 :
    b5bm_01bb_odBoxOk 3
      ⟨643, 675, 32, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_177 :
    b5bm_01bb_odBoxOk 3
      ⟨675, 707, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_178 :
    b5bm_01bb_odBoxOk 3
      ⟨707, 739, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_179 :
    b5bm_01bb_odBoxOk 3
      ⟨739, 771, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_180 :
    b5bm_01bb_odBoxOk 3
      ⟨771, 803, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_181 :
    b5bm_01bb_odBoxOk 3
      ⟨803, 835, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_182 :
    b5bm_01bb_odBoxOk 3
      ⟨835, 867, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_183 :
    b5bm_01bb_odBoxOk 3
      ⟨867, 899, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_184 :
    b5bm_01bb_odBoxOk 3
      ⟨899, 931, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_185 :
    b5bm_01bb_odBoxOk 3
      ⟨931, 963, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_186 :
    b5bm_01bb_odBoxOk 3
      ⟨963, 1027, 32, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_187 :
    b5bm_01bb_odBoxOk 3
      ⟨1027, 1091, 32, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_188 :
    b5bm_01bb_odBoxOk 3
      ⟨1091, 1155, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_189 :
    b5bm_01bb_odBoxOk 3
      ⟨1155, 1219, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_190 :
    b5bm_01bb_odBoxOk 3
      ⟨1219, 1283, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_191 :
    b5bm_01bb_odBoxOk 3
      ⟨1283, 1347, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_192 :
    b5bm_01bb_odBoxOk 3
      ⟨1347, 1411, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_193 :
    b5bm_01bb_odBoxOk 3
      ⟨2822, 2947, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_194 :
    b5bm_01bb_odBoxOk 3
      ⟨2947, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 3
      48 1
      319 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 3
      48 1
      4 1 (b5bm_01bb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_59 <|
  hr
private theorem b5bm_01bb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 3
      48 1
      207 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 3
      48 1
      319 64 (b5bm_01bb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_119 <|
  hr
private theorem b5bm_01bb_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 3
      48 1
      771 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 3
      48 1
      207 32 (b5bm_01bb_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_179 <|
  hr
private theorem b5bm_01bb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 3
      48 1
      771 32 b5bm_01bb_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od3_194 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bm_01bb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 3
      48 1
      4 1 b5bm_01bb_od3_boxes = true :=
  b5bm_01bb_od3_ok_s0 <|
  b5bm_01bb_od3_ok_s1 <|
  b5bm_01bb_od3_ok_s2 <|
  b5bm_01bb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
