/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B01abbCore

/-!
# Mixed Odd Chunk 3 for `[0.517787,0.517875]x[1.39825,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r2b_01abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2b_01abb_od3_0 :
    b6r2b_01abb_odBoxOk 3
      ⟨256, 257, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_1 :
    b6r2b_01abb_odBoxOk 3
      ⟨257, 259, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_2 :
    b6r2b_01abb_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_3 :
    b6r2b_01abb_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_4 :
    b6r2b_01abb_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_5 :
    b6r2b_01abb_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_6 :
    b6r2b_01abb_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_7 :
    b6r2b_01abb_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_8 :
    b6r2b_01abb_odBoxOk 3
      ⟨271, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_9 :
    b6r2b_01abb_odBoxOk 3
      ⟨273, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_10 :
    b6r2b_01abb_odBoxOk 3
      ⟨275, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_11 :
    b6r2b_01abb_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_12 :
    b6r2b_01abb_odBoxOk 3
      ⟨279, 281, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_13 :
    b6r2b_01abb_odBoxOk 3
      ⟨281, 282, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_14 :
    b6r2b_01abb_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_15 :
    b6r2b_01abb_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_16 :
    b6r2b_01abb_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_17 :
    b6r2b_01abb_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_18 :
    b6r2b_01abb_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_19 :
    b6r2b_01abb_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_20 :
    b6r2b_01abb_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_21 :
    b6r2b_01abb_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_22 :
    b6r2b_01abb_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_23 :
    b6r2b_01abb_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_24 :
    b6r2b_01abb_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_25 :
    b6r2b_01abb_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_26 :
    b6r2b_01abb_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_27 :
    b6r2b_01abb_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_28 :
    b6r2b_01abb_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_29 :
    b6r2b_01abb_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_30 :
    b6r2b_01abb_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_31 :
    b6r2b_01abb_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_32 :
    b6r2b_01abb_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_33 :
    b6r2b_01abb_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_34 :
    b6r2b_01abb_odBoxOk 3
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_35 :
    b6r2b_01abb_odBoxOk 3
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_36 :
    b6r2b_01abb_odBoxOk 3
      ⟨592, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_37 :
    b6r2b_01abb_odBoxOk 3
      ⟨593, 594, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_38 :
    b6r2b_01abb_odBoxOk 3
      ⟨594, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_39 :
    b6r2b_01abb_odBoxOk 3
      ⟨595, 596, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_40 :
    b6r2b_01abb_odBoxOk 3
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_41 :
    b6r2b_01abb_odBoxOk 3
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_42 :
    b6r2b_01abb_odBoxOk 3
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_43 :
    b6r2b_01abb_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_44 :
    b6r2b_01abb_odBoxOk 3
      ⟨600, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_45 :
    b6r2b_01abb_odBoxOk 3
      ⟨601, 602, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_46 :
    b6r2b_01abb_odBoxOk 3
      ⟨602, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_47 :
    b6r2b_01abb_odBoxOk 3
      ⟨603, 604, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_48 :
    b6r2b_01abb_odBoxOk 3
      ⟨604, 605, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_49 :
    b6r2b_01abb_odBoxOk 3
      ⟨605, 606, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_50 :
    b6r2b_01abb_odBoxOk 3
      ⟨303, 304, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_51 :
    b6r2b_01abb_odBoxOk 3
      ⟨304, 305, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_52 :
    b6r2b_01abb_odBoxOk 3
      ⟨305, 306, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_53 :
    b6r2b_01abb_odBoxOk 3
      ⟨306, 307, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_54 :
    b6r2b_01abb_odBoxOk 3
      ⟨307, 308, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_55 :
    b6r2b_01abb_odBoxOk 3
      ⟨308, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_56 :
    b6r2b_01abb_odBoxOk 3
      ⟨309, 310, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_57 :
    b6r2b_01abb_odBoxOk 3
      ⟨310, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_58 :
    b6r2b_01abb_odBoxOk 3
      ⟨311, 312, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_59 :
    b6r2b_01abb_odBoxOk 3
      ⟨312, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_60 :
    b6r2b_01abb_odBoxOk 3
      ⟨313, 314, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_61 :
    b6r2b_01abb_odBoxOk 3
      ⟨314, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_62 :
    b6r2b_01abb_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_63 :
    b6r2b_01abb_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_64 :
    b6r2b_01abb_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_65 :
    b6r2b_01abb_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_66 :
    b6r2b_01abb_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_67 :
    b6r2b_01abb_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_68 :
    b6r2b_01abb_odBoxOk 3
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_69 :
    b6r2b_01abb_odBoxOk 3
      ⟨322, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_70 :
    b6r2b_01abb_odBoxOk 3
      ⟨323, 324, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_71 :
    b6r2b_01abb_odBoxOk 3
      ⟨324, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_72 :
    b6r2b_01abb_odBoxOk 3
      ⟨325, 326, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_73 :
    b6r2b_01abb_odBoxOk 3
      ⟨326, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_74 :
    b6r2b_01abb_odBoxOk 3
      ⟨327, 328, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_75 :
    b6r2b_01abb_odBoxOk 3
      ⟨328, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_76 :
    b6r2b_01abb_odBoxOk 3
      ⟨329, 330, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_77 :
    b6r2b_01abb_odBoxOk 3
      ⟨330, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_78 :
    b6r2b_01abb_odBoxOk 3
      ⟨331, 332, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_79 :
    b6r2b_01abb_odBoxOk 3
      ⟨332, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_80 :
    b6r2b_01abb_odBoxOk 3
      ⟨333, 334, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_81 :
    b6r2b_01abb_odBoxOk 3
      ⟨334, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_82 :
    b6r2b_01abb_odBoxOk 3
      ⟨335, 336, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_83 :
    b6r2b_01abb_odBoxOk 3
      ⟨336, 337, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_84 :
    b6r2b_01abb_odBoxOk 3
      ⟨337, 338, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_85 :
    b6r2b_01abb_odBoxOk 3
      ⟨338, 339, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_86 :
    b6r2b_01abb_odBoxOk 3
      ⟨339, 340, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_87 :
    b6r2b_01abb_odBoxOk 3
      ⟨340, 341, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_88 :
    b6r2b_01abb_odBoxOk 3
      ⟨341, 342, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_89 :
    b6r2b_01abb_odBoxOk 3
      ⟨342, 343, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_90 :
    b6r2b_01abb_odBoxOk 3
      ⟨343, 344, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_91 :
    b6r2b_01abb_odBoxOk 3
      ⟨344, 345, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_92 :
    b6r2b_01abb_odBoxOk 3
      ⟨345, 346, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_93 :
    b6r2b_01abb_odBoxOk 3
      ⟨346, 347, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_94 :
    b6r2b_01abb_odBoxOk 3
      ⟨347, 348, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_95 :
    b6r2b_01abb_odBoxOk 3
      ⟨348, 349, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_96 :
    b6r2b_01abb_odBoxOk 3
      ⟨349, 351, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_97 :
    b6r2b_01abb_odBoxOk 3
      ⟨351, 353, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_98 :
    b6r2b_01abb_odBoxOk 3
      ⟨353, 355, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_99 :
    b6r2b_01abb_odBoxOk 3
      ⟨355, 357, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_100 :
    b6r2b_01abb_odBoxOk 3
      ⟨357, 359, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_101 :
    b6r2b_01abb_odBoxOk 3
      ⟨359, 361, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_102 :
    b6r2b_01abb_odBoxOk 3
      ⟨361, 363, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_103 :
    b6r2b_01abb_odBoxOk 3
      ⟨363, 365, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_104 :
    b6r2b_01abb_odBoxOk 3
      ⟨365, 367, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_105 :
    b6r2b_01abb_odBoxOk 3
      ⟨367, 369, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_106 :
    b6r2b_01abb_odBoxOk 3
      ⟨369, 371, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_107 :
    b6r2b_01abb_odBoxOk 3
      ⟨371, 373, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_108 :
    b6r2b_01abb_odBoxOk 3
      ⟨373, 375, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_109 :
    b6r2b_01abb_odBoxOk 3
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_110 :
    b6r2b_01abb_odBoxOk 3
      ⟨377, 381, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_111 :
    b6r2b_01abb_odBoxOk 3
      ⟨381, 385, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_112 :
    b6r2b_01abb_odBoxOk 3
      ⟨385, 389, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_113 :
    b6r2b_01abb_odBoxOk 3
      ⟨389, 393, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_114 :
    b6r2b_01abb_odBoxOk 3
      ⟨393, 397, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_115 :
    b6r2b_01abb_odBoxOk 3
      ⟨397, 401, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_116 :
    b6r2b_01abb_odBoxOk 3
      ⟨401, 405, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_117 :
    b6r2b_01abb_odBoxOk 3
      ⟨405, 409, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_118 :
    b6r2b_01abb_odBoxOk 3
      ⟨409, 413, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_119 :
    b6r2b_01abb_odBoxOk 3
      ⟨413, 417, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_120 :
    b6r2b_01abb_odBoxOk 3
      ⟨417, 421, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_121 :
    b6r2b_01abb_odBoxOk 3
      ⟨421, 425, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_122 :
    b6r2b_01abb_odBoxOk 3
      ⟨425, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_123 :
    b6r2b_01abb_odBoxOk 3
      ⟨433, 441, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_124 :
    b6r2b_01abb_odBoxOk 3
      ⟨441, 449, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_125 :
    b6r2b_01abb_odBoxOk 3
      ⟨449, 457, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_126 :
    b6r2b_01abb_odBoxOk 3
      ⟨457, 465, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_127 :
    b6r2b_01abb_odBoxOk 3
      ⟨465, 473, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_128 :
    b6r2b_01abb_odBoxOk 3
      ⟨473, 481, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_129 :
    b6r2b_01abb_odBoxOk 3
      ⟨481, 489, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_130 :
    b6r2b_01abb_odBoxOk 3
      ⟨489, 497, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_131 :
    b6r2b_01abb_odBoxOk 3
      ⟨497, 505, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_132 :
    b6r2b_01abb_odBoxOk 3
      ⟨505, 513, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_133 :
    b6r2b_01abb_odBoxOk 3
      ⟨513, 521, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_134 :
    b6r2b_01abb_odBoxOk 3
      ⟨521, 529, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_135 :
    b6r2b_01abb_odBoxOk 3
      ⟨529, 537, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_136 :
    b6r2b_01abb_odBoxOk 3
      ⟨537, 545, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_137 :
    b6r2b_01abb_odBoxOk 3
      ⟨545, 553, 64, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_138 :
    b6r2b_01abb_odBoxOk 3
      ⟨553, 569, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_139 :
    b6r2b_01abb_odBoxOk 3
      ⟨569, 585, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_140 :
    b6r2b_01abb_odBoxOk 3
      ⟨585, 601, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_141 :
    b6r2b_01abb_odBoxOk 3
      ⟨601, 617, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_142 :
    b6r2b_01abb_odBoxOk 3
      ⟨617, 633, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_143 :
    b6r2b_01abb_odBoxOk 3
      ⟨633, 649, 64, 39, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_144 :
    b6r2b_01abb_odBoxOk 3
      ⟨649, 665, 64, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_145 :
    b6r2b_01abb_odBoxOk 3
      ⟨665, 681, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_146 :
    b6r2b_01abb_odBoxOk 3
      ⟨681, 697, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_147 :
    b6r2b_01abb_odBoxOk 3
      ⟨697, 713, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_148 :
    b6r2b_01abb_odBoxOk 3
      ⟨713, 729, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_149 :
    b6r2b_01abb_odBoxOk 3
      ⟨729, 745, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_150 :
    b6r2b_01abb_odBoxOk 3
      ⟨745, 761, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_151 :
    b6r2b_01abb_odBoxOk 3
      ⟨761, 777, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_152 :
    b6r2b_01abb_odBoxOk 3
      ⟨777, 793, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_153 :
    b6r2b_01abb_odBoxOk 3
      ⟨793, 809, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_154 :
    b6r2b_01abb_odBoxOk 3
      ⟨809, 825, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_155 :
    b6r2b_01abb_odBoxOk 3
      ⟨825, 841, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_156 :
    b6r2b_01abb_odBoxOk 3
      ⟨841, 857, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_157 :
    b6r2b_01abb_odBoxOk 3
      ⟨857, 873, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_158 :
    b6r2b_01abb_odBoxOk 3
      ⟨873, 889, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_159 :
    b6r2b_01abb_odBoxOk 3
      ⟨889, 905, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_160 :
    b6r2b_01abb_odBoxOk 3
      ⟨905, 937, 64, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_161 :
    b6r2b_01abb_odBoxOk 3
      ⟨937, 969, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_162 :
    b6r2b_01abb_odBoxOk 3
      ⟨969, 1001, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_163 :
    b6r2b_01abb_odBoxOk 3
      ⟨1001, 1033, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_164 :
    b6r2b_01abb_odBoxOk 3
      ⟨1033, 1065, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_165 :
    b6r2b_01abb_odBoxOk 3
      ⟨1065, 1097, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_166 :
    b6r2b_01abb_odBoxOk 3
      ⟨1097, 1129, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_167 :
    b6r2b_01abb_odBoxOk 3
      ⟨1129, 1161, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_168 :
    b6r2b_01abb_odBoxOk 3
      ⟨1161, 1193, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_169 :
    b6r2b_01abb_odBoxOk 3
      ⟨1193, 1225, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_170 :
    b6r2b_01abb_odBoxOk 3
      ⟨1225, 1257, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_171 :
    b6r2b_01abb_odBoxOk 3
      ⟨1257, 1289, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_172 :
    b6r2b_01abb_odBoxOk 3
      ⟨1289, 1321, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_173 :
    b6r2b_01abb_odBoxOk 3
      ⟨1321, 1385, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_174 :
    b6r2b_01abb_odBoxOk 3
      ⟨1385, 1449, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_175 :
    b6r2b_01abb_odBoxOk 3
      ⟨1449, 1513, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_176 :
    b6r2b_01abb_odBoxOk 3
      ⟨1513, 1577, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_177 :
    b6r2b_01abb_odBoxOk 3
      ⟨1577, 1641, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_178 :
    b6r2b_01abb_odBoxOk 3
      ⟨1641, 1705, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_179 :
    b6r2b_01abb_odBoxOk 3
      ⟨1705, 1769, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_180 :
    b6r2b_01abb_odBoxOk 3
      ⟨1769, 1833, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_181 :
    b6r2b_01abb_odBoxOk 3
      ⟨1833, 1897, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_182 :
    b6r2b_01abb_odBoxOk 3
      ⟨1897, 1961, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_183 :
    b6r2b_01abb_odBoxOk 3
      ⟨1961, 2025, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_184 :
    b6r2b_01abb_odBoxOk 3
      ⟨2025, 2153, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_185 :
    b6r2b_01abb_odBoxOk 3
      ⟨2153, 2281, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_186 :
    b6r2b_01abb_odBoxOk 3
      ⟨2281, 2409, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_187 :
    b6r2b_01abb_odBoxOk 3
      ⟨2409, 2537, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_188 :
    b6r2b_01abb_odBoxOk 3
      ⟨2537, 2665, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_189 :
    b6r2b_01abb_odBoxOk 3
      ⟨2665, 2793, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_190 :
    b6r2b_01abb_odBoxOk 3
      ⟨2793, 2921, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_191 :
    b6r2b_01abb_odBoxOk 3
      ⟨2921, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01abb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01abb_pPos b6r2b_01abb_pNeg b6r2b_01abb_pPosCol b6r2b_01abb_pNegCol
      41423 41430 111860 111880 80000 3
      48 1
      313 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01abb_pPos b6r2b_01abb_pNeg b6r2b_01abb_pPosCol b6r2b_01abb_pNegCol
      41423 41430 111860 111880 80000 3
      48 1
      4 1 (b6r2b_01abb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_59 <|
  hr
private theorem b6r2b_01abb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01abb_pPos b6r2b_01abb_pNeg b6r2b_01abb_pPosCol b6r2b_01abb_pNegCol
      41423 41430 111860 111880 80000 3
      48 1
      417 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01abb_pPos b6r2b_01abb_pNeg b6r2b_01abb_pPosCol b6r2b_01abb_pNegCol
      41423 41430 111860 111880 80000 3
      48 1
      313 64 (b6r2b_01abb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_119 <|
  hr
private theorem b6r2b_01abb_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01abb_pPos b6r2b_01abb_pNeg b6r2b_01abb_pPosCol b6r2b_01abb_pNegCol
      41423 41430 111860 111880 80000 3
      48 1
      1769 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01abb_pPos b6r2b_01abb_pNeg b6r2b_01abb_pPosCol b6r2b_01abb_pNegCol
      41423 41430 111860 111880 80000 3
      48 1
      417 64 (b6r2b_01abb_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_179 <|
  hr
private theorem b6r2b_01abb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01abb_pPos b6r2b_01abb_pNeg b6r2b_01abb_pPosCol b6r2b_01abb_pNegCol
      41423 41430 111860 111880 80000 3
      48 1
      1769 64 b6r2b_01abb_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01abb_od3_191 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r2b_01abb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01abb_pPos b6r2b_01abb_pNeg b6r2b_01abb_pPosCol b6r2b_01abb_pNegCol
      41423 41430 111860 111880 80000 3
      48 1
      4 1 b6r2b_01abb_od3_boxes = true :=
  b6r2b_01abb_od3_ok_s0 <|
  b6r2b_01abb_od3_ok_s1 <|
  b6r2b_01abb_od3_ok_s2 <|
  b6r2b_01abb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
