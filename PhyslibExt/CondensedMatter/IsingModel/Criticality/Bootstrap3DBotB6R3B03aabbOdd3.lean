/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3B03aabbCore

/-!
# Mixed Odd Chunk 3 for `[0.517744,0.517787]x[1.398875,1.399]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b6r3b_03aabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3b_03aabb_od3_0 :
    b6r3b_03aabb_odBoxOk 3
      ⟨256, 257, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_1 :
    b6r3b_03aabb_odBoxOk 3
      ⟨257, 259, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_2 :
    b6r3b_03aabb_odBoxOk 3
      ⟨259, 261, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_3 :
    b6r3b_03aabb_odBoxOk 3
      ⟨261, 263, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_4 :
    b6r3b_03aabb_odBoxOk 3
      ⟨263, 265, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_5 :
    b6r3b_03aabb_odBoxOk 3
      ⟨265, 267, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_6 :
    b6r3b_03aabb_odBoxOk 3
      ⟨267, 269, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_7 :
    b6r3b_03aabb_odBoxOk 3
      ⟨269, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_8 :
    b6r3b_03aabb_odBoxOk 3
      ⟨271, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_9 :
    b6r3b_03aabb_odBoxOk 3
      ⟨273, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_10 :
    b6r3b_03aabb_odBoxOk 3
      ⟨275, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_11 :
    b6r3b_03aabb_odBoxOk 3
      ⟨277, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_12 :
    b6r3b_03aabb_odBoxOk 3
      ⟨279, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_13 :
    b6r3b_03aabb_odBoxOk 3
      ⟨281, 283, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_14 :
    b6r3b_03aabb_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_15 :
    b6r3b_03aabb_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_16 :
    b6r3b_03aabb_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_17 :
    b6r3b_03aabb_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_18 :
    b6r3b_03aabb_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_19 :
    b6r3b_03aabb_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_20 :
    b6r3b_03aabb_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_21 :
    b6r3b_03aabb_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_22 :
    b6r3b_03aabb_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_23 :
    b6r3b_03aabb_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_24 :
    b6r3b_03aabb_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_25 :
    b6r3b_03aabb_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_26 :
    b6r3b_03aabb_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_27 :
    b6r3b_03aabb_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_28 :
    b6r3b_03aabb_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_29 :
    b6r3b_03aabb_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_30 :
    b6r3b_03aabb_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_31 :
    b6r3b_03aabb_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_32 :
    b6r3b_03aabb_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_33 :
    b6r3b_03aabb_odBoxOk 3
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_34 :
    b6r3b_03aabb_odBoxOk 3
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_35 :
    b6r3b_03aabb_odBoxOk 3
      ⟨592, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_36 :
    b6r3b_03aabb_odBoxOk 3
      ⟨593, 594, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_37 :
    b6r3b_03aabb_odBoxOk 3
      ⟨594, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_38 :
    b6r3b_03aabb_odBoxOk 3
      ⟨595, 596, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_39 :
    b6r3b_03aabb_odBoxOk 3
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_40 :
    b6r3b_03aabb_odBoxOk 3
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_41 :
    b6r3b_03aabb_odBoxOk 3
      ⟨598, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_42 :
    b6r3b_03aabb_odBoxOk 3
      ⟨599, 600, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_43 :
    b6r3b_03aabb_odBoxOk 3
      ⟨600, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_44 :
    b6r3b_03aabb_odBoxOk 3
      ⟨601, 602, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_45 :
    b6r3b_03aabb_odBoxOk 3
      ⟨602, 603, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_46 :
    b6r3b_03aabb_odBoxOk 3
      ⟨603, 604, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_47 :
    b6r3b_03aabb_odBoxOk 3
      ⟨302, 303, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_48 :
    b6r3b_03aabb_odBoxOk 3
      ⟨303, 304, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_49 :
    b6r3b_03aabb_odBoxOk 3
      ⟨304, 305, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_50 :
    b6r3b_03aabb_odBoxOk 3
      ⟨305, 306, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_51 :
    b6r3b_03aabb_odBoxOk 3
      ⟨306, 307, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_52 :
    b6r3b_03aabb_odBoxOk 3
      ⟨307, 308, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_53 :
    b6r3b_03aabb_odBoxOk 3
      ⟨308, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_54 :
    b6r3b_03aabb_odBoxOk 3
      ⟨309, 310, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_55 :
    b6r3b_03aabb_odBoxOk 3
      ⟨310, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_56 :
    b6r3b_03aabb_odBoxOk 3
      ⟨311, 312, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_57 :
    b6r3b_03aabb_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_58 :
    b6r3b_03aabb_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_59 :
    b6r3b_03aabb_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_60 :
    b6r3b_03aabb_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_61 :
    b6r3b_03aabb_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_62 :
    b6r3b_03aabb_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_63 :
    b6r3b_03aabb_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_64 :
    b6r3b_03aabb_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_65 :
    b6r3b_03aabb_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_66 :
    b6r3b_03aabb_odBoxOk 3
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_67 :
    b6r3b_03aabb_odBoxOk 3
      ⟨322, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_68 :
    b6r3b_03aabb_odBoxOk 3
      ⟨323, 324, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_69 :
    b6r3b_03aabb_odBoxOk 3
      ⟨324, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_70 :
    b6r3b_03aabb_odBoxOk 3
      ⟨325, 326, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_71 :
    b6r3b_03aabb_odBoxOk 3
      ⟨326, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_72 :
    b6r3b_03aabb_odBoxOk 3
      ⟨327, 328, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_73 :
    b6r3b_03aabb_odBoxOk 3
      ⟨328, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_74 :
    b6r3b_03aabb_odBoxOk 3
      ⟨329, 330, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_75 :
    b6r3b_03aabb_odBoxOk 3
      ⟨330, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_76 :
    b6r3b_03aabb_odBoxOk 3
      ⟨331, 332, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_77 :
    b6r3b_03aabb_odBoxOk 3
      ⟨332, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_78 :
    b6r3b_03aabb_odBoxOk 3
      ⟨333, 334, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_79 :
    b6r3b_03aabb_odBoxOk 3
      ⟨334, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_80 :
    b6r3b_03aabb_odBoxOk 3
      ⟨335, 336, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_81 :
    b6r3b_03aabb_odBoxOk 3
      ⟨336, 337, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_82 :
    b6r3b_03aabb_odBoxOk 3
      ⟨337, 338, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_83 :
    b6r3b_03aabb_odBoxOk 3
      ⟨338, 339, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_84 :
    b6r3b_03aabb_odBoxOk 3
      ⟨339, 340, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_85 :
    b6r3b_03aabb_odBoxOk 3
      ⟨340, 341, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_86 :
    b6r3b_03aabb_odBoxOk 3
      ⟨341, 342, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_87 :
    b6r3b_03aabb_odBoxOk 3
      ⟨342, 343, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_88 :
    b6r3b_03aabb_odBoxOk 3
      ⟨343, 344, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_89 :
    b6r3b_03aabb_odBoxOk 3
      ⟨344, 345, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_90 :
    b6r3b_03aabb_odBoxOk 3
      ⟨345, 346, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_91 :
    b6r3b_03aabb_odBoxOk 3
      ⟨346, 347, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_92 :
    b6r3b_03aabb_odBoxOk 3
      ⟨347, 348, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_93 :
    b6r3b_03aabb_odBoxOk 3
      ⟨348, 349, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_94 :
    b6r3b_03aabb_odBoxOk 3
      ⟨349, 350, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_95 :
    b6r3b_03aabb_odBoxOk 3
      ⟨350, 351, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_96 :
    b6r3b_03aabb_odBoxOk 3
      ⟨351, 352, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_97 :
    b6r3b_03aabb_odBoxOk 3
      ⟨352, 353, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_98 :
    b6r3b_03aabb_odBoxOk 3
      ⟨353, 354, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_99 :
    b6r3b_03aabb_odBoxOk 3
      ⟨354, 355, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_100 :
    b6r3b_03aabb_odBoxOk 3
      ⟨355, 356, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_101 :
    b6r3b_03aabb_odBoxOk 3
      ⟨356, 357, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_102 :
    b6r3b_03aabb_odBoxOk 3
      ⟨357, 359, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_103 :
    b6r3b_03aabb_odBoxOk 3
      ⟨359, 361, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_104 :
    b6r3b_03aabb_odBoxOk 3
      ⟨361, 363, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_105 :
    b6r3b_03aabb_odBoxOk 3
      ⟨363, 365, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_106 :
    b6r3b_03aabb_odBoxOk 3
      ⟨365, 367, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_107 :
    b6r3b_03aabb_odBoxOk 3
      ⟨367, 369, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_108 :
    b6r3b_03aabb_odBoxOk 3
      ⟨369, 371, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_109 :
    b6r3b_03aabb_odBoxOk 3
      ⟨371, 373, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_110 :
    b6r3b_03aabb_odBoxOk 3
      ⟨373, 375, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_111 :
    b6r3b_03aabb_odBoxOk 3
      ⟨375, 377, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_112 :
    b6r3b_03aabb_odBoxOk 3
      ⟨377, 379, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_113 :
    b6r3b_03aabb_odBoxOk 3
      ⟨379, 381, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_114 :
    b6r3b_03aabb_odBoxOk 3
      ⟨381, 383, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_115 :
    b6r3b_03aabb_odBoxOk 3
      ⟨383, 387, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_116 :
    b6r3b_03aabb_odBoxOk 3
      ⟨387, 391, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_117 :
    b6r3b_03aabb_odBoxOk 3
      ⟨391, 395, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_118 :
    b6r3b_03aabb_odBoxOk 3
      ⟨395, 399, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_119 :
    b6r3b_03aabb_odBoxOk 3
      ⟨399, 403, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_120 :
    b6r3b_03aabb_odBoxOk 3
      ⟨403, 407, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_121 :
    b6r3b_03aabb_odBoxOk 3
      ⟨407, 411, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_122 :
    b6r3b_03aabb_odBoxOk 3
      ⟨411, 415, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_123 :
    b6r3b_03aabb_odBoxOk 3
      ⟨415, 419, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_124 :
    b6r3b_03aabb_odBoxOk 3
      ⟨419, 423, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_125 :
    b6r3b_03aabb_odBoxOk 3
      ⟨423, 427, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_126 :
    b6r3b_03aabb_odBoxOk 3
      ⟨427, 431, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_127 :
    b6r3b_03aabb_odBoxOk 3
      ⟨431, 439, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_128 :
    b6r3b_03aabb_odBoxOk 3
      ⟨439, 447, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_129 :
    b6r3b_03aabb_odBoxOk 3
      ⟨447, 455, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_130 :
    b6r3b_03aabb_odBoxOk 3
      ⟨455, 463, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_131 :
    b6r3b_03aabb_odBoxOk 3
      ⟨463, 471, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_132 :
    b6r3b_03aabb_odBoxOk 3
      ⟨471, 479, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_133 :
    b6r3b_03aabb_odBoxOk 3
      ⟨479, 487, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_134 :
    b6r3b_03aabb_odBoxOk 3
      ⟨487, 495, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_135 :
    b6r3b_03aabb_odBoxOk 3
      ⟨495, 503, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_136 :
    b6r3b_03aabb_odBoxOk 3
      ⟨503, 511, 64, 41, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_137 :
    b6r3b_03aabb_odBoxOk 3
      ⟨511, 519, 64, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_138 :
    b6r3b_03aabb_odBoxOk 3
      ⟨519, 527, 64, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_139 :
    b6r3b_03aabb_odBoxOk 3
      ⟨527, 535, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_140 :
    b6r3b_03aabb_odBoxOk 3
      ⟨535, 543, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_141 :
    b6r3b_03aabb_odBoxOk 3
      ⟨543, 551, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_142 :
    b6r3b_03aabb_odBoxOk 3
      ⟨551, 559, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_143 :
    b6r3b_03aabb_odBoxOk 3
      ⟨559, 567, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_144 :
    b6r3b_03aabb_odBoxOk 3
      ⟨567, 583, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_145 :
    b6r3b_03aabb_odBoxOk 3
      ⟨583, 599, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_146 :
    b6r3b_03aabb_odBoxOk 3
      ⟨599, 615, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_147 :
    b6r3b_03aabb_odBoxOk 3
      ⟨615, 631, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_148 :
    b6r3b_03aabb_odBoxOk 3
      ⟨631, 647, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_149 :
    b6r3b_03aabb_odBoxOk 3
      ⟨647, 663, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_150 :
    b6r3b_03aabb_odBoxOk 3
      ⟨663, 679, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_151 :
    b6r3b_03aabb_odBoxOk 3
      ⟨679, 695, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_152 :
    b6r3b_03aabb_odBoxOk 3
      ⟨695, 711, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_153 :
    b6r3b_03aabb_odBoxOk 3
      ⟨711, 727, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_154 :
    b6r3b_03aabb_odBoxOk 3
      ⟨727, 743, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_155 :
    b6r3b_03aabb_odBoxOk 3
      ⟨743, 759, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_156 :
    b6r3b_03aabb_odBoxOk 3
      ⟨759, 775, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_157 :
    b6r3b_03aabb_odBoxOk 3
      ⟨775, 791, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_158 :
    b6r3b_03aabb_odBoxOk 3
      ⟨791, 807, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_159 :
    b6r3b_03aabb_odBoxOk 3
      ⟨807, 823, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_160 :
    b6r3b_03aabb_odBoxOk 3
      ⟨823, 839, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_161 :
    b6r3b_03aabb_odBoxOk 3
      ⟨839, 855, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_162 :
    b6r3b_03aabb_odBoxOk 3
      ⟨855, 871, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_163 :
    b6r3b_03aabb_odBoxOk 3
      ⟨871, 887, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_164 :
    b6r3b_03aabb_odBoxOk 3
      ⟨887, 903, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_165 :
    b6r3b_03aabb_odBoxOk 3
      ⟨903, 935, 64, 34, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_166 :
    b6r3b_03aabb_odBoxOk 3
      ⟨935, 967, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_167 :
    b6r3b_03aabb_odBoxOk 3
      ⟨967, 999, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_168 :
    b6r3b_03aabb_odBoxOk 3
      ⟨999, 1031, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_169 :
    b6r3b_03aabb_odBoxOk 3
      ⟨1031, 1063, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_170 :
    b6r3b_03aabb_odBoxOk 3
      ⟨1063, 1095, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_171 :
    b6r3b_03aabb_odBoxOk 3
      ⟨1095, 1127, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_172 :
    b6r3b_03aabb_odBoxOk 3
      ⟨1127, 1159, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_173 :
    b6r3b_03aabb_odBoxOk 3
      ⟨1159, 1191, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_174 :
    b6r3b_03aabb_odBoxOk 3
      ⟨1191, 1223, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_175 :
    b6r3b_03aabb_odBoxOk 3
      ⟨1223, 1255, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_176 :
    b6r3b_03aabb_odBoxOk 3
      ⟨1255, 1287, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_177 :
    b6r3b_03aabb_odBoxOk 3
      ⟨1287, 1319, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_178 :
    b6r3b_03aabb_odBoxOk 3
      ⟨1319, 1383, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_179 :
    b6r3b_03aabb_odBoxOk 3
      ⟨1383, 1447, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_180 :
    b6r3b_03aabb_odBoxOk 3
      ⟨1447, 1511, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_181 :
    b6r3b_03aabb_odBoxOk 3
      ⟨1511, 1575, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_182 :
    b6r3b_03aabb_odBoxOk 3
      ⟨1575, 1639, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_183 :
    b6r3b_03aabb_odBoxOk 3
      ⟨1639, 1703, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_184 :
    b6r3b_03aabb_odBoxOk 3
      ⟨1703, 1767, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_185 :
    b6r3b_03aabb_odBoxOk 3
      ⟨1767, 1831, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_186 :
    b6r3b_03aabb_odBoxOk 3
      ⟨1831, 1895, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_187 :
    b6r3b_03aabb_odBoxOk 3
      ⟨1895, 1959, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_188 :
    b6r3b_03aabb_odBoxOk 3
      ⟨1959, 2023, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_189 :
    b6r3b_03aabb_odBoxOk 3
      ⟨2023, 2151, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_190 :
    b6r3b_03aabb_odBoxOk 3
      ⟨2151, 2279, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_191 :
    b6r3b_03aabb_odBoxOk 3
      ⟨2279, 2407, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_192 :
    b6r3b_03aabb_odBoxOk 3
      ⟨2407, 2535, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_193 :
    b6r3b_03aabb_odBoxOk 3
      ⟨2535, 2663, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_194 :
    b6r3b_03aabb_odBoxOk 3
      ⟨2663, 2791, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_195 :
    b6r3b_03aabb_odBoxOk 3
      ⟨2791, 2919, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_196 :
    b6r3b_03aabb_odBoxOk 3
      ⟨2919, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_03aabb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_03aabb_pPos b6r3b_03aabb_pNeg b6r3b_03aabb_pPosCol b6r3b_03aabb_pNegCol
      82839 82846 223820 223840 160000 3
      48 1
      315 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_03aabb_pPos b6r3b_03aabb_pNeg b6r3b_03aabb_pPosCol b6r3b_03aabb_pNegCol
      82839 82846 223820 223840 160000 3
      48 1
      4 1 (b6r3b_03aabb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_59 <|
  hr
private theorem b6r3b_03aabb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_03aabb_pPos b6r3b_03aabb_pNeg b6r3b_03aabb_pPosCol b6r3b_03aabb_pNegCol
      82839 82846 223820 223840 160000 3
      48 1
      403 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_03aabb_pPos b6r3b_03aabb_pNeg b6r3b_03aabb_pPosCol b6r3b_03aabb_pNegCol
      82839 82846 223820 223840 160000 3
      48 1
      315 64 (b6r3b_03aabb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_119 <|
  hr
private theorem b6r3b_03aabb_od3_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_03aabb_pPos b6r3b_03aabb_pNeg b6r3b_03aabb_pPosCol b6r3b_03aabb_pNegCol
      82839 82846 223820 223840 160000 3
      48 1
      1447 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_03aabb_pPos b6r3b_03aabb_pNeg b6r3b_03aabb_pPosCol b6r3b_03aabb_pNegCol
      82839 82846 223820 223840 160000 3
      48 1
      403 64 (b6r3b_03aabb_od3_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_179 <|
  hr
private theorem b6r3b_03aabb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_03aabb_pPos b6r3b_03aabb_pNeg b6r3b_03aabb_pPosCol b6r3b_03aabb_pNegCol
      82839 82846 223820 223840 160000 3
      48 1
      1447 64 b6r3b_03aabb_od3_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_188 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_189 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_190 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_191 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_192 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_193 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_194 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_195 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_03aabb_od3_196 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r3b_03aabb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_03aabb_pPos b6r3b_03aabb_pNeg b6r3b_03aabb_pPosCol b6r3b_03aabb_pNegCol
      82839 82846 223820 223840 160000 3
      48 1
      4 1 b6r3b_03aabb_od3_boxes = true :=
  b6r3b_03aabb_od3_ok_s0 <|
  b6r3b_03aabb_od3_ok_s1 <|
  b6r3b_03aabb_od3_ok_s2 <|
  b6r3b_03aabb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
