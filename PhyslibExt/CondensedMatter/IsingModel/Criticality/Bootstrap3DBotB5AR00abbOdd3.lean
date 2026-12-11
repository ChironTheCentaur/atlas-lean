/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR00abbCore

/-!
# Mixed Odd Chunk 3 for `[0.51805,0.5184]x[1.375354,1.375708]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b5ar_00abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5ar_00abb_od3_0 :
    b5ar_00abb_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_1 :
    b5ar_00abb_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_2 :
    b5ar_00abb_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_3 :
    b5ar_00abb_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_4 :
    b5ar_00abb_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_5 :
    b5ar_00abb_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_6 :
    b5ar_00abb_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_7 :
    b5ar_00abb_odBoxOk 3
      ⟨135, 136, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_8 :
    b5ar_00abb_odBoxOk 3
      ⟨272, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_9 :
    b5ar_00abb_odBoxOk 3
      ⟨273, 274, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_10 :
    b5ar_00abb_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_11 :
    b5ar_00abb_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_12 :
    b5ar_00abb_odBoxOk 3
      ⟨276, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_13 :
    b5ar_00abb_odBoxOk 3
      ⟨277, 278, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_14 :
    b5ar_00abb_odBoxOk 3
      ⟨278, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_15 :
    b5ar_00abb_odBoxOk 3
      ⟨279, 280, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_16 :
    b5ar_00abb_odBoxOk 3
      ⟨280, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_17 :
    b5ar_00abb_odBoxOk 3
      ⟨281, 282, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_18 :
    b5ar_00abb_odBoxOk 3
      ⟨282, 283, 64, 44, 17, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_19 :
    b5ar_00abb_odBoxOk 3
      ⟨566, 567, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_20 :
    b5ar_00abb_odBoxOk 3
      ⟨567, 568, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_21 :
    b5ar_00abb_odBoxOk 3
      ⟨568, 569, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_22 :
    b5ar_00abb_odBoxOk 3
      ⟨569, 570, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_23 :
    b5ar_00abb_odBoxOk 3
      ⟨570, 571, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_24 :
    b5ar_00abb_odBoxOk 3
      ⟨571, 572, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_25 :
    b5ar_00abb_odBoxOk 3
      ⟨572, 573, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_26 :
    b5ar_00abb_odBoxOk 3
      ⟨573, 574, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_27 :
    b5ar_00abb_odBoxOk 3
      ⟨574, 575, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_28 :
    b5ar_00abb_odBoxOk 3
      ⟨575, 576, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_29 :
    b5ar_00abb_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_30 :
    b5ar_00abb_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_31 :
    b5ar_00abb_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_32 :
    b5ar_00abb_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_33 :
    b5ar_00abb_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_34 :
    b5ar_00abb_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_35 :
    b5ar_00abb_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_36 :
    b5ar_00abb_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_37 :
    b5ar_00abb_odBoxOk 3
      ⟨584, 585, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_38 :
    b5ar_00abb_odBoxOk 3
      ⟨585, 586, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_39 :
    b5ar_00abb_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_40 :
    b5ar_00abb_odBoxOk 3
      ⟨587, 588, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_41 :
    b5ar_00abb_odBoxOk 3
      ⟨588, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_42 :
    b5ar_00abb_odBoxOk 3
      ⟨589, 590, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_43 :
    b5ar_00abb_odBoxOk 3
      ⟨295, 296, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_44 :
    b5ar_00abb_odBoxOk 3
      ⟨296, 297, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_45 :
    b5ar_00abb_odBoxOk 3
      ⟨297, 298, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_46 :
    b5ar_00abb_odBoxOk 3
      ⟨298, 299, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_47 :
    b5ar_00abb_odBoxOk 3
      ⟨299, 300, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_48 :
    b5ar_00abb_odBoxOk 3
      ⟨300, 301, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_49 :
    b5ar_00abb_odBoxOk 3
      ⟨301, 302, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_50 :
    b5ar_00abb_odBoxOk 3
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_51 :
    b5ar_00abb_odBoxOk 3
      ⟨303, 304, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_52 :
    b5ar_00abb_odBoxOk 3
      ⟨304, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_53 :
    b5ar_00abb_odBoxOk 3
      ⟨305, 306, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_54 :
    b5ar_00abb_odBoxOk 3
      ⟨306, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_55 :
    b5ar_00abb_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_56 :
    b5ar_00abb_odBoxOk 3
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_57 :
    b5ar_00abb_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_58 :
    b5ar_00abb_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_59 :
    b5ar_00abb_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_60 :
    b5ar_00abb_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_61 :
    b5ar_00abb_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_62 :
    b5ar_00abb_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_63 :
    b5ar_00abb_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_64 :
    b5ar_00abb_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_65 :
    b5ar_00abb_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_66 :
    b5ar_00abb_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_67 :
    b5ar_00abb_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_68 :
    b5ar_00abb_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_69 :
    b5ar_00abb_odBoxOk 3
      ⟨321, 323, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_70 :
    b5ar_00abb_odBoxOk 3
      ⟨323, 325, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_71 :
    b5ar_00abb_odBoxOk 3
      ⟨325, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_72 :
    b5ar_00abb_odBoxOk 3
      ⟨327, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_73 :
    b5ar_00abb_odBoxOk 3
      ⟨329, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_74 :
    b5ar_00abb_odBoxOk 3
      ⟨331, 333, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_75 :
    b5ar_00abb_odBoxOk 3
      ⟨333, 335, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_76 :
    b5ar_00abb_odBoxOk 3
      ⟨335, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_77 :
    b5ar_00abb_odBoxOk 3
      ⟨337, 339, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_78 :
    b5ar_00abb_odBoxOk 3
      ⟨339, 341, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_79 :
    b5ar_00abb_odBoxOk 3
      ⟨341, 343, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_80 :
    b5ar_00abb_odBoxOk 3
      ⟨343, 345, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_81 :
    b5ar_00abb_odBoxOk 3
      ⟨345, 349, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_82 :
    b5ar_00abb_odBoxOk 3
      ⟨349, 353, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_83 :
    b5ar_00abb_odBoxOk 3
      ⟨353, 357, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_84 :
    b5ar_00abb_odBoxOk 3
      ⟨357, 361, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_85 :
    b5ar_00abb_odBoxOk 3
      ⟨361, 365, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_86 :
    b5ar_00abb_odBoxOk 3
      ⟨365, 369, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_87 :
    b5ar_00abb_odBoxOk 3
      ⟨369, 373, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_88 :
    b5ar_00abb_odBoxOk 3
      ⟨373, 377, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_89 :
    b5ar_00abb_odBoxOk 3
      ⟨377, 381, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_90 :
    b5ar_00abb_odBoxOk 3
      ⟨381, 385, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_91 :
    b5ar_00abb_odBoxOk 3
      ⟨385, 393, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_92 :
    b5ar_00abb_odBoxOk 3
      ⟨393, 401, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_93 :
    b5ar_00abb_odBoxOk 3
      ⟨401, 409, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_94 :
    b5ar_00abb_odBoxOk 3
      ⟨409, 417, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_95 :
    b5ar_00abb_odBoxOk 3
      ⟨417, 425, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_96 :
    b5ar_00abb_odBoxOk 3
      ⟨425, 433, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_97 :
    b5ar_00abb_odBoxOk 3
      ⟨433, 441, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_98 :
    b5ar_00abb_odBoxOk 3
      ⟨441, 449, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_99 :
    b5ar_00abb_odBoxOk 3
      ⟨449, 457, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_100 :
    b5ar_00abb_odBoxOk 3
      ⟨457, 465, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_101 :
    b5ar_00abb_odBoxOk 3
      ⟨465, 473, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_102 :
    b5ar_00abb_odBoxOk 3
      ⟨473, 489, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_103 :
    b5ar_00abb_odBoxOk 3
      ⟨489, 505, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_104 :
    b5ar_00abb_odBoxOk 3
      ⟨505, 521, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_105 :
    b5ar_00abb_odBoxOk 3
      ⟨521, 537, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_106 :
    b5ar_00abb_odBoxOk 3
      ⟨537, 553, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_107 :
    b5ar_00abb_odBoxOk 3
      ⟨553, 569, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_108 :
    b5ar_00abb_odBoxOk 3
      ⟨569, 585, 64, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_109 :
    b5ar_00abb_odBoxOk 3
      ⟨585, 601, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_110 :
    b5ar_00abb_odBoxOk 3
      ⟨601, 617, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_111 :
    b5ar_00abb_odBoxOk 3
      ⟨617, 633, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_112 :
    b5ar_00abb_odBoxOk 3
      ⟨633, 649, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_113 :
    b5ar_00abb_odBoxOk 3
      ⟨649, 665, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_114 :
    b5ar_00abb_odBoxOk 3
      ⟨665, 681, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_115 :
    b5ar_00abb_odBoxOk 3
      ⟨681, 697, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_116 :
    b5ar_00abb_odBoxOk 3
      ⟨697, 713, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_117 :
    b5ar_00abb_odBoxOk 3
      ⟨713, 729, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_118 :
    b5ar_00abb_odBoxOk 3
      ⟨729, 745, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_119 :
    b5ar_00abb_odBoxOk 3
      ⟨745, 761, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_120 :
    b5ar_00abb_odBoxOk 3
      ⟨761, 777, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_121 :
    b5ar_00abb_odBoxOk 3
      ⟨777, 793, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_122 :
    b5ar_00abb_odBoxOk 3
      ⟨793, 809, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_123 :
    b5ar_00abb_odBoxOk 3
      ⟨809, 825, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_124 :
    b5ar_00abb_odBoxOk 3
      ⟨825, 841, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_125 :
    b5ar_00abb_odBoxOk 3
      ⟨841, 873, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_126 :
    b5ar_00abb_odBoxOk 3
      ⟨873, 905, 64, 35, 12, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_127 :
    b5ar_00abb_odBoxOk 3
      ⟨905, 937, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_128 :
    b5ar_00abb_odBoxOk 3
      ⟨937, 969, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_129 :
    b5ar_00abb_odBoxOk 3
      ⟨969, 1001, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_130 :
    b5ar_00abb_odBoxOk 3
      ⟨1001, 1033, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_131 :
    b5ar_00abb_odBoxOk 3
      ⟨1033, 1065, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_132 :
    b5ar_00abb_odBoxOk 3
      ⟨1065, 1097, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_133 :
    b5ar_00abb_odBoxOk 3
      ⟨1097, 1129, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_134 :
    b5ar_00abb_odBoxOk 3
      ⟨1129, 1161, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_135 :
    b5ar_00abb_odBoxOk 3
      ⟨1161, 1225, 64, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_136 :
    b5ar_00abb_odBoxOk 3
      ⟨1225, 1289, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_137 :
    b5ar_00abb_odBoxOk 3
      ⟨1289, 1353, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_138 :
    b5ar_00abb_odBoxOk 3
      ⟨1353, 1417, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_139 :
    b5ar_00abb_odBoxOk 3
      ⟨1417, 1481, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_140 :
    b5ar_00abb_odBoxOk 3
      ⟨1481, 1545, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_141 :
    b5ar_00abb_odBoxOk 3
      ⟨1545, 1609, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_142 :
    b5ar_00abb_odBoxOk 3
      ⟨1609, 1737, 64, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_143 :
    b5ar_00abb_odBoxOk 3
      ⟨1737, 1865, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_144 :
    b5ar_00abb_odBoxOk 3
      ⟨1865, 1993, 64, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_145 :
    b5ar_00abb_odBoxOk 3
      ⟨1993, 2121, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_146 :
    b5ar_00abb_odBoxOk 3
      ⟨2121, 2249, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_147 :
    b5ar_00abb_odBoxOk 3
      ⟨2249, 2377, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_148 :
    b5ar_00abb_odBoxOk 3
      ⟨2377, 2505, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_149 :
    b5ar_00abb_odBoxOk 3
      ⟨2505, 2761, 64, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_150 :
    b5ar_00abb_odBoxOk 3
      ⟨2761, 3017, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_151 :
    b5ar_00abb_odBoxOk 3
      ⟨3017, 3072, 64, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00abb_pPos b5ar_00abb_pNeg b5ar_00abb_pPosCol b5ar_00abb_pNegCol
      124332 124416 330085 330170 240000 3
      48 1
      312 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00abb_pPos b5ar_00abb_pNeg b5ar_00abb_pPosCol b5ar_00abb_pNegCol
      124332 124416 330085 330170 240000 3
      48 1
      4 1 (b5ar_00abb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_59 <|
  hr
private theorem b5ar_00abb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00abb_pPos b5ar_00abb_pNeg b5ar_00abb_pPosCol b5ar_00abb_pNegCol
      124332 124416 330085 330170 240000 3
      48 1
      761 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00abb_pPos b5ar_00abb_pNeg b5ar_00abb_pPosCol b5ar_00abb_pNegCol
      124332 124416 330085 330170 240000 3
      48 1
      312 64 (b5ar_00abb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_119 <|
  hr
private theorem b5ar_00abb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00abb_pPos b5ar_00abb_pNeg b5ar_00abb_pPosCol b5ar_00abb_pNegCol
      124332 124416 330085 330170 240000 3
      48 1
      761 64 b5ar_00abb_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od3_151 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5ar_00abb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00abb_pPos b5ar_00abb_pNeg b5ar_00abb_pPosCol b5ar_00abb_pNegCol
      124332 124416 330085 330170 240000 3
      48 1
      4 1 b5ar_00abb_od3_boxes = true :=
  b5ar_00abb_od3_ok_s0 <|
  b5ar_00abb_od3_ok_s1 <|
  b5ar_00abb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
