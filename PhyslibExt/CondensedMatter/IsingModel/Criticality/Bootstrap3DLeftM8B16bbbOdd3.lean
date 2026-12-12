/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16bbbCore

/-!
# Mixed Odd Chunk 3 for `[0.5165,0.517]x[1.28375,1.285]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m8b_16bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_16bbb_od3_0 :
    m8b_16bbb_odBoxOk 3
      ⟨128, 129, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_1 :
    m8b_16bbb_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_2 :
    m8b_16bbb_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_3 :
    m8b_16bbb_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_4 :
    m8b_16bbb_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_5 :
    m8b_16bbb_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_6 :
    m8b_16bbb_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_7 :
    m8b_16bbb_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_8 :
    m8b_16bbb_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_9 :
    m8b_16bbb_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_10 :
    m8b_16bbb_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_11 :
    m8b_16bbb_odBoxOk 3
      ⟨276, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_12 :
    m8b_16bbb_odBoxOk 3
      ⟨277, 278, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_13 :
    m8b_16bbb_odBoxOk 3
      ⟨278, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_14 :
    m8b_16bbb_odBoxOk 3
      ⟨279, 280, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_15 :
    m8b_16bbb_odBoxOk 3
      ⟨280, 281, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_16 :
    m8b_16bbb_odBoxOk 3
      ⟨281, 282, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_17 :
    m8b_16bbb_odBoxOk 3
      ⟨564, 565, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_18 :
    m8b_16bbb_odBoxOk 3
      ⟨565, 566, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_19 :
    m8b_16bbb_odBoxOk 3
      ⟨566, 567, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_20 :
    m8b_16bbb_odBoxOk 3
      ⟨567, 568, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_21 :
    m8b_16bbb_odBoxOk 3
      ⟨568, 569, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_22 :
    m8b_16bbb_odBoxOk 3
      ⟨569, 570, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_23 :
    m8b_16bbb_odBoxOk 3
      ⟨570, 571, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_24 :
    m8b_16bbb_odBoxOk 3
      ⟨571, 572, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_25 :
    m8b_16bbb_odBoxOk 3
      ⟨572, 573, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_26 :
    m8b_16bbb_odBoxOk 3
      ⟨573, 574, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_27 :
    m8b_16bbb_odBoxOk 3
      ⟨574, 575, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_28 :
    m8b_16bbb_odBoxOk 3
      ⟨575, 576, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_29 :
    m8b_16bbb_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_30 :
    m8b_16bbb_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_31 :
    m8b_16bbb_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_32 :
    m8b_16bbb_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_33 :
    m8b_16bbb_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_34 :
    m8b_16bbb_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_35 :
    m8b_16bbb_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_36 :
    m8b_16bbb_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_37 :
    m8b_16bbb_odBoxOk 3
      ⟨292, 293, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_38 :
    m8b_16bbb_odBoxOk 3
      ⟨293, 294, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_39 :
    m8b_16bbb_odBoxOk 3
      ⟨294, 295, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_40 :
    m8b_16bbb_odBoxOk 3
      ⟨295, 296, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_41 :
    m8b_16bbb_odBoxOk 3
      ⟨296, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_42 :
    m8b_16bbb_odBoxOk 3
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_43 :
    m8b_16bbb_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_44 :
    m8b_16bbb_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_45 :
    m8b_16bbb_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_46 :
    m8b_16bbb_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_47 :
    m8b_16bbb_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_48 :
    m8b_16bbb_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_49 :
    m8b_16bbb_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_50 :
    m8b_16bbb_odBoxOk 3
      ⟨305, 307, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_51 :
    m8b_16bbb_odBoxOk 3
      ⟨307, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_52 :
    m8b_16bbb_odBoxOk 3
      ⟨309, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_53 :
    m8b_16bbb_odBoxOk 3
      ⟨311, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_54 :
    m8b_16bbb_odBoxOk 3
      ⟨313, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_55 :
    m8b_16bbb_odBoxOk 3
      ⟨315, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_56 :
    m8b_16bbb_odBoxOk 3
      ⟨317, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_57 :
    m8b_16bbb_odBoxOk 3
      ⟨319, 321, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_58 :
    m8b_16bbb_odBoxOk 3
      ⟨321, 323, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_59 :
    m8b_16bbb_odBoxOk 3
      ⟨323, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_60 :
    m8b_16bbb_odBoxOk 3
      ⟨325, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_61 :
    m8b_16bbb_odBoxOk 3
      ⟨327, 329, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_62 :
    m8b_16bbb_odBoxOk 3
      ⟨329, 331, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_63 :
    m8b_16bbb_odBoxOk 3
      ⟨331, 333, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_64 :
    m8b_16bbb_odBoxOk 3
      ⟨333, 335, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_65 :
    m8b_16bbb_odBoxOk 3
      ⟨335, 337, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_66 :
    m8b_16bbb_odBoxOk 3
      ⟨337, 339, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_67 :
    m8b_16bbb_odBoxOk 3
      ⟨339, 341, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_68 :
    m8b_16bbb_odBoxOk 3
      ⟨341, 345, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_69 :
    m8b_16bbb_odBoxOk 3
      ⟨345, 349, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_70 :
    m8b_16bbb_odBoxOk 3
      ⟨349, 353, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_71 :
    m8b_16bbb_odBoxOk 3
      ⟨353, 357, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_72 :
    m8b_16bbb_odBoxOk 3
      ⟨357, 361, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_73 :
    m8b_16bbb_odBoxOk 3
      ⟨361, 365, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_74 :
    m8b_16bbb_odBoxOk 3
      ⟨365, 369, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_75 :
    m8b_16bbb_odBoxOk 3
      ⟨369, 373, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_76 :
    m8b_16bbb_odBoxOk 3
      ⟨373, 377, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_77 :
    m8b_16bbb_odBoxOk 3
      ⟨377, 381, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_78 :
    m8b_16bbb_odBoxOk 3
      ⟨381, 385, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_79 :
    m8b_16bbb_odBoxOk 3
      ⟨385, 389, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_80 :
    m8b_16bbb_odBoxOk 3
      ⟨389, 393, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_81 :
    m8b_16bbb_odBoxOk 3
      ⟨393, 397, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_82 :
    m8b_16bbb_odBoxOk 3
      ⟨397, 401, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_83 :
    m8b_16bbb_odBoxOk 3
      ⟨401, 405, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_84 :
    m8b_16bbb_odBoxOk 3
      ⟨405, 409, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_85 :
    m8b_16bbb_odBoxOk 3
      ⟨409, 417, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_86 :
    m8b_16bbb_odBoxOk 3
      ⟨417, 425, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_87 :
    m8b_16bbb_odBoxOk 3
      ⟨425, 433, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_88 :
    m8b_16bbb_odBoxOk 3
      ⟨433, 441, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_89 :
    m8b_16bbb_odBoxOk 3
      ⟨441, 449, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_90 :
    m8b_16bbb_odBoxOk 3
      ⟨449, 457, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_91 :
    m8b_16bbb_odBoxOk 3
      ⟨457, 465, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_92 :
    m8b_16bbb_odBoxOk 3
      ⟨465, 473, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_93 :
    m8b_16bbb_odBoxOk 3
      ⟨473, 481, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_94 :
    m8b_16bbb_odBoxOk 3
      ⟨481, 489, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_95 :
    m8b_16bbb_odBoxOk 3
      ⟨489, 497, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_96 :
    m8b_16bbb_odBoxOk 3
      ⟨497, 505, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_97 :
    m8b_16bbb_odBoxOk 3
      ⟨505, 513, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_98 :
    m8b_16bbb_odBoxOk 3
      ⟨513, 521, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_99 :
    m8b_16bbb_odBoxOk 3
      ⟨521, 529, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_100 :
    m8b_16bbb_odBoxOk 3
      ⟨529, 537, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_101 :
    m8b_16bbb_odBoxOk 3
      ⟨537, 545, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_102 :
    m8b_16bbb_odBoxOk 3
      ⟨545, 553, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_103 :
    m8b_16bbb_odBoxOk 3
      ⟨553, 561, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_104 :
    m8b_16bbb_odBoxOk 3
      ⟨561, 569, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_105 :
    m8b_16bbb_odBoxOk 3
      ⟨569, 577, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_106 :
    m8b_16bbb_odBoxOk 3
      ⟨577, 593, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_107 :
    m8b_16bbb_odBoxOk 3
      ⟨593, 609, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_108 :
    m8b_16bbb_odBoxOk 3
      ⟨609, 625, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_109 :
    m8b_16bbb_odBoxOk 3
      ⟨625, 641, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_110 :
    m8b_16bbb_odBoxOk 3
      ⟨641, 657, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_111 :
    m8b_16bbb_odBoxOk 3
      ⟨657, 673, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_112 :
    m8b_16bbb_odBoxOk 3
      ⟨673, 689, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_113 :
    m8b_16bbb_odBoxOk 3
      ⟨689, 705, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_114 :
    m8b_16bbb_odBoxOk 3
      ⟨705, 721, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_115 :
    m8b_16bbb_odBoxOk 3
      ⟨721, 737, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_116 :
    m8b_16bbb_odBoxOk 3
      ⟨737, 753, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_117 :
    m8b_16bbb_odBoxOk 3
      ⟨753, 769, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_118 :
    m8b_16bbb_odBoxOk 3
      ⟨769, 785, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_119 :
    m8b_16bbb_odBoxOk 3
      ⟨785, 801, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_120 :
    m8b_16bbb_odBoxOk 3
      ⟨801, 817, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_121 :
    m8b_16bbb_odBoxOk 3
      ⟨817, 833, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_122 :
    m8b_16bbb_odBoxOk 3
      ⟨833, 865, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_123 :
    m8b_16bbb_odBoxOk 3
      ⟨865, 897, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_124 :
    m8b_16bbb_odBoxOk 3
      ⟨897, 929, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_125 :
    m8b_16bbb_odBoxOk 3
      ⟨929, 961, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_126 :
    m8b_16bbb_odBoxOk 3
      ⟨961, 993, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_127 :
    m8b_16bbb_odBoxOk 3
      ⟨993, 1025, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_128 :
    m8b_16bbb_odBoxOk 3
      ⟨1025, 1057, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_129 :
    m8b_16bbb_odBoxOk 3
      ⟨1057, 1089, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_130 :
    m8b_16bbb_odBoxOk 3
      ⟨1089, 1121, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_131 :
    m8b_16bbb_odBoxOk 3
      ⟨1121, 1153, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_132 :
    m8b_16bbb_odBoxOk 3
      ⟨1153, 1185, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_133 :
    m8b_16bbb_odBoxOk 3
      ⟨1185, 1249, 64, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_134 :
    m8b_16bbb_odBoxOk 3
      ⟨1249, 1313, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_135 :
    m8b_16bbb_odBoxOk 3
      ⟨1313, 1377, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_136 :
    m8b_16bbb_odBoxOk 3
      ⟨1377, 1441, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_137 :
    m8b_16bbb_odBoxOk 3
      ⟨1441, 1505, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_138 :
    m8b_16bbb_odBoxOk 3
      ⟨1505, 1569, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_139 :
    m8b_16bbb_odBoxOk 3
      ⟨1569, 1633, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_140 :
    m8b_16bbb_odBoxOk 3
      ⟨1633, 1697, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_141 :
    m8b_16bbb_odBoxOk 3
      ⟨1697, 1761, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_142 :
    m8b_16bbb_odBoxOk 3
      ⟨1761, 1825, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_143 :
    m8b_16bbb_odBoxOk 3
      ⟨1825, 1953, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_144 :
    m8b_16bbb_odBoxOk 3
      ⟨1953, 2081, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_145 :
    m8b_16bbb_odBoxOk 3
      ⟨2081, 2209, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_146 :
    m8b_16bbb_odBoxOk 3
      ⟨2209, 2337, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_147 :
    m8b_16bbb_odBoxOk 3
      ⟨2337, 2465, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_148 :
    m8b_16bbb_odBoxOk 3
      ⟨2465, 2593, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_149 :
    m8b_16bbb_odBoxOk 3
      ⟨2593, 2721, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_150 :
    m8b_16bbb_odBoxOk 3
      ⟨2721, 2849, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_151 :
    m8b_16bbb_odBoxOk 3
      ⟨2849, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16bbb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bbb_pPos m8b_16bbb_pNeg m8b_16bbb_pPosCol m8b_16bbb_pNegCol
      2066 2068 5135 5140 4000 3
      48 1
      325 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bbb_pPos m8b_16bbb_pNeg m8b_16bbb_pPosCol m8b_16bbb_pNegCol
      2066 2068 5135 5140 4000 3
      48 1
      4 1 (m8b_16bbb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_59 <|
  hr
private theorem m8b_16bbb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bbb_pPos m8b_16bbb_pNeg m8b_16bbb_pPosCol m8b_16bbb_pNegCol
      2066 2068 5135 5140 4000 3
      48 1
      801 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bbb_pPos m8b_16bbb_pNeg m8b_16bbb_pPosCol m8b_16bbb_pNegCol
      2066 2068 5135 5140 4000 3
      48 1
      325 64 (m8b_16bbb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_119 <|
  hr
private theorem m8b_16bbb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bbb_pPos m8b_16bbb_pNeg m8b_16bbb_pPosCol m8b_16bbb_pNegCol
      2066 2068 5135 5140 4000 3
      48 1
      801 64 m8b_16bbb_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16bbb_od3_151 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_16bbb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16bbb_pPos m8b_16bbb_pNeg m8b_16bbb_pPosCol m8b_16bbb_pNegCol
      2066 2068 5135 5140 4000 3
      48 1
      4 1 m8b_16bbb_od3_boxes = true :=
  m8b_16bbb_od3_ok_s0 <|
  m8b_16bbb_od3_ok_s1 <|
  m8b_16bbb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
