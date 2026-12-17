/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00abbCore

/-!
# Mixed Odd Chunk 3 for `[0.51425,0.515]x[1.354688,1.355625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7bbco_00abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbco_00abb_od3_0 :
    m7bbco_00abb_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_1 :
    m7bbco_00abb_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_2 :
    m7bbco_00abb_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_3 :
    m7bbco_00abb_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_4 :
    m7bbco_00abb_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_5 :
    m7bbco_00abb_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_6 :
    m7bbco_00abb_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_7 :
    m7bbco_00abb_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_8 :
    m7bbco_00abb_odBoxOk 3
      ⟨136, 137, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_9 :
    m7bbco_00abb_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_10 :
    m7bbco_00abb_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_11 :
    m7bbco_00abb_odBoxOk 3
      ⟨276, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_12 :
    m7bbco_00abb_odBoxOk 3
      ⟨277, 278, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_13 :
    m7bbco_00abb_odBoxOk 3
      ⟨278, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_14 :
    m7bbco_00abb_odBoxOk 3
      ⟨279, 280, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_15 :
    m7bbco_00abb_odBoxOk 3
      ⟨280, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_16 :
    m7bbco_00abb_odBoxOk 3
      ⟨281, 282, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_17 :
    m7bbco_00abb_odBoxOk 3
      ⟨282, 283, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_18 :
    m7bbco_00abb_odBoxOk 3
      ⟨283, 284, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_19 :
    m7bbco_00abb_odBoxOk 3
      ⟨284, 285, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_20 :
    m7bbco_00abb_odBoxOk 3
      ⟨285, 286, 64, 44, 18, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_21 :
    m7bbco_00abb_odBoxOk 3
      ⟨286, 287, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_22 :
    m7bbco_00abb_odBoxOk 3
      ⟨287, 288, 64, 44, 18, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_23 :
    m7bbco_00abb_odBoxOk 3
      ⟨576, 577, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_24 :
    m7bbco_00abb_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_25 :
    m7bbco_00abb_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_26 :
    m7bbco_00abb_odBoxOk 3
      ⟨579, 580, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_27 :
    m7bbco_00abb_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_28 :
    m7bbco_00abb_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_29 :
    m7bbco_00abb_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_30 :
    m7bbco_00abb_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_31 :
    m7bbco_00abb_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_32 :
    m7bbco_00abb_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_33 :
    m7bbco_00abb_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_34 :
    m7bbco_00abb_odBoxOk 3
      ⟨587, 588, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_35 :
    m7bbco_00abb_odBoxOk 3
      ⟨588, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_36 :
    m7bbco_00abb_odBoxOk 3
      ⟨589, 590, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_37 :
    m7bbco_00abb_odBoxOk 3
      ⟨295, 296, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_38 :
    m7bbco_00abb_odBoxOk 3
      ⟨296, 297, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_39 :
    m7bbco_00abb_odBoxOk 3
      ⟨297, 298, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_40 :
    m7bbco_00abb_odBoxOk 3
      ⟨298, 299, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_41 :
    m7bbco_00abb_odBoxOk 3
      ⟨299, 300, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_42 :
    m7bbco_00abb_odBoxOk 3
      ⟨300, 301, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_43 :
    m7bbco_00abb_odBoxOk 3
      ⟨301, 302, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_44 :
    m7bbco_00abb_odBoxOk 3
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_45 :
    m7bbco_00abb_odBoxOk 3
      ⟨303, 304, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_46 :
    m7bbco_00abb_odBoxOk 3
      ⟨304, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_47 :
    m7bbco_00abb_odBoxOk 3
      ⟨305, 306, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_48 :
    m7bbco_00abb_odBoxOk 3
      ⟨306, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_49 :
    m7bbco_00abb_odBoxOk 3
      ⟨307, 308, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_50 :
    m7bbco_00abb_odBoxOk 3
      ⟨308, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_51 :
    m7bbco_00abb_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_52 :
    m7bbco_00abb_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_53 :
    m7bbco_00abb_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_54 :
    m7bbco_00abb_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_55 :
    m7bbco_00abb_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_56 :
    m7bbco_00abb_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_57 :
    m7bbco_00abb_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_58 :
    m7bbco_00abb_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_59 :
    m7bbco_00abb_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_60 :
    m7bbco_00abb_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_61 :
    m7bbco_00abb_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_62 :
    m7bbco_00abb_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_63 :
    m7bbco_00abb_odBoxOk 3
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_64 :
    m7bbco_00abb_odBoxOk 3
      ⟨322, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_65 :
    m7bbco_00abb_odBoxOk 3
      ⟨323, 325, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_66 :
    m7bbco_00abb_odBoxOk 3
      ⟨325, 327, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_67 :
    m7bbco_00abb_odBoxOk 3
      ⟨327, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_68 :
    m7bbco_00abb_odBoxOk 3
      ⟨329, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_69 :
    m7bbco_00abb_odBoxOk 3
      ⟨331, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_70 :
    m7bbco_00abb_odBoxOk 3
      ⟨333, 335, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_71 :
    m7bbco_00abb_odBoxOk 3
      ⟨335, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_72 :
    m7bbco_00abb_odBoxOk 3
      ⟨337, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_73 :
    m7bbco_00abb_odBoxOk 3
      ⟨339, 341, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_74 :
    m7bbco_00abb_odBoxOk 3
      ⟨341, 343, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_75 :
    m7bbco_00abb_odBoxOk 3
      ⟨343, 345, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_76 :
    m7bbco_00abb_odBoxOk 3
      ⟨345, 349, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_77 :
    m7bbco_00abb_odBoxOk 3
      ⟨349, 353, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_78 :
    m7bbco_00abb_odBoxOk 3
      ⟨353, 357, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_79 :
    m7bbco_00abb_odBoxOk 3
      ⟨357, 361, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_80 :
    m7bbco_00abb_odBoxOk 3
      ⟨361, 365, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_81 :
    m7bbco_00abb_odBoxOk 3
      ⟨365, 369, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_82 :
    m7bbco_00abb_odBoxOk 3
      ⟨369, 373, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_83 :
    m7bbco_00abb_odBoxOk 3
      ⟨373, 377, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_84 :
    m7bbco_00abb_odBoxOk 3
      ⟨377, 381, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_85 :
    m7bbco_00abb_odBoxOk 3
      ⟨381, 389, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_86 :
    m7bbco_00abb_odBoxOk 3
      ⟨389, 397, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_87 :
    m7bbco_00abb_odBoxOk 3
      ⟨397, 405, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_88 :
    m7bbco_00abb_odBoxOk 3
      ⟨405, 413, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_89 :
    m7bbco_00abb_odBoxOk 3
      ⟨413, 421, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_90 :
    m7bbco_00abb_odBoxOk 3
      ⟨421, 429, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_91 :
    m7bbco_00abb_odBoxOk 3
      ⟨429, 437, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_92 :
    m7bbco_00abb_odBoxOk 3
      ⟨437, 445, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_93 :
    m7bbco_00abb_odBoxOk 3
      ⟨445, 461, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_94 :
    m7bbco_00abb_odBoxOk 3
      ⟨461, 477, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_95 :
    m7bbco_00abb_odBoxOk 3
      ⟨477, 493, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_96 :
    m7bbco_00abb_odBoxOk 3
      ⟨493, 509, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_97 :
    m7bbco_00abb_odBoxOk 3
      ⟨509, 525, 64, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_98 :
    m7bbco_00abb_odBoxOk 3
      ⟨525, 541, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_99 :
    m7bbco_00abb_odBoxOk 3
      ⟨541, 557, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_100 :
    m7bbco_00abb_odBoxOk 3
      ⟨557, 573, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_101 :
    m7bbco_00abb_odBoxOk 3
      ⟨573, 589, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_102 :
    m7bbco_00abb_odBoxOk 3
      ⟨589, 621, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_103 :
    m7bbco_00abb_odBoxOk 3
      ⟨621, 653, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_104 :
    m7bbco_00abb_odBoxOk 3
      ⟨653, 685, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_105 :
    m7bbco_00abb_odBoxOk 3
      ⟨685, 717, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_106 :
    m7bbco_00abb_odBoxOk 3
      ⟨717, 749, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_107 :
    m7bbco_00abb_odBoxOk 3
      ⟨749, 781, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_108 :
    m7bbco_00abb_odBoxOk 3
      ⟨781, 813, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_109 :
    m7bbco_00abb_odBoxOk 3
      ⟨813, 845, 64, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_110 :
    m7bbco_00abb_odBoxOk 3
      ⟨845, 877, 64, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_111 :
    m7bbco_00abb_odBoxOk 3
      ⟨877, 941, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_112 :
    m7bbco_00abb_odBoxOk 3
      ⟨941, 1005, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_113 :
    m7bbco_00abb_odBoxOk 3
      ⟨1005, 1069, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_114 :
    m7bbco_00abb_odBoxOk 3
      ⟨1069, 1133, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_115 :
    m7bbco_00abb_odBoxOk 3
      ⟨1133, 1197, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_116 :
    m7bbco_00abb_odBoxOk 3
      ⟨1197, 1261, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_117 :
    m7bbco_00abb_odBoxOk 3
      ⟨1261, 1325, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_118 :
    m7bbco_00abb_odBoxOk 3
      ⟨1325, 1389, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_119 :
    m7bbco_00abb_odBoxOk 3
      ⟨1389, 1453, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_120 :
    m7bbco_00abb_odBoxOk 3
      ⟨1453, 1581, 64, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_121 :
    m7bbco_00abb_odBoxOk 3
      ⟨1581, 1709, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_122 :
    m7bbco_00abb_odBoxOk 3
      ⟨1709, 1837, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_123 :
    m7bbco_00abb_odBoxOk 3
      ⟨1837, 1965, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_124 :
    m7bbco_00abb_odBoxOk 3
      ⟨1965, 2093, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_125 :
    m7bbco_00abb_odBoxOk 3
      ⟨2093, 2221, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_126 :
    m7bbco_00abb_odBoxOk 3
      ⟨2221, 2349, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_127 :
    m7bbco_00abb_odBoxOk 3
      ⟨2349, 2477, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_128 :
    m7bbco_00abb_odBoxOk 3
      ⟨2477, 2605, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_129 :
    m7bbco_00abb_odBoxOk 3
      ⟨2605, 2861, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_130 :
    m7bbco_00abb_odBoxOk 3
      ⟨2861, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00abb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00abb_pPos m7bbco_00abb_pNeg m7bbco_00abb_pPosCol m7bbco_00abb_pNegCol
      8228 8240 21675 21690 16000 3
      48 1
      318 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00abb_pPos m7bbco_00abb_pNeg m7bbco_00abb_pPosCol m7bbco_00abb_pNegCol
      8228 8240 21675 21690 16000 3
      48 1
      4 1 (m7bbco_00abb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_59 <|
  hr
private theorem m7bbco_00abb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00abb_pPos m7bbco_00abb_pNeg m7bbco_00abb_pPosCol m7bbco_00abb_pNegCol
      8228 8240 21675 21690 16000 3
      48 1
      1453 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00abb_pPos m7bbco_00abb_pNeg m7bbco_00abb_pPosCol m7bbco_00abb_pNegCol
      8228 8240 21675 21690 16000 3
      48 1
      318 64 (m7bbco_00abb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_119 <|
  hr
private theorem m7bbco_00abb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00abb_pPos m7bbco_00abb_pNeg m7bbco_00abb_pPosCol m7bbco_00abb_pNegCol
      8228 8240 21675 21690 16000 3
      48 1
      1453 64 m7bbco_00abb_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00abb_od3_130 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbco_00abb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00abb_pPos m7bbco_00abb_pNeg m7bbco_00abb_pPosCol m7bbco_00abb_pNegCol
      8228 8240 21675 21690 16000 3
      48 1
      4 1 m7bbco_00abb_od3_boxes = true :=
  m7bbco_00abb_od3_ok_s0 <|
  m7bbco_00abb_od3_ok_s1 <|
  m7bbco_00abb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
