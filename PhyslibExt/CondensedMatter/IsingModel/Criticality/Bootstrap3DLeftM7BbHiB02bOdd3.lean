/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiB02bCore

/-!
# Mixed Odd Chunk 3 for `[0.512,0.5135]x[1.378125,1.38]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7bbhb_02b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhb_02b_od3_0 :
    m7bbhb_02b_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_1 :
    m7bbhb_02b_odBoxOk 3
      ⟨129, 131, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_2 :
    m7bbhb_02b_odBoxOk 3
      ⟨131, 133, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_3 :
    m7bbhb_02b_odBoxOk 3
      ⟨133, 135, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_4 :
    m7bbhb_02b_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_5 :
    m7bbhb_02b_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_6 :
    m7bbhb_02b_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_7 :
    m7bbhb_02b_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_8 :
    m7bbhb_02b_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_9 :
    m7bbhb_02b_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_10 :
    m7bbhb_02b_odBoxOk 3
      ⟨141, 142, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_11 :
    m7bbhb_02b_odBoxOk 3
      ⟨142, 143, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_12 :
    m7bbhb_02b_odBoxOk 3
      ⟨143, 144, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_13 :
    m7bbhb_02b_odBoxOk 3
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_14 :
    m7bbhb_02b_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_15 :
    m7bbhb_02b_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_16 :
    m7bbhb_02b_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_17 :
    m7bbhb_02b_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_18 :
    m7bbhb_02b_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_19 :
    m7bbhb_02b_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_20 :
    m7bbhb_02b_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_21 :
    m7bbhb_02b_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_22 :
    m7bbhb_02b_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_23 :
    m7bbhb_02b_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_24 :
    m7bbhb_02b_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_25 :
    m7bbhb_02b_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_26 :
    m7bbhb_02b_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_27 :
    m7bbhb_02b_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_28 :
    m7bbhb_02b_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_29 :
    m7bbhb_02b_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_30 :
    m7bbhb_02b_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_31 :
    m7bbhb_02b_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_32 :
    m7bbhb_02b_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_33 :
    m7bbhb_02b_odBoxOk 3
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_34 :
    m7bbhb_02b_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_35 :
    m7bbhb_02b_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_36 :
    m7bbhb_02b_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_37 :
    m7bbhb_02b_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_38 :
    m7bbhb_02b_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_39 :
    m7bbhb_02b_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_40 :
    m7bbhb_02b_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_41 :
    m7bbhb_02b_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_42 :
    m7bbhb_02b_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_43 :
    m7bbhb_02b_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_44 :
    m7bbhb_02b_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_45 :
    m7bbhb_02b_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_46 :
    m7bbhb_02b_odBoxOk 3
      ⟨321, 323, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_47 :
    m7bbhb_02b_odBoxOk 3
      ⟨323, 325, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_48 :
    m7bbhb_02b_odBoxOk 3
      ⟨325, 327, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_49 :
    m7bbhb_02b_odBoxOk 3
      ⟨327, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_50 :
    m7bbhb_02b_odBoxOk 3
      ⟨329, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_51 :
    m7bbhb_02b_odBoxOk 3
      ⟨331, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_52 :
    m7bbhb_02b_odBoxOk 3
      ⟨333, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_53 :
    m7bbhb_02b_odBoxOk 3
      ⟨335, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_54 :
    m7bbhb_02b_odBoxOk 3
      ⟨337, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_55 :
    m7bbhb_02b_odBoxOk 3
      ⟨339, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_56 :
    m7bbhb_02b_odBoxOk 3
      ⟨341, 343, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_57 :
    m7bbhb_02b_odBoxOk 3
      ⟨343, 345, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_58 :
    m7bbhb_02b_odBoxOk 3
      ⟨345, 349, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_59 :
    m7bbhb_02b_odBoxOk 3
      ⟨349, 353, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_60 :
    m7bbhb_02b_odBoxOk 3
      ⟨353, 357, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_61 :
    m7bbhb_02b_odBoxOk 3
      ⟨357, 361, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_62 :
    m7bbhb_02b_odBoxOk 3
      ⟨361, 365, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_63 :
    m7bbhb_02b_odBoxOk 3
      ⟨365, 369, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_64 :
    m7bbhb_02b_odBoxOk 3
      ⟨369, 373, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_65 :
    m7bbhb_02b_odBoxOk 3
      ⟨373, 377, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_66 :
    m7bbhb_02b_odBoxOk 3
      ⟨377, 381, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_67 :
    m7bbhb_02b_odBoxOk 3
      ⟨381, 389, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_68 :
    m7bbhb_02b_odBoxOk 3
      ⟨389, 397, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_69 :
    m7bbhb_02b_odBoxOk 3
      ⟨397, 405, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_70 :
    m7bbhb_02b_odBoxOk 3
      ⟨405, 413, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_71 :
    m7bbhb_02b_odBoxOk 3
      ⟨413, 421, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_72 :
    m7bbhb_02b_odBoxOk 3
      ⟨421, 429, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_73 :
    m7bbhb_02b_odBoxOk 3
      ⟨429, 437, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_74 :
    m7bbhb_02b_odBoxOk 3
      ⟨437, 445, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_75 :
    m7bbhb_02b_odBoxOk 3
      ⟨445, 453, 64, 42, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_76 :
    m7bbhb_02b_odBoxOk 3
      ⟨453, 469, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_77 :
    m7bbhb_02b_odBoxOk 3
      ⟨469, 485, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_78 :
    m7bbhb_02b_odBoxOk 3
      ⟨485, 501, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_79 :
    m7bbhb_02b_odBoxOk 3
      ⟨501, 517, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_80 :
    m7bbhb_02b_odBoxOk 3
      ⟨517, 533, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_81 :
    m7bbhb_02b_odBoxOk 3
      ⟨533, 549, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_82 :
    m7bbhb_02b_odBoxOk 3
      ⟨549, 565, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_83 :
    m7bbhb_02b_odBoxOk 3
      ⟨565, 581, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_84 :
    m7bbhb_02b_odBoxOk 3
      ⟨581, 597, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_85 :
    m7bbhb_02b_odBoxOk 3
      ⟨597, 613, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_86 :
    m7bbhb_02b_odBoxOk 3
      ⟨613, 629, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_87 :
    m7bbhb_02b_odBoxOk 3
      ⟨629, 661, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_88 :
    m7bbhb_02b_odBoxOk 3
      ⟨661, 693, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_89 :
    m7bbhb_02b_odBoxOk 3
      ⟨693, 725, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_90 :
    m7bbhb_02b_odBoxOk 3
      ⟨725, 757, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_91 :
    m7bbhb_02b_odBoxOk 3
      ⟨757, 789, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_92 :
    m7bbhb_02b_odBoxOk 3
      ⟨789, 821, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_93 :
    m7bbhb_02b_odBoxOk 3
      ⟨821, 853, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_94 :
    m7bbhb_02b_odBoxOk 3
      ⟨853, 885, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_95 :
    m7bbhb_02b_odBoxOk 3
      ⟨885, 917, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_96 :
    m7bbhb_02b_odBoxOk 3
      ⟨917, 949, 64, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_97 :
    m7bbhb_02b_odBoxOk 3
      ⟨949, 981, 64, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_98 :
    m7bbhb_02b_odBoxOk 3
      ⟨981, 1013, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_99 :
    m7bbhb_02b_odBoxOk 3
      ⟨1013, 1045, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_100 :
    m7bbhb_02b_odBoxOk 3
      ⟨1045, 1109, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_101 :
    m7bbhb_02b_odBoxOk 3
      ⟨1109, 1173, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_102 :
    m7bbhb_02b_odBoxOk 3
      ⟨1173, 1237, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_103 :
    m7bbhb_02b_odBoxOk 3
      ⟨1237, 1301, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_104 :
    m7bbhb_02b_odBoxOk 3
      ⟨1301, 1365, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_105 :
    m7bbhb_02b_odBoxOk 3
      ⟨1365, 1429, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_106 :
    m7bbhb_02b_odBoxOk 3
      ⟨1429, 1493, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_107 :
    m7bbhb_02b_odBoxOk 3
      ⟨1493, 1557, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_108 :
    m7bbhb_02b_odBoxOk 3
      ⟨1557, 1621, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_109 :
    m7bbhb_02b_odBoxOk 3
      ⟨1621, 1685, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_110 :
    m7bbhb_02b_odBoxOk 3
      ⟨1685, 1749, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_111 :
    m7bbhb_02b_odBoxOk 3
      ⟨1749, 1813, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_112 :
    m7bbhb_02b_odBoxOk 3
      ⟨1813, 1941, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_113 :
    m7bbhb_02b_odBoxOk 3
      ⟨1941, 2069, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_114 :
    m7bbhb_02b_odBoxOk 3
      ⟨2069, 2197, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_115 :
    m7bbhb_02b_odBoxOk 3
      ⟨2197, 2325, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_116 :
    m7bbhb_02b_odBoxOk 3
      ⟨2325, 2453, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_117 :
    m7bbhb_02b_odBoxOk 3
      ⟨2453, 2581, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_118 :
    m7bbhb_02b_odBoxOk 3
      ⟨2581, 2709, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_119 :
    m7bbhb_02b_odBoxOk 3
      ⟨2709, 2837, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_120 :
    m7bbhb_02b_odBoxOk 3
      ⟨5674, 5909, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_121 :
    m7bbhb_02b_odBoxOk 3
      ⟨5909, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_pPos m7bbhb_02b_pNeg m7bbhb_02b_pPosCol m7bbhb_02b_pNegCol
      4096 4108 11025 11040 8000 3
      48 1
      353 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_pPos m7bbhb_02b_pNeg m7bbhb_02b_pPosCol m7bbhb_02b_pNegCol
      4096 4108 11025 11040 8000 3
      48 1
      4 1 (m7bbhb_02b_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_59 <|
  hr
private theorem m7bbhb_02b_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_pPos m7bbhb_02b_pNeg m7bbhb_02b_pPosCol m7bbhb_02b_pNegCol
      4096 4108 11025 11040 8000 3
      48 1
      2837 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_pPos m7bbhb_02b_pNeg m7bbhb_02b_pPosCol m7bbhb_02b_pNegCol
      4096 4108 11025 11040 8000 3
      48 1
      353 64 (m7bbhb_02b_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_119 <|
  hr
private theorem m7bbhb_02b_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_pPos m7bbhb_02b_pNeg m7bbhb_02b_pPosCol m7bbhb_02b_pNegCol
      4096 4108 11025 11040 8000 3
      48 1
      2837 64 m7bbhb_02b_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od3_121 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbhb_02b_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_pPos m7bbhb_02b_pNeg m7bbhb_02b_pPosCol m7bbhb_02b_pNegCol
      4096 4108 11025 11040 8000 3
      48 1
      4 1 m7bbhb_02b_od3_boxes = true :=
  m7bbhb_02b_od3_ok_s0 <|
  m7bbhb_02b_od3_ok_s1 <|
  m7bbhb_02b_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
