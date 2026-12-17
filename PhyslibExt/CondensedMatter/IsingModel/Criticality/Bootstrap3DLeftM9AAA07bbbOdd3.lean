/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA07bbbCore

/-!
# Mixed Odd Chunk 3 for `[0.51675,0.517]x[1.365469,1.36625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9aaa_07bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_07bbb_od3_0 :
    m9aaa_07bbb_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_1 :
    m9aaa_07bbb_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_2 :
    m9aaa_07bbb_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_3 :
    m9aaa_07bbb_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_4 :
    m9aaa_07bbb_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_5 :
    m9aaa_07bbb_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_6 :
    m9aaa_07bbb_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_7 :
    m9aaa_07bbb_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_8 :
    m9aaa_07bbb_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_9 :
    m9aaa_07bbb_odBoxOk 3
      ⟨137, 138, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_10 :
    m9aaa_07bbb_odBoxOk 3
      ⟨138, 139, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_11 :
    m9aaa_07bbb_odBoxOk 3
      ⟨139, 140, 32, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_12 :
    m9aaa_07bbb_odBoxOk 3
      ⟨280, 281, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_13 :
    m9aaa_07bbb_odBoxOk 3
      ⟨281, 282, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_14 :
    m9aaa_07bbb_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_15 :
    m9aaa_07bbb_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_16 :
    m9aaa_07bbb_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_17 :
    m9aaa_07bbb_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_18 :
    m9aaa_07bbb_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_19 :
    m9aaa_07bbb_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_20 :
    m9aaa_07bbb_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_21 :
    m9aaa_07bbb_odBoxOk 3
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_22 :
    m9aaa_07bbb_odBoxOk 3
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_23 :
    m9aaa_07bbb_odBoxOk 3
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_24 :
    m9aaa_07bbb_odBoxOk 3
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_25 :
    m9aaa_07bbb_odBoxOk 3
      ⟨293, 294, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_26 :
    m9aaa_07bbb_odBoxOk 3
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_27 :
    m9aaa_07bbb_odBoxOk 3
      ⟨295, 296, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_28 :
    m9aaa_07bbb_odBoxOk 3
      ⟨296, 297, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_29 :
    m9aaa_07bbb_odBoxOk 3
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_30 :
    m9aaa_07bbb_odBoxOk 3
      ⟨298, 299, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_31 :
    m9aaa_07bbb_odBoxOk 3
      ⟨299, 300, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_32 :
    m9aaa_07bbb_odBoxOk 3
      ⟨300, 301, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_33 :
    m9aaa_07bbb_odBoxOk 3
      ⟨301, 302, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_34 :
    m9aaa_07bbb_odBoxOk 3
      ⟨302, 303, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_35 :
    m9aaa_07bbb_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_36 :
    m9aaa_07bbb_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_37 :
    m9aaa_07bbb_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_38 :
    m9aaa_07bbb_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_39 :
    m9aaa_07bbb_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_40 :
    m9aaa_07bbb_odBoxOk 3
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_41 :
    m9aaa_07bbb_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_42 :
    m9aaa_07bbb_odBoxOk 3
      ⟨310, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_43 :
    m9aaa_07bbb_odBoxOk 3
      ⟨311, 312, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_44 :
    m9aaa_07bbb_odBoxOk 3
      ⟨312, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_45 :
    m9aaa_07bbb_odBoxOk 3
      ⟨313, 314, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_46 :
    m9aaa_07bbb_odBoxOk 3
      ⟨314, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_47 :
    m9aaa_07bbb_odBoxOk 3
      ⟨315, 316, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_48 :
    m9aaa_07bbb_odBoxOk 3
      ⟨316, 317, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_49 :
    m9aaa_07bbb_odBoxOk 3
      ⟨317, 318, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_50 :
    m9aaa_07bbb_odBoxOk 3
      ⟨318, 319, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_51 :
    m9aaa_07bbb_odBoxOk 3
      ⟨319, 320, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_52 :
    m9aaa_07bbb_odBoxOk 3
      ⟨320, 321, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_53 :
    m9aaa_07bbb_odBoxOk 3
      ⟨321, 322, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_54 :
    m9aaa_07bbb_odBoxOk 3
      ⟨322, 323, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_55 :
    m9aaa_07bbb_odBoxOk 3
      ⟨323, 324, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_56 :
    m9aaa_07bbb_odBoxOk 3
      ⟨324, 325, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_57 :
    m9aaa_07bbb_odBoxOk 3
      ⟨325, 326, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_58 :
    m9aaa_07bbb_odBoxOk 3
      ⟨326, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_59 :
    m9aaa_07bbb_odBoxOk 3
      ⟨327, 328, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_60 :
    m9aaa_07bbb_odBoxOk 3
      ⟨328, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_61 :
    m9aaa_07bbb_odBoxOk 3
      ⟨329, 330, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_62 :
    m9aaa_07bbb_odBoxOk 3
      ⟨330, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_63 :
    m9aaa_07bbb_odBoxOk 3
      ⟨331, 333, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_64 :
    m9aaa_07bbb_odBoxOk 3
      ⟨333, 335, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_65 :
    m9aaa_07bbb_odBoxOk 3
      ⟨335, 337, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_66 :
    m9aaa_07bbb_odBoxOk 3
      ⟨337, 339, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_67 :
    m9aaa_07bbb_odBoxOk 3
      ⟨339, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_68 :
    m9aaa_07bbb_odBoxOk 3
      ⟨341, 343, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_69 :
    m9aaa_07bbb_odBoxOk 3
      ⟨343, 345, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_70 :
    m9aaa_07bbb_odBoxOk 3
      ⟨345, 347, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_71 :
    m9aaa_07bbb_odBoxOk 3
      ⟨347, 349, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_72 :
    m9aaa_07bbb_odBoxOk 3
      ⟨349, 353, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_73 :
    m9aaa_07bbb_odBoxOk 3
      ⟨353, 357, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_74 :
    m9aaa_07bbb_odBoxOk 3
      ⟨357, 361, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_75 :
    m9aaa_07bbb_odBoxOk 3
      ⟨361, 365, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_76 :
    m9aaa_07bbb_odBoxOk 3
      ⟨365, 369, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_77 :
    m9aaa_07bbb_odBoxOk 3
      ⟨369, 373, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_78 :
    m9aaa_07bbb_odBoxOk 3
      ⟨373, 377, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_79 :
    m9aaa_07bbb_odBoxOk 3
      ⟨377, 381, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_80 :
    m9aaa_07bbb_odBoxOk 3
      ⟨381, 389, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_81 :
    m9aaa_07bbb_odBoxOk 3
      ⟨389, 397, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_82 :
    m9aaa_07bbb_odBoxOk 3
      ⟨397, 405, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_83 :
    m9aaa_07bbb_odBoxOk 3
      ⟨405, 413, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_84 :
    m9aaa_07bbb_odBoxOk 3
      ⟨413, 421, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_85 :
    m9aaa_07bbb_odBoxOk 3
      ⟨421, 429, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_86 :
    m9aaa_07bbb_odBoxOk 3
      ⟨429, 437, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_87 :
    m9aaa_07bbb_odBoxOk 3
      ⟨437, 445, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_88 :
    m9aaa_07bbb_odBoxOk 3
      ⟨445, 453, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_89 :
    m9aaa_07bbb_odBoxOk 3
      ⟨453, 461, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_90 :
    m9aaa_07bbb_odBoxOk 3
      ⟨461, 477, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_91 :
    m9aaa_07bbb_odBoxOk 3
      ⟨477, 493, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_92 :
    m9aaa_07bbb_odBoxOk 3
      ⟨493, 509, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_93 :
    m9aaa_07bbb_odBoxOk 3
      ⟨509, 525, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_94 :
    m9aaa_07bbb_odBoxOk 3
      ⟨525, 541, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_95 :
    m9aaa_07bbb_odBoxOk 3
      ⟨541, 557, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_96 :
    m9aaa_07bbb_odBoxOk 3
      ⟨557, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_97 :
    m9aaa_07bbb_odBoxOk 3
      ⟨573, 589, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_98 :
    m9aaa_07bbb_odBoxOk 3
      ⟨589, 605, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_99 :
    m9aaa_07bbb_odBoxOk 3
      ⟨605, 621, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_100 :
    m9aaa_07bbb_odBoxOk 3
      ⟨621, 637, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_101 :
    m9aaa_07bbb_odBoxOk 3
      ⟨637, 653, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_102 :
    m9aaa_07bbb_odBoxOk 3
      ⟨653, 669, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_103 :
    m9aaa_07bbb_odBoxOk 3
      ⟨669, 685, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_104 :
    m9aaa_07bbb_odBoxOk 3
      ⟨685, 701, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_105 :
    m9aaa_07bbb_odBoxOk 3
      ⟨701, 717, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_106 :
    m9aaa_07bbb_odBoxOk 3
      ⟨717, 733, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_107 :
    m9aaa_07bbb_odBoxOk 3
      ⟨733, 749, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_108 :
    m9aaa_07bbb_odBoxOk 3
      ⟨749, 765, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_109 :
    m9aaa_07bbb_odBoxOk 3
      ⟨765, 781, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_110 :
    m9aaa_07bbb_odBoxOk 3
      ⟨781, 797, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_111 :
    m9aaa_07bbb_odBoxOk 3
      ⟨797, 813, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_112 :
    m9aaa_07bbb_odBoxOk 3
      ⟨813, 845, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_113 :
    m9aaa_07bbb_odBoxOk 3
      ⟨845, 877, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_114 :
    m9aaa_07bbb_odBoxOk 3
      ⟨877, 909, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_115 :
    m9aaa_07bbb_odBoxOk 3
      ⟨909, 941, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_116 :
    m9aaa_07bbb_odBoxOk 3
      ⟨941, 973, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_117 :
    m9aaa_07bbb_odBoxOk 3
      ⟨973, 1005, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_118 :
    m9aaa_07bbb_odBoxOk 3
      ⟨1005, 1037, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_119 :
    m9aaa_07bbb_odBoxOk 3
      ⟨1037, 1069, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_120 :
    m9aaa_07bbb_odBoxOk 3
      ⟨1069, 1101, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_121 :
    m9aaa_07bbb_odBoxOk 3
      ⟨1101, 1133, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_122 :
    m9aaa_07bbb_odBoxOk 3
      ⟨1133, 1165, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_123 :
    m9aaa_07bbb_odBoxOk 3
      ⟨1165, 1229, 64, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_124 :
    m9aaa_07bbb_odBoxOk 3
      ⟨1229, 1293, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_125 :
    m9aaa_07bbb_odBoxOk 3
      ⟨1293, 1357, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_126 :
    m9aaa_07bbb_odBoxOk 3
      ⟨1357, 1421, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_127 :
    m9aaa_07bbb_odBoxOk 3
      ⟨1421, 1485, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_128 :
    m9aaa_07bbb_odBoxOk 3
      ⟨1485, 1549, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_129 :
    m9aaa_07bbb_odBoxOk 3
      ⟨1549, 1613, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_130 :
    m9aaa_07bbb_odBoxOk 3
      ⟨1613, 1677, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_131 :
    m9aaa_07bbb_odBoxOk 3
      ⟨1677, 1805, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_132 :
    m9aaa_07bbb_odBoxOk 3
      ⟨1805, 1933, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_133 :
    m9aaa_07bbb_odBoxOk 3
      ⟨1933, 2061, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_134 :
    m9aaa_07bbb_odBoxOk 3
      ⟨2061, 2189, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_135 :
    m9aaa_07bbb_odBoxOk 3
      ⟨2189, 2317, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_136 :
    m9aaa_07bbb_odBoxOk 3
      ⟨2317, 2445, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_137 :
    m9aaa_07bbb_odBoxOk 3
      ⟨2445, 2573, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_138 :
    m9aaa_07bbb_odBoxOk 3
      ⟨2573, 2829, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_139 :
    m9aaa_07bbb_odBoxOk 3
      ⟨2829, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 3
      48 1
      328 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 3
      48 1
      4 1 (m9aaa_07bbb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_59 <|
  hr
private theorem m9aaa_07bbb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 3
      48 1
      1069 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 3
      48 1
      328 64 (m9aaa_07bbb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_119 <|
  hr
private theorem m9aaa_07bbb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 3
      48 1
      1069 64 m9aaa_07bbb_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od3_139 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aaa_07bbb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 3
      48 1
      4 1 m9aaa_07bbb_od3_boxes = true :=
  m9aaa_07bbb_od3_ok_s0 <|
  m9aaa_07bbb_od3_ok_s1 <|
  m9aaa_07bbb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
