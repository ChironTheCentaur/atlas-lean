/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM7HiR2T600aCore

/-!
# Mixed Odd Chunk 3 for `[0.51425,0.514625]x[1.372,1.37325]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7hr2t6_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr2t6_00a_od3_0 :
    m7hr2t6_00a_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_1 :
    m7hr2t6_00a_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_2 :
    m7hr2t6_00a_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_3 :
    m7hr2t6_00a_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_4 :
    m7hr2t6_00a_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_5 :
    m7hr2t6_00a_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_6 :
    m7hr2t6_00a_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_7 :
    m7hr2t6_00a_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_8 :
    m7hr2t6_00a_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_9 :
    m7hr2t6_00a_odBoxOk 3
      ⟨137, 138, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_10 :
    m7hr2t6_00a_odBoxOk 3
      ⟨138, 139, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_11 :
    m7hr2t6_00a_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_12 :
    m7hr2t6_00a_odBoxOk 3
      ⟨140, 141, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_13 :
    m7hr2t6_00a_odBoxOk 3
      ⟨282, 283, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_14 :
    m7hr2t6_00a_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_15 :
    m7hr2t6_00a_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_16 :
    m7hr2t6_00a_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_17 :
    m7hr2t6_00a_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_18 :
    m7hr2t6_00a_odBoxOk 3
      ⟨287, 288, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_19 :
    m7hr2t6_00a_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_20 :
    m7hr2t6_00a_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_21 :
    m7hr2t6_00a_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_22 :
    m7hr2t6_00a_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_23 :
    m7hr2t6_00a_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_24 :
    m7hr2t6_00a_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_25 :
    m7hr2t6_00a_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_26 :
    m7hr2t6_00a_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_27 :
    m7hr2t6_00a_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_28 :
    m7hr2t6_00a_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_29 :
    m7hr2t6_00a_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_30 :
    m7hr2t6_00a_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_31 :
    m7hr2t6_00a_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_32 :
    m7hr2t6_00a_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_33 :
    m7hr2t6_00a_odBoxOk 3
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_34 :
    m7hr2t6_00a_odBoxOk 3
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_35 :
    m7hr2t6_00a_odBoxOk 3
      ⟨592, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_36 :
    m7hr2t6_00a_odBoxOk 3
      ⟨593, 594, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_37 :
    m7hr2t6_00a_odBoxOk 3
      ⟨594, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_38 :
    m7hr2t6_00a_odBoxOk 3
      ⟨595, 596, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_39 :
    m7hr2t6_00a_odBoxOk 3
      ⟨596, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_40 :
    m7hr2t6_00a_odBoxOk 3
      ⟨597, 598, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_41 :
    m7hr2t6_00a_odBoxOk 3
      ⟨299, 300, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_42 :
    m7hr2t6_00a_odBoxOk 3
      ⟨300, 301, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_43 :
    m7hr2t6_00a_odBoxOk 3
      ⟨301, 302, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_44 :
    m7hr2t6_00a_odBoxOk 3
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_45 :
    m7hr2t6_00a_odBoxOk 3
      ⟨303, 304, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_46 :
    m7hr2t6_00a_odBoxOk 3
      ⟨304, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_47 :
    m7hr2t6_00a_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_48 :
    m7hr2t6_00a_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_49 :
    m7hr2t6_00a_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_50 :
    m7hr2t6_00a_odBoxOk 3
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_51 :
    m7hr2t6_00a_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_52 :
    m7hr2t6_00a_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_53 :
    m7hr2t6_00a_odBoxOk 3
      ⟨311, 313, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_54 :
    m7hr2t6_00a_odBoxOk 3
      ⟨313, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_55 :
    m7hr2t6_00a_odBoxOk 3
      ⟨315, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_56 :
    m7hr2t6_00a_odBoxOk 3
      ⟨317, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_57 :
    m7hr2t6_00a_odBoxOk 3
      ⟨319, 321, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_58 :
    m7hr2t6_00a_odBoxOk 3
      ⟨321, 323, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_59 :
    m7hr2t6_00a_odBoxOk 3
      ⟨323, 325, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_60 :
    m7hr2t6_00a_odBoxOk 3
      ⟨325, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_61 :
    m7hr2t6_00a_odBoxOk 3
      ⟨327, 329, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_62 :
    m7hr2t6_00a_odBoxOk 3
      ⟨329, 331, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_63 :
    m7hr2t6_00a_odBoxOk 3
      ⟨331, 333, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_64 :
    m7hr2t6_00a_odBoxOk 3
      ⟨333, 337, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_65 :
    m7hr2t6_00a_odBoxOk 3
      ⟨337, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_66 :
    m7hr2t6_00a_odBoxOk 3
      ⟨341, 345, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_67 :
    m7hr2t6_00a_odBoxOk 3
      ⟨345, 349, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_68 :
    m7hr2t6_00a_odBoxOk 3
      ⟨349, 353, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_69 :
    m7hr2t6_00a_odBoxOk 3
      ⟨353, 357, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_70 :
    m7hr2t6_00a_odBoxOk 3
      ⟨357, 361, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_71 :
    m7hr2t6_00a_odBoxOk 3
      ⟨361, 365, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_72 :
    m7hr2t6_00a_odBoxOk 3
      ⟨365, 369, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_73 :
    m7hr2t6_00a_odBoxOk 3
      ⟨369, 373, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_74 :
    m7hr2t6_00a_odBoxOk 3
      ⟨373, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_75 :
    m7hr2t6_00a_odBoxOk 3
      ⟨381, 389, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_76 :
    m7hr2t6_00a_odBoxOk 3
      ⟨389, 397, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_77 :
    m7hr2t6_00a_odBoxOk 3
      ⟨397, 405, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_78 :
    m7hr2t6_00a_odBoxOk 3
      ⟨405, 413, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_79 :
    m7hr2t6_00a_odBoxOk 3
      ⟨413, 421, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_80 :
    m7hr2t6_00a_odBoxOk 3
      ⟨421, 429, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_81 :
    m7hr2t6_00a_odBoxOk 3
      ⟨429, 437, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_82 :
    m7hr2t6_00a_odBoxOk 3
      ⟨437, 445, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_83 :
    m7hr2t6_00a_odBoxOk 3
      ⟨445, 461, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_84 :
    m7hr2t6_00a_odBoxOk 3
      ⟨461, 477, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_85 :
    m7hr2t6_00a_odBoxOk 3
      ⟨477, 493, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_86 :
    m7hr2t6_00a_odBoxOk 3
      ⟨493, 509, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_87 :
    m7hr2t6_00a_odBoxOk 3
      ⟨509, 525, 64, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_88 :
    m7hr2t6_00a_odBoxOk 3
      ⟨525, 541, 64, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_89 :
    m7hr2t6_00a_odBoxOk 3
      ⟨541, 557, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_90 :
    m7hr2t6_00a_odBoxOk 3
      ⟨557, 573, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_91 :
    m7hr2t6_00a_odBoxOk 3
      ⟨573, 589, 64, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_92 :
    m7hr2t6_00a_odBoxOk 3
      ⟨589, 605, 64, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_93 :
    m7hr2t6_00a_odBoxOk 3
      ⟨605, 637, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_94 :
    m7hr2t6_00a_odBoxOk 3
      ⟨637, 669, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_95 :
    m7hr2t6_00a_odBoxOk 3
      ⟨669, 701, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_96 :
    m7hr2t6_00a_odBoxOk 3
      ⟨701, 733, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_97 :
    m7hr2t6_00a_odBoxOk 3
      ⟨733, 765, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_98 :
    m7hr2t6_00a_odBoxOk 3
      ⟨765, 797, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_99 :
    m7hr2t6_00a_odBoxOk 3
      ⟨797, 829, 64, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_100 :
    m7hr2t6_00a_odBoxOk 3
      ⟨829, 861, 64, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_101 :
    m7hr2t6_00a_odBoxOk 3
      ⟨861, 893, 64, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_102 :
    m7hr2t6_00a_odBoxOk 3
      ⟨893, 925, 64, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_103 :
    m7hr2t6_00a_odBoxOk 3
      ⟨925, 989, 64, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_104 :
    m7hr2t6_00a_odBoxOk 3
      ⟨989, 1053, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_105 :
    m7hr2t6_00a_odBoxOk 3
      ⟨1053, 1117, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_106 :
    m7hr2t6_00a_odBoxOk 3
      ⟨1117, 1181, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_107 :
    m7hr2t6_00a_odBoxOk 3
      ⟨1181, 1245, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_108 :
    m7hr2t6_00a_odBoxOk 3
      ⟨1245, 1309, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_109 :
    m7hr2t6_00a_odBoxOk 3
      ⟨1309, 1373, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_110 :
    m7hr2t6_00a_odBoxOk 3
      ⟨1373, 1437, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_111 :
    m7hr2t6_00a_odBoxOk 3
      ⟨1437, 1501, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_112 :
    m7hr2t6_00a_odBoxOk 3
      ⟨1501, 1565, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_113 :
    m7hr2t6_00a_odBoxOk 3
      ⟨1565, 1629, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_114 :
    m7hr2t6_00a_odBoxOk 3
      ⟨1629, 1757, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_115 :
    m7hr2t6_00a_odBoxOk 3
      ⟨1757, 1885, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_116 :
    m7hr2t6_00a_odBoxOk 3
      ⟨1885, 2013, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_117 :
    m7hr2t6_00a_odBoxOk 3
      ⟨2013, 2141, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_118 :
    m7hr2t6_00a_odBoxOk 3
      ⟨2141, 2269, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_119 :
    m7hr2t6_00a_odBoxOk 3
      ⟨2269, 2397, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_120 :
    m7hr2t6_00a_odBoxOk 3
      ⟨2397, 2525, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_121 :
    m7hr2t6_00a_odBoxOk 3
      ⟨2525, 2653, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_122 :
    m7hr2t6_00a_odBoxOk 3
      ⟨2653, 2781, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_123 :
    m7hr2t6_00a_odBoxOk 3
      ⟨2781, 2909, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_124 :
    m7hr2t6_00a_odBoxOk 3
      ⟨2909, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00a_pPos m7hr2t6_00a_pNeg m7hr2t6_00a_pPosCol m7hr2t6_00a_pNegCol
      4114 4117 10976 10986 8000 3
      48 1
      325 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00a_pPos m7hr2t6_00a_pNeg m7hr2t6_00a_pPosCol m7hr2t6_00a_pNegCol
      4114 4117 10976 10986 8000 3
      48 1
      4 1 (m7hr2t6_00a_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_59 <|
  hr
private theorem m7hr2t6_00a_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00a_pPos m7hr2t6_00a_pNeg m7hr2t6_00a_pPosCol m7hr2t6_00a_pNegCol
      4114 4117 10976 10986 8000 3
      48 1
      2397 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00a_pPos m7hr2t6_00a_pNeg m7hr2t6_00a_pPosCol m7hr2t6_00a_pNegCol
      4114 4117 10976 10986 8000 3
      48 1
      325 64 (m7hr2t6_00a_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_119 <|
  hr
private theorem m7hr2t6_00a_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00a_pPos m7hr2t6_00a_pNeg m7hr2t6_00a_pPosCol m7hr2t6_00a_pNegCol
      4114 4117 10976 10986 8000 3
      48 1
      2397 64 m7hr2t6_00a_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od3_124 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hr2t6_00a_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00a_pPos m7hr2t6_00a_pNeg m7hr2t6_00a_pPosCol m7hr2t6_00a_pNegCol
      4114 4117 10976 10986 8000 3
      48 1
      4 1 m7hr2t6_00a_od3_boxes = true :=
  m7hr2t6_00a_od3_ok_s0 <|
  m7hr2t6_00a_od3_ok_s1 <|
  m7hr2t6_00a_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
