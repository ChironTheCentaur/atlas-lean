/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM7HiR2T700bbCore

/-!
# Mixed Odd Chunk 3 for `[0.514625,0.515]x[1.373875,1.3745]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7hr2t7_00bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr2t7_00bb_od3_0 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_1 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_2 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_3 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_4 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_5 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_6 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_7 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_8 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_9 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨137, 138, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_10 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨138, 139, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_11 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_12 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨140, 141, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_13 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨282, 283, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_14 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨283, 284, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_15 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_16 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_17 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_18 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_19 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨576, 577, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_20 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨577, 578, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_21 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨578, 579, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_22 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_23 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨580, 581, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_24 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨581, 582, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_25 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨582, 583, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_26 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨583, 584, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_27 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨584, 585, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_28 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨585, 586, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_29 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨586, 587, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_30 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_31 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_32 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨589, 590, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_33 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨590, 591, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_34 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨591, 592, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_35 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨592, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_36 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨593, 594, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_37 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨594, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_38 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨595, 596, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_39 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_40 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_41 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨598, 599, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_42 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨599, 600, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_43 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨600, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_44 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨601, 602, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_45 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨301, 302, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_46 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨302, 303, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_47 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨303, 304, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_48 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨304, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_49 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨305, 306, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_50 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_51 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_52 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_53 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_54 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_55 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_56 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨156, 157, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_57 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨157, 158, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_58 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨158, 159, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_59 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨159, 160, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_60 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨160, 161, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_61 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨161, 162, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_62 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨162, 163, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_63 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨163, 164, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_64 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨164, 165, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_65 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨165, 166, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_66 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨166, 167, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_67 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨167, 169, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_68 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨169, 171, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_69 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨171, 173, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_70 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨173, 175, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_71 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨175, 177, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_72 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨177, 179, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_73 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨179, 181, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_74 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨181, 183, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_75 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨183, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_76 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨185, 187, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_77 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨187, 191, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_78 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨191, 195, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_79 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨195, 199, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_80 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨199, 203, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_81 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨203, 207, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_82 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨207, 211, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_83 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨211, 215, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_84 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨215, 219, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_85 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨219, 223, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_86 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨223, 231, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_87 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨231, 239, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_88 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨239, 247, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_89 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨247, 255, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_90 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨255, 263, 32, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_91 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨263, 271, 32, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_92 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨271, 279, 32, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_93 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨279, 287, 32, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_94 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨287, 295, 32, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_95 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨295, 303, 32, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_96 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨303, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_97 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨319, 335, 32, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_98 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨335, 351, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_99 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨351, 367, 32, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_100 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨367, 383, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_101 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨383, 399, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_102 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨399, 415, 32, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_103 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨415, 431, 32, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_104 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨431, 447, 32, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_105 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨447, 463, 32, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_106 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨463, 495, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_107 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨495, 527, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_108 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨527, 559, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_109 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨559, 591, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_110 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨591, 623, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_111 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨623, 655, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_112 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨655, 687, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_113 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨687, 719, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_114 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨719, 751, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_115 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨751, 783, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_116 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨783, 815, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_117 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨815, 879, 32, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_118 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨879, 943, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_119 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨943, 1007, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_120 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨1007, 1071, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_121 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨1071, 1135, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_122 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨1135, 1199, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_123 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨1199, 1263, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_124 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨1263, 1327, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_125 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨1327, 1391, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_126 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨1391, 1455, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_127 :
    m7hr2t7_00bb_odBoxOk 3
      ⟨1455, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00bb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00bb_pPos m7hr2t7_00bb_pNeg m7hr2t7_00bb_pPosCol m7hr2t7_00bb_pNegCol
      4117 4120 10991 10996 8000 3
      48 1
      160 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00bb_pPos m7hr2t7_00bb_pNeg m7hr2t7_00bb_pPosCol m7hr2t7_00bb_pNegCol
      4117 4120 10991 10996 8000 3
      48 1
      4 1 (m7hr2t7_00bb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_59 <|
  hr
private theorem m7hr2t7_00bb_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00bb_pPos m7hr2t7_00bb_pNeg m7hr2t7_00bb_pPosCol m7hr2t7_00bb_pNegCol
      4117 4120 10991 10996 8000 3
      48 1
      1007 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00bb_pPos m7hr2t7_00bb_pNeg m7hr2t7_00bb_pPosCol m7hr2t7_00bb_pNegCol
      4117 4120 10991 10996 8000 3
      48 1
      160 32 (m7hr2t7_00bb_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_119 <|
  hr
private theorem m7hr2t7_00bb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00bb_pPos m7hr2t7_00bb_pNeg m7hr2t7_00bb_pPosCol m7hr2t7_00bb_pNegCol
      4117 4120 10991 10996 8000 3
      48 1
      1007 32 m7hr2t7_00bb_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00bb_od3_127 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hr2t7_00bb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00bb_pPos m7hr2t7_00bb_pNeg m7hr2t7_00bb_pPosCol m7hr2t7_00bb_pNegCol
      4117 4120 10991 10996 8000 3
      48 1
      4 1 m7hr2t7_00bb_od3_boxes = true :=
  m7hr2t7_00bb_od3_ok_s0 <|
  m7hr2t7_00bb_od3_ok_s1 <|
  m7hr2t7_00bb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
