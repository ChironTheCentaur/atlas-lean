/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Core

/-!
# Mixed Odd Chunk 3 for `[0.5145,0.515]x[1.3695,1.37075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `sms2_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms2_00_od3_0 :
    sms2_00_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_1 :
    sms2_00_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_2 :
    sms2_00_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_3 :
    sms2_00_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_4 :
    sms2_00_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_5 :
    sms2_00_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_6 :
    sms2_00_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_7 :
    sms2_00_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_8 :
    sms2_00_odBoxOk 3
      ⟨136, 137, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_9 :
    sms2_00_odBoxOk 3
      ⟨137, 138, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_10 :
    sms2_00_odBoxOk 3
      ⟨138, 139, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_11 :
    sms2_00_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_12 :
    sms2_00_odBoxOk 3
      ⟨140, 141, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_13 :
    sms2_00_odBoxOk 3
      ⟨282, 283, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_14 :
    sms2_00_odBoxOk 3
      ⟨283, 284, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_15 :
    sms2_00_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_16 :
    sms2_00_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_17 :
    sms2_00_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_18 :
    sms2_00_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_19 :
    sms2_00_odBoxOk 3
      ⟨288, 289, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_20 :
    sms2_00_odBoxOk 3
      ⟨289, 290, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_21 :
    sms2_00_odBoxOk 3
      ⟨290, 291, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_22 :
    sms2_00_odBoxOk 3
      ⟨291, 292, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_23 :
    sms2_00_odBoxOk 3
      ⟨292, 293, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_24 :
    sms2_00_odBoxOk 3
      ⟨293, 294, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_25 :
    sms2_00_odBoxOk 3
      ⟨294, 295, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_26 :
    sms2_00_odBoxOk 3
      ⟨295, 296, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_27 :
    sms2_00_odBoxOk 3
      ⟨296, 297, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_28 :
    sms2_00_odBoxOk 3
      ⟨297, 298, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_29 :
    sms2_00_odBoxOk 3
      ⟨298, 299, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_30 :
    sms2_00_odBoxOk 3
      ⟨299, 300, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_31 :
    sms2_00_odBoxOk 3
      ⟨300, 301, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_32 :
    sms2_00_odBoxOk 3
      ⟨301, 302, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_33 :
    sms2_00_odBoxOk 3
      ⟨302, 303, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_34 :
    sms2_00_odBoxOk 3
      ⟨303, 304, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_35 :
    sms2_00_odBoxOk 3
      ⟨304, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_36 :
    sms2_00_odBoxOk 3
      ⟨305, 306, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_37 :
    sms2_00_odBoxOk 3
      ⟨306, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_38 :
    sms2_00_odBoxOk 3
      ⟨307, 308, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_39 :
    sms2_00_odBoxOk 3
      ⟨308, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_40 :
    sms2_00_odBoxOk 3
      ⟨309, 310, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_41 :
    sms2_00_odBoxOk 3
      ⟨310, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_42 :
    sms2_00_odBoxOk 3
      ⟨311, 312, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_43 :
    sms2_00_odBoxOk 3
      ⟨312, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_44 :
    sms2_00_odBoxOk 3
      ⟨313, 314, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_45 :
    sms2_00_odBoxOk 3
      ⟨314, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_46 :
    sms2_00_odBoxOk 3
      ⟨315, 316, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_47 :
    sms2_00_odBoxOk 3
      ⟨316, 317, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_48 :
    sms2_00_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_49 :
    sms2_00_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_50 :
    sms2_00_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_51 :
    sms2_00_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_52 :
    sms2_00_odBoxOk 3
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_53 :
    sms2_00_odBoxOk 3
      ⟨322, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_54 :
    sms2_00_odBoxOk 3
      ⟨323, 324, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_55 :
    sms2_00_odBoxOk 3
      ⟨324, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_56 :
    sms2_00_odBoxOk 3
      ⟨325, 326, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_57 :
    sms2_00_odBoxOk 3
      ⟨163, 164, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_58 :
    sms2_00_odBoxOk 3
      ⟨164, 165, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_59 :
    sms2_00_odBoxOk 3
      ⟨165, 166, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_60 :
    sms2_00_odBoxOk 3
      ⟨166, 167, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_61 :
    sms2_00_odBoxOk 3
      ⟨167, 168, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_62 :
    sms2_00_odBoxOk 3
      ⟨168, 169, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_63 :
    sms2_00_odBoxOk 3
      ⟨169, 170, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_64 :
    sms2_00_odBoxOk 3
      ⟨170, 171, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_65 :
    sms2_00_odBoxOk 3
      ⟨171, 172, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_66 :
    sms2_00_odBoxOk 3
      ⟨172, 173, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_67 :
    sms2_00_odBoxOk 3
      ⟨173, 175, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_68 :
    sms2_00_odBoxOk 3
      ⟨175, 177, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_69 :
    sms2_00_odBoxOk 3
      ⟨177, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_70 :
    sms2_00_odBoxOk 3
      ⟨179, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_71 :
    sms2_00_odBoxOk 3
      ⟨181, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_72 :
    sms2_00_odBoxOk 3
      ⟨183, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_73 :
    sms2_00_odBoxOk 3
      ⟨185, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_74 :
    sms2_00_odBoxOk 3
      ⟨187, 189, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_75 :
    sms2_00_odBoxOk 3
      ⟨189, 191, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_76 :
    sms2_00_odBoxOk 3
      ⟨191, 195, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_77 :
    sms2_00_odBoxOk 3
      ⟨195, 199, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_78 :
    sms2_00_odBoxOk 3
      ⟨199, 203, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_79 :
    sms2_00_odBoxOk 3
      ⟨203, 207, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_80 :
    sms2_00_odBoxOk 3
      ⟨207, 211, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_81 :
    sms2_00_odBoxOk 3
      ⟨211, 215, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_82 :
    sms2_00_odBoxOk 3
      ⟨215, 219, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_83 :
    sms2_00_odBoxOk 3
      ⟨219, 223, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_84 :
    sms2_00_odBoxOk 3
      ⟨223, 227, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_85 :
    sms2_00_odBoxOk 3
      ⟨227, 231, 32, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_86 :
    sms2_00_odBoxOk 3
      ⟨231, 239, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_87 :
    sms2_00_odBoxOk 3
      ⟨239, 247, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_88 :
    sms2_00_odBoxOk 3
      ⟨247, 255, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_89 :
    sms2_00_odBoxOk 3
      ⟨255, 263, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_90 :
    sms2_00_odBoxOk 3
      ⟨263, 271, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_91 :
    sms2_00_odBoxOk 3
      ⟨271, 279, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_92 :
    sms2_00_odBoxOk 3
      ⟨279, 287, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_93 :
    sms2_00_odBoxOk 3
      ⟨287, 295, 32, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_94 :
    sms2_00_odBoxOk 3
      ⟨295, 303, 32, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_95 :
    sms2_00_odBoxOk 3
      ⟨303, 311, 32, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_96 :
    sms2_00_odBoxOk 3
      ⟨311, 319, 32, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_97 :
    sms2_00_odBoxOk 3
      ⟨319, 327, 32, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_98 :
    sms2_00_odBoxOk 3
      ⟨327, 335, 32, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_99 :
    sms2_00_odBoxOk 3
      ⟨335, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_100 :
    sms2_00_odBoxOk 3
      ⟨351, 367, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_101 :
    sms2_00_odBoxOk 3
      ⟨367, 383, 32, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_102 :
    sms2_00_odBoxOk 3
      ⟨383, 399, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_103 :
    sms2_00_odBoxOk 3
      ⟨399, 415, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_104 :
    sms2_00_odBoxOk 3
      ⟨415, 431, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_105 :
    sms2_00_odBoxOk 3
      ⟨431, 447, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_106 :
    sms2_00_odBoxOk 3
      ⟨447, 463, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_107 :
    sms2_00_odBoxOk 3
      ⟨463, 479, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_108 :
    sms2_00_odBoxOk 3
      ⟨479, 495, 32, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_109 :
    sms2_00_odBoxOk 3
      ⟨495, 511, 32, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_110 :
    sms2_00_odBoxOk 3
      ⟨511, 527, 32, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_111 :
    sms2_00_odBoxOk 3
      ⟨527, 543, 32, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_112 :
    sms2_00_odBoxOk 3
      ⟨543, 559, 32, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_113 :
    sms2_00_odBoxOk 3
      ⟨559, 575, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_114 :
    sms2_00_odBoxOk 3
      ⟨575, 607, 32, 31, 9, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_115 :
    sms2_00_odBoxOk 3
      ⟨607, 639, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_116 :
    sms2_00_odBoxOk 3
      ⟨639, 671, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_117 :
    sms2_00_odBoxOk 3
      ⟨671, 703, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_118 :
    sms2_00_odBoxOk 3
      ⟨703, 735, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_119 :
    sms2_00_odBoxOk 3
      ⟨735, 767, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_120 :
    sms2_00_odBoxOk 3
      ⟨767, 799, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_121 :
    sms2_00_odBoxOk 3
      ⟨799, 831, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_122 :
    sms2_00_odBoxOk 3
      ⟨831, 863, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_123 :
    sms2_00_odBoxOk 3
      ⟨863, 895, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_124 :
    sms2_00_odBoxOk 3
      ⟨895, 927, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_125 :
    sms2_00_odBoxOk 3
      ⟨927, 959, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_126 :
    sms2_00_odBoxOk 3
      ⟨959, 991, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_127 :
    sms2_00_odBoxOk 3
      ⟨991, 1055, 32, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_128 :
    sms2_00_odBoxOk 3
      ⟨1055, 1119, 32, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_129 :
    sms2_00_odBoxOk 3
      ⟨1119, 1183, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_130 :
    sms2_00_odBoxOk 3
      ⟨1183, 1247, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_131 :
    sms2_00_odBoxOk 3
      ⟨1247, 1311, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_132 :
    sms2_00_odBoxOk 3
      ⟨1311, 1375, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_133 :
    sms2_00_odBoxOk 3
      ⟨1375, 1439, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_134 :
    sms2_00_odBoxOk 3
      ⟨1439, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 3
      48 1
      166 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 3
      48 1
      4 1 (sms2_00_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_59 <|
  hr
private theorem sms2_00_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 3
      48 1
      767 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 3
      48 1
      166 32 (sms2_00_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_119 <|
  hr
private theorem sms2_00_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 3
      48 1
      767 32 sms2_00_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od3_134 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem sms2_00_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 3
      48 1
      4 1 sms2_00_od3_boxes = true :=
  sms2_00_od3_ok_s0 <|
  sms2_00_od3_ok_s1 <|
  sms2_00_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
