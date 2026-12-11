/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Core

/-!
# Mixed Odd Chunk 3 for `[0.5145,0.515]x[1.368,1.3695]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `sms1_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms1_00_od3_0 :
    sms1_00_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_1 :
    sms1_00_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_2 :
    sms1_00_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_3 :
    sms1_00_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_4 :
    sms1_00_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_5 :
    sms1_00_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_6 :
    sms1_00_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_7 :
    sms1_00_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_8 :
    sms1_00_odBoxOk 3
      ⟨136, 137, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_9 :
    sms1_00_odBoxOk 3
      ⟨137, 138, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_10 :
    sms1_00_odBoxOk 3
      ⟨138, 139, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_11 :
    sms1_00_odBoxOk 3
      ⟨139, 140, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_12 :
    sms1_00_odBoxOk 3
      ⟨280, 281, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_13 :
    sms1_00_odBoxOk 3
      ⟨281, 282, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_14 :
    sms1_00_odBoxOk 3
      ⟨282, 283, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_15 :
    sms1_00_odBoxOk 3
      ⟨283, 284, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_16 :
    sms1_00_odBoxOk 3
      ⟨284, 285, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_17 :
    sms1_00_odBoxOk 3
      ⟨285, 286, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_18 :
    sms1_00_odBoxOk 3
      ⟨286, 287, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_19 :
    sms1_00_odBoxOk 3
      ⟨287, 288, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_20 :
    sms1_00_odBoxOk 3
      ⟨288, 289, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_21 :
    sms1_00_odBoxOk 3
      ⟨289, 290, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_22 :
    sms1_00_odBoxOk 3
      ⟨290, 291, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_23 :
    sms1_00_odBoxOk 3
      ⟨291, 292, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_24 :
    sms1_00_odBoxOk 3
      ⟨292, 293, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_25 :
    sms1_00_odBoxOk 3
      ⟨293, 294, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_26 :
    sms1_00_odBoxOk 3
      ⟨294, 295, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_27 :
    sms1_00_odBoxOk 3
      ⟨295, 296, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_28 :
    sms1_00_odBoxOk 3
      ⟨296, 297, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_29 :
    sms1_00_odBoxOk 3
      ⟨297, 298, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_30 :
    sms1_00_odBoxOk 3
      ⟨298, 299, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_31 :
    sms1_00_odBoxOk 3
      ⟨299, 300, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_32 :
    sms1_00_odBoxOk 3
      ⟨300, 301, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_33 :
    sms1_00_odBoxOk 3
      ⟨301, 302, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_34 :
    sms1_00_odBoxOk 3
      ⟨302, 303, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_35 :
    sms1_00_odBoxOk 3
      ⟨303, 304, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_36 :
    sms1_00_odBoxOk 3
      ⟨304, 305, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_37 :
    sms1_00_odBoxOk 3
      ⟨305, 306, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_38 :
    sms1_00_odBoxOk 3
      ⟨306, 307, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_39 :
    sms1_00_odBoxOk 3
      ⟨307, 308, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_40 :
    sms1_00_odBoxOk 3
      ⟨308, 309, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_41 :
    sms1_00_odBoxOk 3
      ⟨309, 310, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_42 :
    sms1_00_odBoxOk 3
      ⟨310, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_43 :
    sms1_00_odBoxOk 3
      ⟨311, 312, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_44 :
    sms1_00_odBoxOk 3
      ⟨312, 313, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_45 :
    sms1_00_odBoxOk 3
      ⟨313, 314, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_46 :
    sms1_00_odBoxOk 3
      ⟨314, 315, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_47 :
    sms1_00_odBoxOk 3
      ⟨315, 316, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_48 :
    sms1_00_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_49 :
    sms1_00_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_50 :
    sms1_00_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_51 :
    sms1_00_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_52 :
    sms1_00_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_53 :
    sms1_00_odBoxOk 3
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_54 :
    sms1_00_odBoxOk 3
      ⟨322, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_55 :
    sms1_00_odBoxOk 3
      ⟨323, 324, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_56 :
    sms1_00_odBoxOk 3
      ⟨324, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_57 :
    sms1_00_odBoxOk 3
      ⟨325, 327, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_58 :
    sms1_00_odBoxOk 3
      ⟨327, 329, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_59 :
    sms1_00_odBoxOk 3
      ⟨329, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_60 :
    sms1_00_odBoxOk 3
      ⟨331, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_61 :
    sms1_00_odBoxOk 3
      ⟨333, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_62 :
    sms1_00_odBoxOk 3
      ⟨335, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_63 :
    sms1_00_odBoxOk 3
      ⟨337, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_64 :
    sms1_00_odBoxOk 3
      ⟨339, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_65 :
    sms1_00_odBoxOk 3
      ⟨341, 343, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_66 :
    sms1_00_odBoxOk 3
      ⟨343, 345, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_67 :
    sms1_00_odBoxOk 3
      ⟨345, 347, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_68 :
    sms1_00_odBoxOk 3
      ⟨347, 351, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_69 :
    sms1_00_odBoxOk 3
      ⟨351, 355, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_70 :
    sms1_00_odBoxOk 3
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_71 :
    sms1_00_odBoxOk 3
      ⟨359, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_72 :
    sms1_00_odBoxOk 3
      ⟨363, 367, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_73 :
    sms1_00_odBoxOk 3
      ⟨367, 371, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_74 :
    sms1_00_odBoxOk 3
      ⟨371, 375, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_75 :
    sms1_00_odBoxOk 3
      ⟨375, 379, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_76 :
    sms1_00_odBoxOk 3
      ⟨379, 383, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_77 :
    sms1_00_odBoxOk 3
      ⟨383, 391, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_78 :
    sms1_00_odBoxOk 3
      ⟨391, 399, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_79 :
    sms1_00_odBoxOk 3
      ⟨399, 407, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_80 :
    sms1_00_odBoxOk 3
      ⟨407, 415, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_81 :
    sms1_00_odBoxOk 3
      ⟨415, 423, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_82 :
    sms1_00_odBoxOk 3
      ⟨423, 431, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_83 :
    sms1_00_odBoxOk 3
      ⟨431, 439, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_84 :
    sms1_00_odBoxOk 3
      ⟨439, 447, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_85 :
    sms1_00_odBoxOk 3
      ⟨447, 455, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_86 :
    sms1_00_odBoxOk 3
      ⟨455, 463, 64, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_87 :
    sms1_00_odBoxOk 3
      ⟨463, 479, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_88 :
    sms1_00_odBoxOk 3
      ⟨479, 495, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_89 :
    sms1_00_odBoxOk 3
      ⟨495, 511, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_90 :
    sms1_00_odBoxOk 3
      ⟨511, 527, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_91 :
    sms1_00_odBoxOk 3
      ⟨527, 543, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_92 :
    sms1_00_odBoxOk 3
      ⟨543, 559, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_93 :
    sms1_00_odBoxOk 3
      ⟨559, 575, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_94 :
    sms1_00_odBoxOk 3
      ⟨575, 591, 64, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_95 :
    sms1_00_odBoxOk 3
      ⟨591, 607, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_96 :
    sms1_00_odBoxOk 3
      ⟨607, 623, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_97 :
    sms1_00_odBoxOk 3
      ⟨623, 639, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_98 :
    sms1_00_odBoxOk 3
      ⟨639, 655, 64, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_99 :
    sms1_00_odBoxOk 3
      ⟨655, 671, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_100 :
    sms1_00_odBoxOk 3
      ⟨671, 703, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_101 :
    sms1_00_odBoxOk 3
      ⟨703, 735, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_102 :
    sms1_00_odBoxOk 3
      ⟨735, 767, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_103 :
    sms1_00_odBoxOk 3
      ⟨767, 799, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_104 :
    sms1_00_odBoxOk 3
      ⟨799, 831, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_105 :
    sms1_00_odBoxOk 3
      ⟨831, 863, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_106 :
    sms1_00_odBoxOk 3
      ⟨863, 895, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_107 :
    sms1_00_odBoxOk 3
      ⟨895, 927, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_108 :
    sms1_00_odBoxOk 3
      ⟨927, 959, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_109 :
    sms1_00_odBoxOk 3
      ⟨959, 991, 64, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_110 :
    sms1_00_odBoxOk 3
      ⟨991, 1023, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_111 :
    sms1_00_odBoxOk 3
      ⟨1023, 1055, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_112 :
    sms1_00_odBoxOk 3
      ⟨1055, 1087, 64, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_113 :
    sms1_00_odBoxOk 3
      ⟨1087, 1119, 64, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_114 :
    sms1_00_odBoxOk 3
      ⟨1119, 1151, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_115 :
    sms1_00_odBoxOk 3
      ⟨1151, 1215, 64, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_116 :
    sms1_00_odBoxOk 3
      ⟨1215, 1279, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_117 :
    sms1_00_odBoxOk 3
      ⟨1279, 1343, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_118 :
    sms1_00_odBoxOk 3
      ⟨1343, 1407, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_119 :
    sms1_00_odBoxOk 3
      ⟨1407, 1471, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_120 :
    sms1_00_odBoxOk 3
      ⟨1471, 1535, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_121 :
    sms1_00_odBoxOk 3
      ⟨1535, 1599, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_122 :
    sms1_00_odBoxOk 3
      ⟨1599, 1663, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_123 :
    sms1_00_odBoxOk 3
      ⟨1663, 1727, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_124 :
    sms1_00_odBoxOk 3
      ⟨1727, 1791, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_125 :
    sms1_00_odBoxOk 3
      ⟨1791, 1855, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_126 :
    sms1_00_odBoxOk 3
      ⟨1855, 1919, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_127 :
    sms1_00_odBoxOk 3
      ⟨1919, 1983, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_128 :
    sms1_00_odBoxOk 3
      ⟨1983, 2111, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_129 :
    sms1_00_odBoxOk 3
      ⟨2111, 2239, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_130 :
    sms1_00_odBoxOk 3
      ⟨2239, 2367, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_131 :
    sms1_00_odBoxOk 3
      ⟨2367, 2495, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_132 :
    sms1_00_odBoxOk 3
      ⟨2495, 2623, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_133 :
    sms1_00_odBoxOk 3
      ⟨2623, 2751, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_134 :
    sms1_00_odBoxOk 3
      ⟨2751, 2879, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_135 :
    sms1_00_odBoxOk 3
      ⟨2879, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 3
      48 1
      331 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 3
      48 1
      4 1 (sms1_00_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_59 <|
  hr
private theorem sms1_00_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 3
      48 1
      1471 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 3
      48 1
      331 64 (sms1_00_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_119 <|
  hr
private theorem sms1_00_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 3
      48 1
      1471 64 sms1_00_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od3_135 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem sms1_00_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 3
      48 1
      4 1 sms1_00_od3_boxes = true :=
  sms1_00_od3_ok_s0 <|
  sms1_00_od3_ok_s1 <|
  sms1_00_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
