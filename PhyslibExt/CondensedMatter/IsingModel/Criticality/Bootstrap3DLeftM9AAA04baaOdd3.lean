/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA04baaCore

/-!
# Mixed Odd Chunk 3 for `[0.5165,0.51675]x[1.36,1.360781]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9aaa_04baa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_04baa_od3_0 :
    m9aaa_04baa_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_1 :
    m9aaa_04baa_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_2 :
    m9aaa_04baa_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_3 :
    m9aaa_04baa_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_4 :
    m9aaa_04baa_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_5 :
    m9aaa_04baa_odBoxOk 3
      ⟨133, 134, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_6 :
    m9aaa_04baa_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_7 :
    m9aaa_04baa_odBoxOk 3
      ⟨270, 271, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_8 :
    m9aaa_04baa_odBoxOk 3
      ⟨271, 272, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_9 :
    m9aaa_04baa_odBoxOk 3
      ⟨272, 273, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_10 :
    m9aaa_04baa_odBoxOk 3
      ⟨273, 274, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_11 :
    m9aaa_04baa_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_12 :
    m9aaa_04baa_odBoxOk 3
      ⟨275, 276, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_13 :
    m9aaa_04baa_odBoxOk 3
      ⟨276, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_14 :
    m9aaa_04baa_odBoxOk 3
      ⟨277, 278, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_15 :
    m9aaa_04baa_odBoxOk 3
      ⟨278, 279, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_16 :
    m9aaa_04baa_odBoxOk 3
      ⟨279, 280, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_17 :
    m9aaa_04baa_odBoxOk 3
      ⟨280, 281, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_18 :
    m9aaa_04baa_odBoxOk 3
      ⟨281, 282, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_19 :
    m9aaa_04baa_odBoxOk 3
      ⟨564, 565, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_20 :
    m9aaa_04baa_odBoxOk 3
      ⟨565, 566, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_21 :
    m9aaa_04baa_odBoxOk 3
      ⟨566, 567, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_22 :
    m9aaa_04baa_odBoxOk 3
      ⟨567, 568, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_23 :
    m9aaa_04baa_odBoxOk 3
      ⟨568, 569, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_24 :
    m9aaa_04baa_odBoxOk 3
      ⟨569, 571, 128, 44, 18, 4, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_25 :
    m9aaa_04baa_odBoxOk 3
      ⟨571, 573, 128, 44, 18, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_26 :
    m9aaa_04baa_odBoxOk 3
      ⟨573, 575, 128, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_27 :
    m9aaa_04baa_odBoxOk 3
      ⟨575, 577, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_28 :
    m9aaa_04baa_odBoxOk 3
      ⟨577, 578, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_29 :
    m9aaa_04baa_odBoxOk 3
      ⟨578, 579, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_30 :
    m9aaa_04baa_odBoxOk 3
      ⟨579, 580, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_31 :
    m9aaa_04baa_odBoxOk 3
      ⟨580, 581, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_32 :
    m9aaa_04baa_odBoxOk 3
      ⟨581, 582, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_33 :
    m9aaa_04baa_odBoxOk 3
      ⟨582, 583, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_34 :
    m9aaa_04baa_odBoxOk 3
      ⟨583, 584, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_35 :
    m9aaa_04baa_odBoxOk 3
      ⟨292, 293, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_36 :
    m9aaa_04baa_odBoxOk 3
      ⟨293, 294, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_37 :
    m9aaa_04baa_odBoxOk 3
      ⟨294, 295, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_38 :
    m9aaa_04baa_odBoxOk 3
      ⟨295, 296, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_39 :
    m9aaa_04baa_odBoxOk 3
      ⟨296, 297, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_40 :
    m9aaa_04baa_odBoxOk 3
      ⟨297, 298, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_41 :
    m9aaa_04baa_odBoxOk 3
      ⟨298, 299, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_42 :
    m9aaa_04baa_odBoxOk 3
      ⟨299, 300, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_43 :
    m9aaa_04baa_odBoxOk 3
      ⟨300, 301, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_44 :
    m9aaa_04baa_odBoxOk 3
      ⟨301, 302, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_45 :
    m9aaa_04baa_odBoxOk 3
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_46 :
    m9aaa_04baa_odBoxOk 3
      ⟨303, 304, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_47 :
    m9aaa_04baa_odBoxOk 3
      ⟨304, 305, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_48 :
    m9aaa_04baa_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_49 :
    m9aaa_04baa_odBoxOk 3
      ⟨306, 307, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_50 :
    m9aaa_04baa_odBoxOk 3
      ⟨307, 308, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_51 :
    m9aaa_04baa_odBoxOk 3
      ⟨308, 309, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_52 :
    m9aaa_04baa_odBoxOk 3
      ⟨309, 310, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_53 :
    m9aaa_04baa_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_54 :
    m9aaa_04baa_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_55 :
    m9aaa_04baa_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_56 :
    m9aaa_04baa_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_57 :
    m9aaa_04baa_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_58 :
    m9aaa_04baa_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_59 :
    m9aaa_04baa_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_60 :
    m9aaa_04baa_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_61 :
    m9aaa_04baa_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_62 :
    m9aaa_04baa_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_63 :
    m9aaa_04baa_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_64 :
    m9aaa_04baa_odBoxOk 3
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_65 :
    m9aaa_04baa_odBoxOk 3
      ⟨322, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_66 :
    m9aaa_04baa_odBoxOk 3
      ⟨323, 324, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_67 :
    m9aaa_04baa_odBoxOk 3
      ⟨324, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_68 :
    m9aaa_04baa_odBoxOk 3
      ⟨325, 327, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_69 :
    m9aaa_04baa_odBoxOk 3
      ⟨327, 329, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_70 :
    m9aaa_04baa_odBoxOk 3
      ⟨329, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_71 :
    m9aaa_04baa_odBoxOk 3
      ⟨331, 333, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_72 :
    m9aaa_04baa_odBoxOk 3
      ⟨333, 335, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_73 :
    m9aaa_04baa_odBoxOk 3
      ⟨335, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_74 :
    m9aaa_04baa_odBoxOk 3
      ⟨337, 339, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_75 :
    m9aaa_04baa_odBoxOk 3
      ⟨339, 341, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_76 :
    m9aaa_04baa_odBoxOk 3
      ⟨341, 343, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_77 :
    m9aaa_04baa_odBoxOk 3
      ⟨343, 345, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_78 :
    m9aaa_04baa_odBoxOk 3
      ⟨345, 347, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_79 :
    m9aaa_04baa_odBoxOk 3
      ⟨347, 351, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_80 :
    m9aaa_04baa_odBoxOk 3
      ⟨351, 355, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_81 :
    m9aaa_04baa_odBoxOk 3
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_82 :
    m9aaa_04baa_odBoxOk 3
      ⟨359, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_83 :
    m9aaa_04baa_odBoxOk 3
      ⟨363, 367, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_84 :
    m9aaa_04baa_odBoxOk 3
      ⟨367, 371, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_85 :
    m9aaa_04baa_odBoxOk 3
      ⟨371, 375, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_86 :
    m9aaa_04baa_odBoxOk 3
      ⟨375, 379, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_87 :
    m9aaa_04baa_odBoxOk 3
      ⟨379, 383, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_88 :
    m9aaa_04baa_odBoxOk 3
      ⟨383, 391, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_89 :
    m9aaa_04baa_odBoxOk 3
      ⟨391, 399, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_90 :
    m9aaa_04baa_odBoxOk 3
      ⟨399, 407, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_91 :
    m9aaa_04baa_odBoxOk 3
      ⟨407, 415, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_92 :
    m9aaa_04baa_odBoxOk 3
      ⟨415, 423, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_93 :
    m9aaa_04baa_odBoxOk 3
      ⟨423, 431, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_94 :
    m9aaa_04baa_odBoxOk 3
      ⟨431, 439, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_95 :
    m9aaa_04baa_odBoxOk 3
      ⟨439, 447, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_96 :
    m9aaa_04baa_odBoxOk 3
      ⟨447, 455, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_97 :
    m9aaa_04baa_odBoxOk 3
      ⟨455, 463, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_98 :
    m9aaa_04baa_odBoxOk 3
      ⟨463, 479, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_99 :
    m9aaa_04baa_odBoxOk 3
      ⟨479, 495, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_100 :
    m9aaa_04baa_odBoxOk 3
      ⟨495, 511, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_101 :
    m9aaa_04baa_odBoxOk 3
      ⟨511, 527, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_102 :
    m9aaa_04baa_odBoxOk 3
      ⟨527, 543, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_103 :
    m9aaa_04baa_odBoxOk 3
      ⟨543, 559, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_104 :
    m9aaa_04baa_odBoxOk 3
      ⟨559, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_105 :
    m9aaa_04baa_odBoxOk 3
      ⟨575, 591, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_106 :
    m9aaa_04baa_odBoxOk 3
      ⟨591, 607, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_107 :
    m9aaa_04baa_odBoxOk 3
      ⟨607, 623, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_108 :
    m9aaa_04baa_odBoxOk 3
      ⟨623, 639, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_109 :
    m9aaa_04baa_odBoxOk 3
      ⟨639, 655, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_110 :
    m9aaa_04baa_odBoxOk 3
      ⟨655, 671, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_111 :
    m9aaa_04baa_odBoxOk 3
      ⟨671, 687, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_112 :
    m9aaa_04baa_odBoxOk 3
      ⟨687, 703, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_113 :
    m9aaa_04baa_odBoxOk 3
      ⟨703, 719, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_114 :
    m9aaa_04baa_odBoxOk 3
      ⟨719, 735, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_115 :
    m9aaa_04baa_odBoxOk 3
      ⟨735, 751, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_116 :
    m9aaa_04baa_odBoxOk 3
      ⟨751, 767, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_117 :
    m9aaa_04baa_odBoxOk 3
      ⟨767, 783, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_118 :
    m9aaa_04baa_odBoxOk 3
      ⟨783, 799, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_119 :
    m9aaa_04baa_odBoxOk 3
      ⟨799, 815, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_120 :
    m9aaa_04baa_odBoxOk 3
      ⟨815, 847, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_121 :
    m9aaa_04baa_odBoxOk 3
      ⟨847, 879, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_122 :
    m9aaa_04baa_odBoxOk 3
      ⟨879, 911, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_123 :
    m9aaa_04baa_odBoxOk 3
      ⟨911, 943, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_124 :
    m9aaa_04baa_odBoxOk 3
      ⟨943, 975, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_125 :
    m9aaa_04baa_odBoxOk 3
      ⟨975, 1007, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_126 :
    m9aaa_04baa_odBoxOk 3
      ⟨1007, 1039, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_127 :
    m9aaa_04baa_odBoxOk 3
      ⟨1039, 1071, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_128 :
    m9aaa_04baa_odBoxOk 3
      ⟨1071, 1103, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_129 :
    m9aaa_04baa_odBoxOk 3
      ⟨1103, 1135, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_130 :
    m9aaa_04baa_odBoxOk 3
      ⟨1135, 1167, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_131 :
    m9aaa_04baa_odBoxOk 3
      ⟨1167, 1231, 64, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_132 :
    m9aaa_04baa_odBoxOk 3
      ⟨1231, 1295, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_133 :
    m9aaa_04baa_odBoxOk 3
      ⟨1295, 1359, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_134 :
    m9aaa_04baa_odBoxOk 3
      ⟨1359, 1423, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_135 :
    m9aaa_04baa_odBoxOk 3
      ⟨1423, 1487, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_136 :
    m9aaa_04baa_odBoxOk 3
      ⟨1487, 1551, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_137 :
    m9aaa_04baa_odBoxOk 3
      ⟨1551, 1615, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_138 :
    m9aaa_04baa_odBoxOk 3
      ⟨1615, 1679, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_139 :
    m9aaa_04baa_odBoxOk 3
      ⟨1679, 1807, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_140 :
    m9aaa_04baa_odBoxOk 3
      ⟨1807, 1935, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_141 :
    m9aaa_04baa_odBoxOk 3
      ⟨1935, 2063, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_142 :
    m9aaa_04baa_odBoxOk 3
      ⟨2063, 2191, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_143 :
    m9aaa_04baa_odBoxOk 3
      ⟨2191, 2319, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_144 :
    m9aaa_04baa_odBoxOk 3
      ⟨2319, 2447, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_145 :
    m9aaa_04baa_odBoxOk 3
      ⟨2447, 2575, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_146 :
    m9aaa_04baa_odBoxOk 3
      ⟨2575, 2831, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_147 :
    m9aaa_04baa_odBoxOk 3
      ⟨2831, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04baa_pPos m9aaa_04baa_pNeg m9aaa_04baa_pPosCol m9aaa_04baa_pNegCol
      16528 16536 43520 43545 32000 3
      48 1
      317 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04baa_pPos m9aaa_04baa_pNeg m9aaa_04baa_pPosCol m9aaa_04baa_pNegCol
      16528 16536 43520 43545 32000 3
      48 1
      4 1 (m9aaa_04baa_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_59 <|
  hr
private theorem m9aaa_04baa_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04baa_pPos m9aaa_04baa_pNeg m9aaa_04baa_pPosCol m9aaa_04baa_pNegCol
      16528 16536 43520 43545 32000 3
      48 1
      815 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04baa_pPos m9aaa_04baa_pNeg m9aaa_04baa_pPosCol m9aaa_04baa_pNegCol
      16528 16536 43520 43545 32000 3
      48 1
      317 64 (m9aaa_04baa_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_119 <|
  hr
private theorem m9aaa_04baa_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04baa_pPos m9aaa_04baa_pNeg m9aaa_04baa_pPosCol m9aaa_04baa_pNegCol
      16528 16536 43520 43545 32000 3
      48 1
      815 64 m9aaa_04baa_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od3_147 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aaa_04baa_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04baa_pPos m9aaa_04baa_pNeg m9aaa_04baa_pPosCol m9aaa_04baa_pNegCol
      16528 16536 43520 43545 32000 3
      48 1
      4 1 m9aaa_04baa_od3_boxes = true :=
  m9aaa_04baa_od3_ok_s0 <|
  m9aaa_04baa_od3_ok_s1 <|
  m9aaa_04baa_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
