/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17bbbbbCore

/-!
# Mixed Odd Chunk 3 for `[0.514625,0.515]x[1.334375,1.335]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m7ba_17bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_17bbbbb_od3_0 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨64, 65, 16, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_1 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨65, 66, 16, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_2 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨66, 67, 16, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_3 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨67, 68, 16, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_4 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨136, 137, 32, 44, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_5 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨137, 138, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_6 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨138, 139, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_7 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨139, 140, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_8 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨140, 141, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_9 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨141, 142, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_10 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨142, 143, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_11 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨143, 144, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_12 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨144, 145, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_13 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨145, 146, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_14 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨146, 147, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_15 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨147, 148, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_16 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨148, 149, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_17 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨149, 150, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_18 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨150, 151, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_19 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨151, 152, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_20 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨152, 153, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_21 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨153, 154, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_22 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨308, 309, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_23 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨309, 310, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_24 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨310, 311, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_25 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_26 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_27 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_28 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨314, 315, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_29 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨315, 316, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_30 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨316, 317, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_31 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨317, 318, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_32 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨318, 319, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_33 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨319, 320, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_34 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨320, 321, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_35 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨321, 322, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_36 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨322, 323, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_37 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨323, 324, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_38 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨324, 325, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_39 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨325, 326, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_40 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨326, 327, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_41 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨327, 329, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_42 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨329, 331, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_43 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨331, 333, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_44 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨333, 335, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_45 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨335, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_46 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨337, 339, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_47 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨339, 341, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_48 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨341, 343, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_49 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨343, 347, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_50 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨347, 351, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_51 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨351, 355, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_52 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨355, 359, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_53 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨359, 363, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_54 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨363, 367, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_55 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨367, 371, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_56 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨371, 375, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_57 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨375, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_58 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨383, 391, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_59 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨391, 399, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_60 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨399, 407, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_61 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨407, 415, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_62 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨415, 423, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_63 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨423, 431, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_64 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨431, 439, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_65 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨439, 447, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_66 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨447, 455, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_67 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨455, 471, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_68 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨471, 487, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_69 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨487, 503, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_70 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨503, 519, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_71 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨519, 535, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_72 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨535, 551, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_73 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨551, 567, 64, 40, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_74 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨567, 583, 64, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_75 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨583, 599, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_76 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨599, 615, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_77 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨615, 631, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_78 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨631, 647, 64, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_79 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨647, 663, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_80 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨663, 679, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_81 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨679, 695, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_82 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨695, 711, 64, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_83 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨711, 743, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_84 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨743, 775, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_85 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨775, 807, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_86 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨807, 839, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_87 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨839, 871, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_88 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨871, 903, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_89 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨903, 935, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_90 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨935, 967, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_91 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨967, 999, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_92 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨999, 1031, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_93 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨1031, 1063, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_94 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨1063, 1095, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_95 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨1095, 1127, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_96 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨1127, 1159, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_97 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨1159, 1191, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_98 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨1191, 1223, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_99 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨1223, 1287, 64, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_100 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨1287, 1351, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_101 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨1351, 1415, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_102 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨1415, 1479, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_103 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨1479, 1543, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_104 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨1543, 1607, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_105 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨1607, 1671, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_106 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨1671, 1735, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_107 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨1735, 1799, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_108 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨1799, 1863, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_109 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨1863, 1927, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_110 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨1927, 1991, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_111 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨1991, 2055, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_112 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨2055, 2183, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_113 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨2183, 2311, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_114 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨2311, 2439, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_115 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨2439, 2567, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_116 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨2567, 2695, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_117 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨2695, 2823, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_118 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨5646, 5895, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_119 :
    m7ba_17bbbbb_odBoxOk 3
      ⟨5895, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbbb_pPos m7ba_17bbbbb_pNeg m7ba_17bbbbb_pPosCol m7ba_17bbbbb_pNegCol
      4117 4120 10675 10680 8000 3
      48 1
      399 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbbb_pPos m7ba_17bbbbb_pNeg m7ba_17bbbbb_pPosCol m7ba_17bbbbb_pNegCol
      4117 4120 10675 10680 8000 3
      48 1
      4 1 (m7ba_17bbbbb_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_59 <|
  hr
private theorem m7ba_17bbbbb_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbbb_pPos m7ba_17bbbbb_pNeg m7ba_17bbbbb_pPosCol m7ba_17bbbbb_pNegCol
      4117 4120 10675 10680 8000 3
      48 1
      399 64 m7ba_17bbbbb_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od3_119 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_17bbbbb_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbbb_pPos m7ba_17bbbbb_pNeg m7ba_17bbbbb_pPosCol m7ba_17bbbbb_pNegCol
      4117 4120 10675 10680 8000 3
      48 1
      4 1 m7ba_17bbbbb_od3_boxes = true :=
  m7ba_17bbbbb_od3_ok_s0 <|
  m7ba_17bbbbb_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
