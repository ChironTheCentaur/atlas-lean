/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL00Core

/-!
# Mixed Odd Chunk 5 for `[0.5177,0.51805]x[1.3965,1.39675]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `b6sl_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sl_00_od5_0 :
    b6sl_00_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_1 :
    b6sl_00_odBoxOk 5
      ⟨97, 98, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_2 :
    b6sl_00_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_3 :
    b6sl_00_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_4 :
    b6sl_00_odBoxOk 5
      ⟨198, 199, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_5 :
    b6sl_00_odBoxOk 5
      ⟨199, 200, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_6 :
    b6sl_00_odBoxOk 5
      ⟨400, 401, 64, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_7 :
    b6sl_00_odBoxOk 5
      ⟨401, 402, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_8 :
    b6sl_00_odBoxOk 5
      ⟨402, 403, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_9 :
    b6sl_00_odBoxOk 5
      ⟨403, 404, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_10 :
    b6sl_00_odBoxOk 5
      ⟨404, 405, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_11 :
    b6sl_00_odBoxOk 5
      ⟨405, 406, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_12 :
    b6sl_00_odBoxOk 5
      ⟨406, 407, 64, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_13 :
    b6sl_00_odBoxOk 5
      ⟨407, 408, 64, 42, 15, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_14 :
    b6sl_00_odBoxOk 5
      ⟨408, 409, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_15 :
    b6sl_00_odBoxOk 5
      ⟨409, 410, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_16 :
    b6sl_00_odBoxOk 5
      ⟨410, 411, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_17 :
    b6sl_00_odBoxOk 5
      ⟨411, 412, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_18 :
    b6sl_00_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_19 :
    b6sl_00_odBoxOk 5
      ⟨413, 414, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_20 :
    b6sl_00_odBoxOk 5
      ⟨414, 415, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_21 :
    b6sl_00_odBoxOk 5
      ⟨415, 416, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_22 :
    b6sl_00_odBoxOk 5
      ⟨416, 417, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_23 :
    b6sl_00_odBoxOk 5
      ⟨417, 418, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_24 :
    b6sl_00_odBoxOk 5
      ⟨418, 419, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_25 :
    b6sl_00_odBoxOk 5
      ⟨419, 420, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_26 :
    b6sl_00_odBoxOk 5
      ⟨420, 421, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_27 :
    b6sl_00_odBoxOk 5
      ⟨421, 422, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_28 :
    b6sl_00_odBoxOk 5
      ⟨422, 423, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_29 :
    b6sl_00_odBoxOk 5
      ⟨423, 424, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_30 :
    b6sl_00_odBoxOk 5
      ⟨424, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_31 :
    b6sl_00_odBoxOk 5
      ⟨425, 426, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_32 :
    b6sl_00_odBoxOk 5
      ⟨426, 427, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_33 :
    b6sl_00_odBoxOk 5
      ⟨427, 428, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_34 :
    b6sl_00_odBoxOk 5
      ⟨428, 429, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_35 :
    b6sl_00_odBoxOk 5
      ⟨429, 430, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_36 :
    b6sl_00_odBoxOk 5
      ⟨430, 431, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_37 :
    b6sl_00_odBoxOk 5
      ⟨431, 432, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_38 :
    b6sl_00_odBoxOk 5
      ⟨432, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_39 :
    b6sl_00_odBoxOk 5
      ⟨433, 434, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_40 :
    b6sl_00_odBoxOk 5
      ⟨434, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_41 :
    b6sl_00_odBoxOk 5
      ⟨435, 436, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_42 :
    b6sl_00_odBoxOk 5
      ⟨436, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_43 :
    b6sl_00_odBoxOk 5
      ⟨437, 438, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_44 :
    b6sl_00_odBoxOk 5
      ⟨438, 439, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_45 :
    b6sl_00_odBoxOk 5
      ⟨439, 440, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_46 :
    b6sl_00_odBoxOk 5
      ⟨440, 441, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_47 :
    b6sl_00_odBoxOk 5
      ⟨441, 442, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_48 :
    b6sl_00_odBoxOk 5
      ⟨442, 443, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_49 :
    b6sl_00_odBoxOk 5
      ⟨443, 444, 64, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_50 :
    b6sl_00_odBoxOk 5
      ⟨888, 889, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_51 :
    b6sl_00_odBoxOk 5
      ⟨889, 890, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_52 :
    b6sl_00_odBoxOk 5
      ⟨890, 891, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_53 :
    b6sl_00_odBoxOk 5
      ⟨891, 892, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_54 :
    b6sl_00_odBoxOk 5
      ⟨892, 893, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_55 :
    b6sl_00_odBoxOk 5
      ⟨893, 894, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_56 :
    b6sl_00_odBoxOk 5
      ⟨894, 895, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_57 :
    b6sl_00_odBoxOk 5
      ⟨895, 897, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_58 :
    b6sl_00_odBoxOk 5
      ⟨897, 899, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_59 :
    b6sl_00_odBoxOk 5
      ⟨899, 901, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_60 :
    b6sl_00_odBoxOk 5
      ⟨901, 903, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_61 :
    b6sl_00_odBoxOk 5
      ⟨903, 905, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_62 :
    b6sl_00_odBoxOk 5
      ⟨905, 907, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_63 :
    b6sl_00_odBoxOk 5
      ⟨907, 909, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_64 :
    b6sl_00_odBoxOk 5
      ⟨909, 911, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_65 :
    b6sl_00_odBoxOk 5
      ⟨911, 915, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_66 :
    b6sl_00_odBoxOk 5
      ⟨915, 919, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_67 :
    b6sl_00_odBoxOk 5
      ⟨919, 923, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_68 :
    b6sl_00_odBoxOk 5
      ⟨923, 927, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_69 :
    b6sl_00_odBoxOk 5
      ⟨927, 931, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_70 :
    b6sl_00_odBoxOk 5
      ⟨931, 935, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_71 :
    b6sl_00_odBoxOk 5
      ⟨935, 939, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_72 :
    b6sl_00_odBoxOk 5
      ⟨939, 943, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_73 :
    b6sl_00_odBoxOk 5
      ⟨943, 951, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_74 :
    b6sl_00_odBoxOk 5
      ⟨951, 959, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_75 :
    b6sl_00_odBoxOk 5
      ⟨959, 967, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_76 :
    b6sl_00_odBoxOk 5
      ⟨967, 975, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_77 :
    b6sl_00_odBoxOk 5
      ⟨975, 983, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_78 :
    b6sl_00_odBoxOk 5
      ⟨983, 991, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_79 :
    b6sl_00_odBoxOk 5
      ⟨991, 999, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_80 :
    b6sl_00_odBoxOk 5
      ⟨999, 1007, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_81 :
    b6sl_00_odBoxOk 5
      ⟨1007, 1023, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_82 :
    b6sl_00_odBoxOk 5
      ⟨1023, 1039, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_83 :
    b6sl_00_odBoxOk 5
      ⟨1039, 1055, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_84 :
    b6sl_00_odBoxOk 5
      ⟨1055, 1071, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_85 :
    b6sl_00_odBoxOk 5
      ⟨1071, 1087, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_86 :
    b6sl_00_odBoxOk 5
      ⟨1087, 1103, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_87 :
    b6sl_00_odBoxOk 5
      ⟨1103, 1119, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_88 :
    b6sl_00_odBoxOk 5
      ⟨1119, 1135, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_89 :
    b6sl_00_odBoxOk 5
      ⟨1135, 1151, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_90 :
    b6sl_00_odBoxOk 5
      ⟨1151, 1167, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_91 :
    b6sl_00_odBoxOk 5
      ⟨1167, 1199, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_92 :
    b6sl_00_odBoxOk 5
      ⟨1199, 1231, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_93 :
    b6sl_00_odBoxOk 5
      ⟨1231, 1263, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_94 :
    b6sl_00_odBoxOk 5
      ⟨1263, 1295, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_95 :
    b6sl_00_odBoxOk 5
      ⟨1295, 1327, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_96 :
    b6sl_00_odBoxOk 5
      ⟨1327, 1359, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_97 :
    b6sl_00_odBoxOk 5
      ⟨1359, 1391, 128, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_98 :
    b6sl_00_odBoxOk 5
      ⟨1391, 1423, 128, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_99 :
    b6sl_00_odBoxOk 5
      ⟨1423, 1455, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_100 :
    b6sl_00_odBoxOk 5
      ⟨1455, 1487, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_101 :
    b6sl_00_odBoxOk 5
      ⟨1487, 1519, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_102 :
    b6sl_00_odBoxOk 5
      ⟨1519, 1551, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_103 :
    b6sl_00_odBoxOk 5
      ⟨1551, 1583, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_104 :
    b6sl_00_odBoxOk 5
      ⟨1583, 1615, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_105 :
    b6sl_00_odBoxOk 5
      ⟨1615, 1647, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_106 :
    b6sl_00_odBoxOk 5
      ⟨1647, 1679, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_107 :
    b6sl_00_odBoxOk 5
      ⟨1679, 1711, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_108 :
    b6sl_00_odBoxOk 5
      ⟨1711, 1775, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_109 :
    b6sl_00_odBoxOk 5
      ⟨1775, 1839, 128, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_110 :
    b6sl_00_odBoxOk 5
      ⟨1839, 1903, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_111 :
    b6sl_00_odBoxOk 5
      ⟨1903, 1967, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_112 :
    b6sl_00_odBoxOk 5
      ⟨1967, 2031, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_113 :
    b6sl_00_odBoxOk 5
      ⟨2031, 2095, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_114 :
    b6sl_00_odBoxOk 5
      ⟨2095, 2159, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_115 :
    b6sl_00_odBoxOk 5
      ⟨2159, 2223, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_116 :
    b6sl_00_odBoxOk 5
      ⟨2223, 2287, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_117 :
    b6sl_00_odBoxOk 5
      ⟨2287, 2351, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_118 :
    b6sl_00_odBoxOk 5
      ⟨2351, 2415, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_119 :
    b6sl_00_odBoxOk 5
      ⟨2415, 2479, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_120 :
    b6sl_00_odBoxOk 5
      ⟨2479, 2543, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_121 :
    b6sl_00_odBoxOk 5
      ⟨2543, 2607, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_122 :
    b6sl_00_odBoxOk 5
      ⟨2607, 2671, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_123 :
    b6sl_00_odBoxOk 5
      ⟨2671, 2799, 128, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_124 :
    b6sl_00_odBoxOk 5
      ⟨2799, 2927, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_125 :
    b6sl_00_odBoxOk 5
      ⟨2927, 3055, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_126 :
    b6sl_00_odBoxOk 5
      ⟨3055, 3183, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_127 :
    b6sl_00_odBoxOk 5
      ⟨3183, 3311, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_128 :
    b6sl_00_odBoxOk 5
      ⟨3311, 3439, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_129 :
    b6sl_00_odBoxOk 5
      ⟨3439, 3567, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_130 :
    b6sl_00_odBoxOk 5
      ⟨3567, 3695, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_131 :
    b6sl_00_odBoxOk 5
      ⟨3695, 3823, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_132 :
    b6sl_00_odBoxOk 5
      ⟨3823, 3951, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_133 :
    b6sl_00_odBoxOk 5
      ⟨3951, 4079, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_134 :
    b6sl_00_odBoxOk 5
      ⟨4079, 4335, 128, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_135 :
    b6sl_00_odBoxOk 5
      ⟨4335, 4591, 128, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_136 :
    b6sl_00_odBoxOk 5
      ⟨4591, 4847, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_137 :
    b6sl_00_odBoxOk 5
      ⟨4847, 5103, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_138 :
    b6sl_00_odBoxOk 5
      ⟨5103, 5359, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_139 :
    b6sl_00_odBoxOk 5
      ⟨5359, 5615, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_140 :
    b6sl_00_odBoxOk 5
      ⟨5615, 5871, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_141 :
    b6sl_00_odBoxOk 5
      ⟨5871, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_00_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_00_pPos b6sl_00_pNeg b6sl_00_pPosCol b6sl_00_pNegCol
      10354 10361 27930 27935 20000 5
      48 1
      901 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_00_pPos b6sl_00_pNeg b6sl_00_pPosCol b6sl_00_pNegCol
      10354 10361 27930 27935 20000 5
      48 1
      6 1 (b6sl_00_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_59 <|
  hr
private theorem b6sl_00_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_00_pPos b6sl_00_pNeg b6sl_00_pPosCol b6sl_00_pNegCol
      10354 10361 27930 27935 20000 5
      48 1
      2479 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_00_pPos b6sl_00_pNeg b6sl_00_pPosCol b6sl_00_pNegCol
      10354 10361 27930 27935 20000 5
      48 1
      901 128 (b6sl_00_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_119 <|
  hr
private theorem b6sl_00_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_00_pPos b6sl_00_pNeg b6sl_00_pPosCol b6sl_00_pNegCol
      10354 10361 27930 27935 20000 5
      48 1
      2479 128 b6sl_00_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_00_od5_141 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sl_00_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_00_pPos b6sl_00_pNeg b6sl_00_pPosCol b6sl_00_pNegCol
      10354 10361 27930 27935 20000 5
      48 1
      6 1 b6sl_00_od5_boxes = true :=
  b6sl_00_od5_ok_s0 <|
  b6sl_00_od5_ok_s1 <|
  b6sl_00_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
