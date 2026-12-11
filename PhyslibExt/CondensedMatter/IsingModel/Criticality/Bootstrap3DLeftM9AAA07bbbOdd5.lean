/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA07bbbCore

/-!
# Mixed Odd Chunk 5 for `[0.51675,0.517]x[1.365469,1.36625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m9aaa_07bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_07bbb_od5_0 :
    m9aaa_07bbb_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_1 :
    m9aaa_07bbb_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_2 :
    m9aaa_07bbb_odBoxOk 5
      ⟨98, 99, 16, 42, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_3 :
    m9aaa_07bbb_odBoxOk 5
      ⟨198, 199, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_4 :
    m9aaa_07bbb_odBoxOk 5
      ⟨199, 200, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_5 :
    m9aaa_07bbb_odBoxOk 5
      ⟨200, 201, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_6 :
    m9aaa_07bbb_odBoxOk 5
      ⟨201, 202, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_7 :
    m9aaa_07bbb_odBoxOk 5
      ⟨404, 405, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_8 :
    m9aaa_07bbb_odBoxOk 5
      ⟨405, 406, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_9 :
    m9aaa_07bbb_odBoxOk 5
      ⟨406, 407, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_10 :
    m9aaa_07bbb_odBoxOk 5
      ⟨407, 408, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_11 :
    m9aaa_07bbb_odBoxOk 5
      ⟨408, 409, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_12 :
    m9aaa_07bbb_odBoxOk 5
      ⟨409, 410, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_13 :
    m9aaa_07bbb_odBoxOk 5
      ⟨410, 411, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_14 :
    m9aaa_07bbb_odBoxOk 5
      ⟨411, 412, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_15 :
    m9aaa_07bbb_odBoxOk 5
      ⟨412, 413, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_16 :
    m9aaa_07bbb_odBoxOk 5
      ⟨413, 415, 64, 42, 15, 4, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_17 :
    m9aaa_07bbb_odBoxOk 5
      ⟨415, 417, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_18 :
    m9aaa_07bbb_odBoxOk 5
      ⟨417, 418, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_19 :
    m9aaa_07bbb_odBoxOk 5
      ⟨418, 419, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_20 :
    m9aaa_07bbb_odBoxOk 5
      ⟨419, 421, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_21 :
    m9aaa_07bbb_odBoxOk 5
      ⟨421, 423, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_22 :
    m9aaa_07bbb_odBoxOk 5
      ⟨423, 425, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_23 :
    m9aaa_07bbb_odBoxOk 5
      ⟨425, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_24 :
    m9aaa_07bbb_odBoxOk 5
      ⟨427, 429, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_25 :
    m9aaa_07bbb_odBoxOk 5
      ⟨429, 431, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_26 :
    m9aaa_07bbb_odBoxOk 5
      ⟨431, 433, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_27 :
    m9aaa_07bbb_odBoxOk 5
      ⟨433, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_28 :
    m9aaa_07bbb_odBoxOk 5
      ⟨435, 437, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_29 :
    m9aaa_07bbb_odBoxOk 5
      ⟨437, 439, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_30 :
    m9aaa_07bbb_odBoxOk 5
      ⟨439, 441, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_31 :
    m9aaa_07bbb_odBoxOk 5
      ⟨441, 443, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_32 :
    m9aaa_07bbb_odBoxOk 5
      ⟨443, 445, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_33 :
    m9aaa_07bbb_odBoxOk 5
      ⟨445, 446, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_34 :
    m9aaa_07bbb_odBoxOk 5
      ⟨446, 447, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_35 :
    m9aaa_07bbb_odBoxOk 5
      ⟨447, 448, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_36 :
    m9aaa_07bbb_odBoxOk 5
      ⟨448, 449, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_37 :
    m9aaa_07bbb_odBoxOk 5
      ⟨449, 450, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_38 :
    m9aaa_07bbb_odBoxOk 5
      ⟨450, 451, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_39 :
    m9aaa_07bbb_odBoxOk 5
      ⟨451, 452, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_40 :
    m9aaa_07bbb_odBoxOk 5
      ⟨452, 453, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_41 :
    m9aaa_07bbb_odBoxOk 5
      ⟨453, 454, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_42 :
    m9aaa_07bbb_odBoxOk 5
      ⟨908, 909, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_43 :
    m9aaa_07bbb_odBoxOk 5
      ⟨909, 910, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_44 :
    m9aaa_07bbb_odBoxOk 5
      ⟨910, 911, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_45 :
    m9aaa_07bbb_odBoxOk 5
      ⟨911, 912, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_46 :
    m9aaa_07bbb_odBoxOk 5
      ⟨912, 913, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_47 :
    m9aaa_07bbb_odBoxOk 5
      ⟨913, 914, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_48 :
    m9aaa_07bbb_odBoxOk 5
      ⟨914, 915, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_49 :
    m9aaa_07bbb_odBoxOk 5
      ⟨915, 916, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_50 :
    m9aaa_07bbb_odBoxOk 5
      ⟨916, 917, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_51 :
    m9aaa_07bbb_odBoxOk 5
      ⟨917, 919, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_52 :
    m9aaa_07bbb_odBoxOk 5
      ⟨919, 921, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_53 :
    m9aaa_07bbb_odBoxOk 5
      ⟨921, 923, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_54 :
    m9aaa_07bbb_odBoxOk 5
      ⟨923, 925, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_55 :
    m9aaa_07bbb_odBoxOk 5
      ⟨925, 927, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_56 :
    m9aaa_07bbb_odBoxOk 5
      ⟨927, 929, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_57 :
    m9aaa_07bbb_odBoxOk 5
      ⟨929, 931, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_58 :
    m9aaa_07bbb_odBoxOk 5
      ⟨931, 935, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_59 :
    m9aaa_07bbb_odBoxOk 5
      ⟨935, 939, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_60 :
    m9aaa_07bbb_odBoxOk 5
      ⟨939, 943, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_61 :
    m9aaa_07bbb_odBoxOk 5
      ⟨943, 947, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_62 :
    m9aaa_07bbb_odBoxOk 5
      ⟨947, 951, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_63 :
    m9aaa_07bbb_odBoxOk 5
      ⟨951, 955, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_64 :
    m9aaa_07bbb_odBoxOk 5
      ⟨955, 959, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_65 :
    m9aaa_07bbb_odBoxOk 5
      ⟨959, 967, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_66 :
    m9aaa_07bbb_odBoxOk 5
      ⟨967, 975, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_67 :
    m9aaa_07bbb_odBoxOk 5
      ⟨975, 983, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_68 :
    m9aaa_07bbb_odBoxOk 5
      ⟨983, 991, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_69 :
    m9aaa_07bbb_odBoxOk 5
      ⟨991, 999, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_70 :
    m9aaa_07bbb_odBoxOk 5
      ⟨999, 1007, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_71 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1007, 1015, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_72 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1015, 1023, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_73 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1023, 1039, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_74 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1039, 1055, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_75 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1055, 1071, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_76 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1071, 1087, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_77 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1087, 1103, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_78 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1103, 1119, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_79 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1119, 1135, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_80 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1135, 1151, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_81 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1151, 1167, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_82 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1167, 1199, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_83 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1199, 1231, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_84 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1231, 1263, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_85 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1263, 1295, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_86 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1295, 1327, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_87 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1327, 1359, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_88 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1359, 1391, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_89 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1391, 1423, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_90 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1423, 1455, 128, 37, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_91 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1455, 1487, 128, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_92 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1487, 1519, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_93 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1519, 1551, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_94 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1551, 1583, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_95 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1583, 1615, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_96 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1615, 1647, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_97 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1647, 1711, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_98 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1711, 1775, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_99 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1775, 1839, 128, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_100 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1839, 1903, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_101 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1903, 1967, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_102 :
    m9aaa_07bbb_odBoxOk 5
      ⟨1967, 2031, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_103 :
    m9aaa_07bbb_odBoxOk 5
      ⟨2031, 2095, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_104 :
    m9aaa_07bbb_odBoxOk 5
      ⟨2095, 2159, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_105 :
    m9aaa_07bbb_odBoxOk 5
      ⟨2159, 2223, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_106 :
    m9aaa_07bbb_odBoxOk 5
      ⟨2223, 2287, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_107 :
    m9aaa_07bbb_odBoxOk 5
      ⟨2287, 2351, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_108 :
    m9aaa_07bbb_odBoxOk 5
      ⟨2351, 2479, 128, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_109 :
    m9aaa_07bbb_odBoxOk 5
      ⟨2479, 2607, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_110 :
    m9aaa_07bbb_odBoxOk 5
      ⟨2607, 2735, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_111 :
    m9aaa_07bbb_odBoxOk 5
      ⟨2735, 2863, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_112 :
    m9aaa_07bbb_odBoxOk 5
      ⟨2863, 2991, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_113 :
    m9aaa_07bbb_odBoxOk 5
      ⟨2991, 3119, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_114 :
    m9aaa_07bbb_odBoxOk 5
      ⟨3119, 3247, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_115 :
    m9aaa_07bbb_odBoxOk 5
      ⟨3247, 3375, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_116 :
    m9aaa_07bbb_odBoxOk 5
      ⟨3375, 3631, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_117 :
    m9aaa_07bbb_odBoxOk 5
      ⟨3631, 3887, 128, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_118 :
    m9aaa_07bbb_odBoxOk 5
      ⟨3887, 4143, 128, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_119 :
    m9aaa_07bbb_odBoxOk 5
      ⟨4143, 4399, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_120 :
    m9aaa_07bbb_odBoxOk 5
      ⟨4399, 4655, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_121 :
    m9aaa_07bbb_odBoxOk 5
      ⟨4655, 4911, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_122 :
    m9aaa_07bbb_odBoxOk 5
      ⟨4911, 5167, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_123 :
    m9aaa_07bbb_odBoxOk 5
      ⟨5167, 5679, 128, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_124 :
    m9aaa_07bbb_odBoxOk 5
      ⟨5679, 6144, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 5
      48 1
      939 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 5
      48 1
      6 1 (m9aaa_07bbb_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_59 <|
  hr
private theorem m9aaa_07bbb_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 5
      48 1
      4399 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 5
      48 1
      939 128 (m9aaa_07bbb_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_119 <|
  hr
private theorem m9aaa_07bbb_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 5
      48 1
      4399 128 m9aaa_07bbb_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od5_124 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aaa_07bbb_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 5
      48 1
      6 1 m9aaa_07bbb_od5_boxes = true :=
  m9aaa_07bbb_od5_ok_s0 <|
  m9aaa_07bbb_od5_ok_s1 <|
  m9aaa_07bbb_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
