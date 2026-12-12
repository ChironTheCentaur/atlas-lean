/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17bbbbbCore

/-!
# Mixed Odd Chunk 5 for `[0.514625,0.515]x[1.334375,1.335]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `m7ba_17bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_17bbbbb_od5_0 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨96, 97, 16, 42, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_1 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨97, 98, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_2 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_3 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨99, 100, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_4 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨100, 101, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_5 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨101, 102, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_6 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨102, 103, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_7 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨206, 207, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_8 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨207, 208, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_9 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨208, 209, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_10 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨209, 210, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_11 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨210, 211, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_12 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨211, 212, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_13 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨212, 213, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_14 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨213, 214, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_15 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨214, 215, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_16 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨215, 216, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_17 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨216, 217, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_18 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨217, 218, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_19 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨218, 219, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_20 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨219, 220, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_21 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨220, 221, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_22 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨221, 222, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_23 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨222, 223, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_24 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨223, 224, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_25 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨224, 225, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_26 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨450, 451, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_27 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨451, 452, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_28 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨452, 453, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_29 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨453, 454, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_30 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨454, 455, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_31 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨455, 456, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_32 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨456, 457, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_33 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨457, 458, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_34 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨458, 459, 64, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_35 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨918, 919, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_36 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨919, 920, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_37 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨920, 921, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_38 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨921, 922, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_39 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨922, 923, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_40 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨923, 924, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_41 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨924, 925, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_42 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨925, 927, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_43 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨927, 929, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_44 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨929, 931, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_45 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨931, 933, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_46 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨933, 935, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_47 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨935, 937, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_48 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨937, 939, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_49 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨939, 943, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_50 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨943, 947, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_51 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨947, 951, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_52 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨951, 955, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_53 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨955, 959, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_54 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨959, 963, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_55 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨963, 967, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_56 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨967, 975, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_57 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨975, 983, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_58 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨983, 991, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_59 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨991, 999, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_60 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨999, 1007, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_61 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1007, 1015, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_62 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1015, 1023, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_63 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1023, 1031, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_64 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1031, 1039, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_65 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1039, 1055, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_66 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1055, 1071, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_67 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1071, 1087, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_68 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1087, 1103, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_69 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1103, 1119, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_70 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1119, 1135, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_71 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1135, 1151, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_72 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1151, 1167, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_73 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1167, 1183, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_74 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1183, 1199, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_75 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1199, 1215, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_76 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1215, 1247, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_77 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1247, 1279, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_78 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1279, 1311, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_79 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1311, 1343, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_80 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1343, 1375, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_81 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1375, 1407, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_82 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1407, 1439, 128, 38, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_83 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1439, 1471, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_84 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1471, 1503, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_85 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1503, 1535, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_86 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1535, 1567, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_87 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1567, 1599, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_88 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1599, 1631, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_89 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1631, 1663, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_90 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1663, 1727, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_91 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1727, 1791, 128, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_92 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1791, 1855, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_93 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1855, 1919, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_94 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1919, 1983, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_95 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨1983, 2047, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_96 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨2047, 2111, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_97 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨2111, 2175, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_98 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨2175, 2239, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_99 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨2239, 2303, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_100 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨2303, 2367, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_101 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨2367, 2431, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_102 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨2431, 2495, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_103 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨2495, 2623, 128, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_104 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨2623, 2751, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_105 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨2751, 2879, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_106 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨2879, 3007, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_107 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨3007, 3135, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_108 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨3135, 3263, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_109 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨3263, 3391, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_110 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨3391, 3519, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_111 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨3519, 3647, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_112 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨3647, 3775, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_113 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨3775, 3903, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_114 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨3903, 4031, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_115 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨4031, 4287, 128, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_116 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨4287, 4543, 128, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_117 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨4543, 4799, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_118 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨4799, 5055, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_119 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨5055, 5311, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_120 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨5311, 5567, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_121 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨5567, 5823, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_122 :
    m7ba_17bbbbb_odBoxOk 5
      ⟨5823, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbbb_od5_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbbb_pPos m7ba_17bbbbb_pNeg m7ba_17bbbbb_pPosCol m7ba_17bbbbb_pNegCol
      4117 4120 10675 10680 8000 5
      48 1
      999 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbbb_pPos m7ba_17bbbbb_pNeg m7ba_17bbbbb_pPosCol m7ba_17bbbbb_pNegCol
      4117 4120 10675 10680 8000 5
      48 1
      6 1 (m7ba_17bbbbb_od5_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_59 <|
  hr
private theorem m7ba_17bbbbb_od5_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbbb_pPos m7ba_17bbbbb_pNeg m7ba_17bbbbb_pPosCol m7ba_17bbbbb_pNegCol
      4117 4120 10675 10680 8000 5
      48 1
      5311 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbbb_pPos m7ba_17bbbbb_pNeg m7ba_17bbbbb_pPosCol m7ba_17bbbbb_pNegCol
      4117 4120 10675 10680 8000 5
      48 1
      999 128 (m7ba_17bbbbb_od5_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_119 <|
  hr
private theorem m7ba_17bbbbb_od5_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbbb_pPos m7ba_17bbbbb_pNeg m7ba_17bbbbb_pPosCol m7ba_17bbbbb_pNegCol
      4117 4120 10675 10680 8000 5
      48 1
      5311 128 m7ba_17bbbbb_od5_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbbb_od5_122 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_17bbbbb_od5_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbbb_pPos m7ba_17bbbbb_pNeg m7ba_17bbbbb_pPosCol m7ba_17bbbbb_pNegCol
      4117 4120 10675 10680 8000 5
      48 1
      6 1 m7ba_17bbbbb_od5_boxes = true :=
  m7ba_17bbbbb_od5_ok_s0 <|
  m7ba_17bbbbb_od5_ok_s1 <|
  m7ba_17bbbbb_od5_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
