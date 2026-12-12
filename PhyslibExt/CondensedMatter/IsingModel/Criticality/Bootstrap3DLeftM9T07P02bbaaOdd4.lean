/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P02bbaaCore

/-!
# Mixed Odd Chunk 4 for `[0.51675,0.516875]x[1.3965,1.39675]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t07p_02bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_02bbaa_od4_0 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_1 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_2 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨41, 42, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_3 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨42, 43, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_4 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_5 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_6 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨88, 89, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_7 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨89, 90, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_8 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨90, 91, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_9 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨91, 92, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_10 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_11 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_12 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_13 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_14 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_15 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_16 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_17 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_18 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_19 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_20 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_21 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_22 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_23 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_24 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨779, 780, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_25 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨780, 781, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_26 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨781, 782, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_27 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨782, 783, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_28 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨783, 784, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_29 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨784, 785, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_30 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_31 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_32 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨787, 789, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_33 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨789, 791, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_34 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨791, 793, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_35 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨793, 795, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_36 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨795, 799, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_37 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨799, 803, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_38 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨803, 807, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_39 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨807, 811, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_40 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨811, 815, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_41 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨815, 819, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_42 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨819, 827, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_43 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨827, 835, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_44 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨835, 843, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_45 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨843, 851, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_46 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨851, 859, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_47 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨859, 867, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_48 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨867, 875, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_49 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨875, 883, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_50 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨883, 891, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_51 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨891, 907, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_52 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨907, 923, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_53 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨923, 939, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_54 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨939, 955, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_55 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨955, 971, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_56 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨971, 987, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_57 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨987, 1003, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_58 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1003, 1019, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_59 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1019, 1035, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_60 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1035, 1051, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_61 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1051, 1067, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_62 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1067, 1083, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_63 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1083, 1099, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_64 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1099, 1115, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_65 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1115, 1131, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_66 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1131, 1147, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_67 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1147, 1163, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_68 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1163, 1179, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_69 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1179, 1195, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_70 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1195, 1211, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_71 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1211, 1227, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_72 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1227, 1243, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_73 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1243, 1251, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_74 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1251, 1259, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_75 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1259, 1267, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_76 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1267, 1275, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_77 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1275, 1283, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_78 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1283, 1291, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_79 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1291, 1299, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_80 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1299, 1307, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_81 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1307, 1315, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_82 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1315, 1323, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_83 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1323, 1331, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_84 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1331, 1339, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_85 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1339, 1343, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_86 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1343, 1347, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_87 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1347, 1351, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_88 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1351, 1355, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_89 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1355, 1359, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_90 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1359, 1363, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_91 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1363, 1367, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_92 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1367, 1371, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_93 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1371, 1375, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_94 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1375, 1379, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_95 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1379, 1383, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_96 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1383, 1387, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_97 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1387, 1391, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_98 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1391, 1395, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_99 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1395, 1403, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_100 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1403, 1411, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_101 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1411, 1419, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_102 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1419, 1427, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_103 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1427, 1435, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_104 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1435, 1443, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_105 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1443, 1451, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_106 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1451, 1459, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_107 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1459, 1467, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_108 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1467, 1483, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_109 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1483, 1499, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_110 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1499, 1515, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_111 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1515, 1531, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_112 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1531, 1547, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_113 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1547, 1563, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_114 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1563, 1579, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_115 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1579, 1595, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_116 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1595, 1611, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_117 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1611, 1627, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_118 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1627, 1659, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_119 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1659, 1691, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_120 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1691, 1723, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_121 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1723, 1755, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_122 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1755, 1787, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_123 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1787, 1819, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_124 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1819, 1851, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_125 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1851, 1883, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_126 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1883, 1915, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_127 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1915, 1947, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_128 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1947, 1979, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_129 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨1979, 2043, 128, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_130 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨2043, 2107, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_131 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨2107, 2171, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_132 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨2171, 2235, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_133 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨2235, 2299, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_134 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨2299, 2363, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_135 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨2363, 2427, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_136 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨2427, 2491, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_137 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨2491, 2555, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_138 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨2555, 2619, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_139 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨2619, 2683, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_140 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨2683, 2747, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_141 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨2747, 2811, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_142 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨2811, 2939, 128, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_143 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨2939, 3067, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_144 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨3067, 3195, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_145 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨3195, 3323, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_146 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨3323, 3451, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_147 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨3451, 3579, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_148 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨3579, 3707, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_149 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨3707, 3835, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_150 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨3835, 3963, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_151 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨3963, 4091, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_152 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨4091, 4219, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_153 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨4219, 4347, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_154 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨4347, 4475, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_155 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨4475, 4603, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_156 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨4603, 4859, 128, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_157 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨4859, 5115, 128, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_158 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨5115, 5371, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_159 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨5371, 5627, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_160 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨5627, 5883, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_161 :
    m9t07p_02bbaa_odBoxOk 4
      ⟨5883, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02bbaa_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaa_pPos m9t07p_02bbaa_pNeg m9t07p_02bbaa_pPosCol m9t07p_02bbaa_pNegCol
      4134 4135 11172 11174 8000 4
      48 1
      1035 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaa_pPos m9t07p_02bbaa_pNeg m9t07p_02bbaa_pPosCol m9t07p_02bbaa_pNegCol
      4134 4135 11172 11174 8000 4
      48 1
      5 1 (m9t07p_02bbaa_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_59 <|
  hr
private theorem m9t07p_02bbaa_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaa_pPos m9t07p_02bbaa_pNeg m9t07p_02bbaa_pPosCol m9t07p_02bbaa_pNegCol
      4134 4135 11172 11174 8000 4
      48 1
      1691 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaa_pPos m9t07p_02bbaa_pNeg m9t07p_02bbaa_pPosCol m9t07p_02bbaa_pNegCol
      4134 4135 11172 11174 8000 4
      48 1
      1035 128 (m9t07p_02bbaa_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_119 <|
  hr
private theorem m9t07p_02bbaa_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaa_pPos m9t07p_02bbaa_pNeg m9t07p_02bbaa_pPosCol m9t07p_02bbaa_pNegCol
      4134 4135 11172 11174 8000 4
      48 1
      1691 128 m9t07p_02bbaa_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02bbaa_od4_161 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07p_02bbaa_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02bbaa_pPos m9t07p_02bbaa_pNeg m9t07p_02bbaa_pPosCol m9t07p_02bbaa_pNegCol
      4134 4135 11172 11174 8000 4
      48 1
      5 1 m9t07p_02bbaa_od4_boxes = true :=
  m9t07p_02bbaa_od4_ok_s0 <|
  m9t07p_02bbaa_od4_ok_s1 <|
  m9t07p_02bbaa_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
