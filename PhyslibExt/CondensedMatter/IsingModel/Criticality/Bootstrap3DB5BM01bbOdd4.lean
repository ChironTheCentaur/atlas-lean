/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BM01bbCore

/-!
# Mixed Odd Chunk 4 for `[0.51805,0.5184]x[1.38775,1.38825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b5bm_01bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bm_01bb_od4_0 :
    b5bm_01bb_odBoxOk 4
      ⟨80, 81, 16, 43, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_1 :
    b5bm_01bb_odBoxOk 4
      ⟨81, 82, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_2 :
    b5bm_01bb_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_3 :
    b5bm_01bb_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_4 :
    b5bm_01bb_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_5 :
    b5bm_01bb_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_6 :
    b5bm_01bb_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_7 :
    b5bm_01bb_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_8 :
    b5bm_01bb_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_9 :
    b5bm_01bb_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_10 :
    b5bm_01bb_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_11 :
    b5bm_01bb_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_12 :
    b5bm_01bb_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_13 :
    b5bm_01bb_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_14 :
    b5bm_01bb_odBoxOk 4
      ⟨187, 188, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_15 :
    b5bm_01bb_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_16 :
    b5bm_01bb_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_17 :
    b5bm_01bb_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_18 :
    b5bm_01bb_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_19 :
    b5bm_01bb_odBoxOk 4
      ⟨192, 193, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_20 :
    b5bm_01bb_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_21 :
    b5bm_01bb_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_22 :
    b5bm_01bb_odBoxOk 4
      ⟨388, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_23 :
    b5bm_01bb_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_24 :
    b5bm_01bb_odBoxOk 4
      ⟨780, 781, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_25 :
    b5bm_01bb_odBoxOk 4
      ⟨781, 782, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_26 :
    b5bm_01bb_odBoxOk 4
      ⟨782, 783, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_27 :
    b5bm_01bb_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_28 :
    b5bm_01bb_odBoxOk 4
      ⟨784, 785, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_29 :
    b5bm_01bb_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_30 :
    b5bm_01bb_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_31 :
    b5bm_01bb_odBoxOk 4
      ⟨787, 788, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_32 :
    b5bm_01bb_odBoxOk 4
      ⟨788, 789, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_33 :
    b5bm_01bb_odBoxOk 4
      ⟨789, 791, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_34 :
    b5bm_01bb_odBoxOk 4
      ⟨791, 793, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_35 :
    b5bm_01bb_odBoxOk 4
      ⟨793, 795, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_36 :
    b5bm_01bb_odBoxOk 4
      ⟨795, 797, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_37 :
    b5bm_01bb_odBoxOk 4
      ⟨797, 799, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_38 :
    b5bm_01bb_odBoxOk 4
      ⟨799, 803, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_39 :
    b5bm_01bb_odBoxOk 4
      ⟨803, 807, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_40 :
    b5bm_01bb_odBoxOk 4
      ⟨807, 811, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_41 :
    b5bm_01bb_odBoxOk 4
      ⟨811, 815, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_42 :
    b5bm_01bb_odBoxOk 4
      ⟨815, 819, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_43 :
    b5bm_01bb_odBoxOk 4
      ⟨819, 823, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_44 :
    b5bm_01bb_odBoxOk 4
      ⟨823, 827, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_45 :
    b5bm_01bb_odBoxOk 4
      ⟨827, 835, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_46 :
    b5bm_01bb_odBoxOk 4
      ⟨835, 843, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_47 :
    b5bm_01bb_odBoxOk 4
      ⟨843, 851, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_48 :
    b5bm_01bb_odBoxOk 4
      ⟨851, 859, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_49 :
    b5bm_01bb_odBoxOk 4
      ⟨859, 867, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_50 :
    b5bm_01bb_odBoxOk 4
      ⟨867, 875, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_51 :
    b5bm_01bb_odBoxOk 4
      ⟨875, 883, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_52 :
    b5bm_01bb_odBoxOk 4
      ⟨883, 891, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_53 :
    b5bm_01bb_odBoxOk 4
      ⟨891, 899, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_54 :
    b5bm_01bb_odBoxOk 4
      ⟨899, 907, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_55 :
    b5bm_01bb_odBoxOk 4
      ⟨907, 915, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_56 :
    b5bm_01bb_odBoxOk 4
      ⟨915, 923, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_57 :
    b5bm_01bb_odBoxOk 4
      ⟨923, 931, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_58 :
    b5bm_01bb_odBoxOk 4
      ⟨931, 939, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_59 :
    b5bm_01bb_odBoxOk 4
      ⟨939, 955, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_60 :
    b5bm_01bb_odBoxOk 4
      ⟨955, 971, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_61 :
    b5bm_01bb_odBoxOk 4
      ⟨971, 987, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_62 :
    b5bm_01bb_odBoxOk 4
      ⟨987, 1003, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_63 :
    b5bm_01bb_odBoxOk 4
      ⟨1003, 1019, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_64 :
    b5bm_01bb_odBoxOk 4
      ⟨1019, 1035, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_65 :
    b5bm_01bb_odBoxOk 4
      ⟨1035, 1051, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_66 :
    b5bm_01bb_odBoxOk 4
      ⟨1051, 1067, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_67 :
    b5bm_01bb_odBoxOk 4
      ⟨1067, 1083, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_68 :
    b5bm_01bb_odBoxOk 4
      ⟨1083, 1099, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_69 :
    b5bm_01bb_odBoxOk 4
      ⟨1099, 1115, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_70 :
    b5bm_01bb_odBoxOk 4
      ⟨1115, 1131, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_71 :
    b5bm_01bb_odBoxOk 4
      ⟨1131, 1147, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_72 :
    b5bm_01bb_odBoxOk 4
      ⟨1147, 1163, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_73 :
    b5bm_01bb_odBoxOk 4
      ⟨1163, 1179, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_74 :
    b5bm_01bb_odBoxOk 4
      ⟨1179, 1195, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_75 :
    b5bm_01bb_odBoxOk 4
      ⟨1195, 1211, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_76 :
    b5bm_01bb_odBoxOk 4
      ⟨1211, 1227, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_77 :
    b5bm_01bb_odBoxOk 4
      ⟨1227, 1235, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_78 :
    b5bm_01bb_odBoxOk 4
      ⟨1235, 1243, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_79 :
    b5bm_01bb_odBoxOk 4
      ⟨1243, 1251, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_80 :
    b5bm_01bb_odBoxOk 4
      ⟨1251, 1259, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_81 :
    b5bm_01bb_odBoxOk 4
      ⟨1259, 1267, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_82 :
    b5bm_01bb_odBoxOk 4
      ⟨1267, 1275, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_83 :
    b5bm_01bb_odBoxOk 4
      ⟨1275, 1283, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_84 :
    b5bm_01bb_odBoxOk 4
      ⟨1283, 1291, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_85 :
    b5bm_01bb_odBoxOk 4
      ⟨1291, 1299, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_86 :
    b5bm_01bb_odBoxOk 4
      ⟨1299, 1307, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_87 :
    b5bm_01bb_odBoxOk 4
      ⟨1307, 1315, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_88 :
    b5bm_01bb_odBoxOk 4
      ⟨1315, 1323, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_89 :
    b5bm_01bb_odBoxOk 4
      ⟨1323, 1331, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_90 :
    b5bm_01bb_odBoxOk 4
      ⟨1331, 1339, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_91 :
    b5bm_01bb_odBoxOk 4
      ⟨1339, 1347, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_92 :
    b5bm_01bb_odBoxOk 4
      ⟨1347, 1355, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_93 :
    b5bm_01bb_odBoxOk 4
      ⟨1355, 1363, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_94 :
    b5bm_01bb_odBoxOk 4
      ⟨1363, 1371, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_95 :
    b5bm_01bb_odBoxOk 4
      ⟨1371, 1379, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_96 :
    b5bm_01bb_odBoxOk 4
      ⟨1379, 1387, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_97 :
    b5bm_01bb_odBoxOk 4
      ⟨1387, 1395, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_98 :
    b5bm_01bb_odBoxOk 4
      ⟨1395, 1403, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_99 :
    b5bm_01bb_odBoxOk 4
      ⟨1403, 1411, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_100 :
    b5bm_01bb_odBoxOk 4
      ⟨1411, 1419, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_101 :
    b5bm_01bb_odBoxOk 4
      ⟨1419, 1427, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_102 :
    b5bm_01bb_odBoxOk 4
      ⟨1427, 1435, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_103 :
    b5bm_01bb_odBoxOk 4
      ⟨1435, 1443, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_104 :
    b5bm_01bb_odBoxOk 4
      ⟨1443, 1451, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_105 :
    b5bm_01bb_odBoxOk 4
      ⟨1451, 1459, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_106 :
    b5bm_01bb_odBoxOk 4
      ⟨1459, 1467, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_107 :
    b5bm_01bb_odBoxOk 4
      ⟨1467, 1475, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_108 :
    b5bm_01bb_odBoxOk 4
      ⟨1475, 1483, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_109 :
    b5bm_01bb_odBoxOk 4
      ⟨1483, 1491, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_110 :
    b5bm_01bb_odBoxOk 4
      ⟨1491, 1499, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_111 :
    b5bm_01bb_odBoxOk 4
      ⟨1499, 1507, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_112 :
    b5bm_01bb_odBoxOk 4
      ⟨1507, 1515, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_113 :
    b5bm_01bb_odBoxOk 4
      ⟨1515, 1523, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_114 :
    b5bm_01bb_odBoxOk 4
      ⟨1523, 1531, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_115 :
    b5bm_01bb_odBoxOk 4
      ⟨1531, 1539, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_116 :
    b5bm_01bb_odBoxOk 4
      ⟨1539, 1555, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_117 :
    b5bm_01bb_odBoxOk 4
      ⟨1555, 1571, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_118 :
    b5bm_01bb_odBoxOk 4
      ⟨1571, 1587, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_119 :
    b5bm_01bb_odBoxOk 4
      ⟨1587, 1603, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_120 :
    b5bm_01bb_odBoxOk 4
      ⟨1603, 1619, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_121 :
    b5bm_01bb_odBoxOk 4
      ⟨1619, 1635, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_122 :
    b5bm_01bb_odBoxOk 4
      ⟨1635, 1651, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_123 :
    b5bm_01bb_odBoxOk 4
      ⟨1651, 1667, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_124 :
    b5bm_01bb_odBoxOk 4
      ⟨1667, 1683, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_125 :
    b5bm_01bb_odBoxOk 4
      ⟨1683, 1699, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_126 :
    b5bm_01bb_odBoxOk 4
      ⟨1699, 1715, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_127 :
    b5bm_01bb_odBoxOk 4
      ⟨1715, 1731, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_128 :
    b5bm_01bb_odBoxOk 4
      ⟨1731, 1747, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_129 :
    b5bm_01bb_odBoxOk 4
      ⟨1747, 1763, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_130 :
    b5bm_01bb_odBoxOk 4
      ⟨1763, 1779, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_131 :
    b5bm_01bb_odBoxOk 4
      ⟨1779, 1811, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_132 :
    b5bm_01bb_odBoxOk 4
      ⟨1811, 1843, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_133 :
    b5bm_01bb_odBoxOk 4
      ⟨1843, 1875, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_134 :
    b5bm_01bb_odBoxOk 4
      ⟨1875, 1907, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_135 :
    b5bm_01bb_odBoxOk 4
      ⟨1907, 1939, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_136 :
    b5bm_01bb_odBoxOk 4
      ⟨1939, 1971, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_137 :
    b5bm_01bb_odBoxOk 4
      ⟨1971, 2003, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_138 :
    b5bm_01bb_odBoxOk 4
      ⟨2003, 2035, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_139 :
    b5bm_01bb_odBoxOk 4
      ⟨2035, 2067, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_140 :
    b5bm_01bb_odBoxOk 4
      ⟨2067, 2099, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_141 :
    b5bm_01bb_odBoxOk 4
      ⟨2099, 2131, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_142 :
    b5bm_01bb_odBoxOk 4
      ⟨2131, 2163, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_143 :
    b5bm_01bb_odBoxOk 4
      ⟨2163, 2195, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_144 :
    b5bm_01bb_odBoxOk 4
      ⟨2195, 2227, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_145 :
    b5bm_01bb_odBoxOk 4
      ⟨2227, 2259, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_146 :
    b5bm_01bb_odBoxOk 4
      ⟨2259, 2291, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_147 :
    b5bm_01bb_odBoxOk 4
      ⟨2291, 2355, 128, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_148 :
    b5bm_01bb_odBoxOk 4
      ⟨2355, 2419, 128, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_149 :
    b5bm_01bb_odBoxOk 4
      ⟨2419, 2483, 128, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_150 :
    b5bm_01bb_odBoxOk 4
      ⟨2483, 2547, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_151 :
    b5bm_01bb_odBoxOk 4
      ⟨2547, 2611, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_152 :
    b5bm_01bb_odBoxOk 4
      ⟨2611, 2675, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_153 :
    b5bm_01bb_odBoxOk 4
      ⟨2675, 2739, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_154 :
    b5bm_01bb_odBoxOk 4
      ⟨2739, 2803, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_155 :
    b5bm_01bb_odBoxOk 4
      ⟨2803, 2867, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_156 :
    b5bm_01bb_odBoxOk 4
      ⟨2867, 2931, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_157 :
    b5bm_01bb_odBoxOk 4
      ⟨2931, 2995, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_158 :
    b5bm_01bb_odBoxOk 4
      ⟨2995, 3059, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_159 :
    b5bm_01bb_odBoxOk 4
      ⟨3059, 3123, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_160 :
    b5bm_01bb_odBoxOk 4
      ⟨3123, 3187, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_161 :
    b5bm_01bb_odBoxOk 4
      ⟨3187, 3251, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_162 :
    b5bm_01bb_odBoxOk 4
      ⟨3251, 3315, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_163 :
    b5bm_01bb_odBoxOk 4
      ⟨3315, 3379, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_164 :
    b5bm_01bb_odBoxOk 4
      ⟨3379, 3507, 128, 22, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_165 :
    b5bm_01bb_odBoxOk 4
      ⟨3507, 3635, 128, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_166 :
    b5bm_01bb_odBoxOk 4
      ⟨3635, 3763, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_167 :
    b5bm_01bb_odBoxOk 4
      ⟨3763, 3891, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_168 :
    b5bm_01bb_odBoxOk 4
      ⟨3891, 4019, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_169 :
    b5bm_01bb_odBoxOk 4
      ⟨4019, 4147, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_170 :
    b5bm_01bb_odBoxOk 4
      ⟨4147, 4275, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_171 :
    b5bm_01bb_odBoxOk 4
      ⟨4275, 4403, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_172 :
    b5bm_01bb_odBoxOk 4
      ⟨4403, 4531, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_173 :
    b5bm_01bb_odBoxOk 4
      ⟨4531, 4659, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_174 :
    b5bm_01bb_odBoxOk 4
      ⟨4659, 4787, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_175 :
    b5bm_01bb_odBoxOk 4
      ⟨4787, 4915, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_176 :
    b5bm_01bb_odBoxOk 4
      ⟨4915, 5043, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_177 :
    b5bm_01bb_odBoxOk 4
      ⟨5043, 5171, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_178 :
    b5bm_01bb_odBoxOk 4
      ⟨5171, 5299, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_179 :
    b5bm_01bb_odBoxOk 4
      ⟨5299, 5427, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_180 :
    b5bm_01bb_odBoxOk 4
      ⟨5427, 5555, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_181 :
    b5bm_01bb_odBoxOk 4
      ⟨5555, 5683, 128, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_182 :
    b5bm_01bb_odBoxOk 4
      ⟨5683, 5939, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_183 :
    b5bm_01bb_odBoxOk 4
      ⟨5939, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 4
      48 1
      955 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 4
      48 1
      5 1 (b5bm_01bb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_59 <|
  hr
private theorem b5bm_01bb_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 4
      48 1
      1603 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 4
      48 1
      955 128 (b5bm_01bb_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_119 <|
  hr
private theorem b5bm_01bb_od4_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 4
      48 1
      5427 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 4
      48 1
      1603 128 (b5bm_01bb_od4_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_179 <|
  hr
private theorem b5bm_01bb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 4
      48 1
      5427 128 b5bm_01bb_od4_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od4_183 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bm_01bb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 4
      48 1
      5 1 b5bm_01bb_od4_boxes = true :=
  b5bm_01bb_od4_ok_s0 <|
  b5bm_01bb_od4_ok_s1 <|
  b5bm_01bb_od4_ok_s2 <|
  b5bm_01bb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
