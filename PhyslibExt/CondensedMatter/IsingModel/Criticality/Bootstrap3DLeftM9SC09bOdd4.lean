/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9SC09bCore

/-!
# Mixed Odd Chunk 4 for `[0.5165,0.517]x[1.3785,1.379]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9sc_09b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sc_09b_od4_0 :
    m9sc_09b_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_1 :
    m9sc_09b_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_2 :
    m9sc_09b_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_3 :
    m9sc_09b_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_4 :
    m9sc_09b_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_5 :
    m9sc_09b_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_6 :
    m9sc_09b_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_7 :
    m9sc_09b_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_8 :
    m9sc_09b_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_9 :
    m9sc_09b_odBoxOk 4
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_10 :
    m9sc_09b_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_11 :
    m9sc_09b_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_12 :
    m9sc_09b_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_13 :
    m9sc_09b_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_14 :
    m9sc_09b_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_15 :
    m9sc_09b_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_16 :
    m9sc_09b_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_17 :
    m9sc_09b_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_18 :
    m9sc_09b_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_19 :
    m9sc_09b_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_20 :
    m9sc_09b_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_21 :
    m9sc_09b_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_22 :
    m9sc_09b_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_23 :
    m9sc_09b_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_24 :
    m9sc_09b_odBoxOk 4
      ⟨388, 389, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_25 :
    m9sc_09b_odBoxOk 4
      ⟨778, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_26 :
    m9sc_09b_odBoxOk 4
      ⟨779, 780, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_27 :
    m9sc_09b_odBoxOk 4
      ⟨1560, 1561, 256, 48, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_28 :
    m9sc_09b_odBoxOk 4
      ⟨1561, 1562, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_29 :
    m9sc_09b_odBoxOk 4
      ⟨1562, 1563, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_30 :
    m9sc_09b_odBoxOk 4
      ⟨1563, 1564, 256, 48, 19, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_31 :
    m9sc_09b_odBoxOk 4
      ⟨3128, 3129, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_32 :
    m9sc_09b_odBoxOk 4
      ⟨3129, 3130, 512, 48, 17, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_33 :
    m9sc_09b_odBoxOk 4
      ⟨3130, 3131, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_34 :
    m9sc_09b_odBoxOk 4
      ⟨3131, 3132, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_35 :
    m9sc_09b_odBoxOk 4
      ⟨1566, 1567, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_36 :
    m9sc_09b_odBoxOk 4
      ⟨1567, 1568, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_37 :
    m9sc_09b_odBoxOk 4
      ⟨784, 785, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_38 :
    m9sc_09b_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_39 :
    m9sc_09b_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_40 :
    m9sc_09b_odBoxOk 4
      ⟨787, 789, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_41 :
    m9sc_09b_odBoxOk 4
      ⟨789, 791, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_42 :
    m9sc_09b_odBoxOk 4
      ⟨791, 793, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_43 :
    m9sc_09b_odBoxOk 4
      ⟨793, 795, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_44 :
    m9sc_09b_odBoxOk 4
      ⟨795, 799, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_45 :
    m9sc_09b_odBoxOk 4
      ⟨799, 803, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_46 :
    m9sc_09b_odBoxOk 4
      ⟨803, 807, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_47 :
    m9sc_09b_odBoxOk 4
      ⟨807, 811, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_48 :
    m9sc_09b_odBoxOk 4
      ⟨811, 815, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_49 :
    m9sc_09b_odBoxOk 4
      ⟨815, 819, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_50 :
    m9sc_09b_odBoxOk 4
      ⟨819, 827, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_51 :
    m9sc_09b_odBoxOk 4
      ⟨827, 835, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_52 :
    m9sc_09b_odBoxOk 4
      ⟨835, 843, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_53 :
    m9sc_09b_odBoxOk 4
      ⟨843, 851, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_54 :
    m9sc_09b_odBoxOk 4
      ⟨851, 859, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_55 :
    m9sc_09b_odBoxOk 4
      ⟨859, 867, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_56 :
    m9sc_09b_odBoxOk 4
      ⟨867, 875, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_57 :
    m9sc_09b_odBoxOk 4
      ⟨875, 883, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_58 :
    m9sc_09b_odBoxOk 4
      ⟨883, 891, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_59 :
    m9sc_09b_odBoxOk 4
      ⟨891, 899, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_60 :
    m9sc_09b_odBoxOk 4
      ⟨899, 907, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_61 :
    m9sc_09b_odBoxOk 4
      ⟨907, 923, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_62 :
    m9sc_09b_odBoxOk 4
      ⟨923, 939, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_63 :
    m9sc_09b_odBoxOk 4
      ⟨939, 955, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_64 :
    m9sc_09b_odBoxOk 4
      ⟨955, 971, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_65 :
    m9sc_09b_odBoxOk 4
      ⟨971, 987, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_66 :
    m9sc_09b_odBoxOk 4
      ⟨987, 1003, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_67 :
    m9sc_09b_odBoxOk 4
      ⟨1003, 1019, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_68 :
    m9sc_09b_odBoxOk 4
      ⟨1019, 1035, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_69 :
    m9sc_09b_odBoxOk 4
      ⟨1035, 1051, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_70 :
    m9sc_09b_odBoxOk 4
      ⟨1051, 1067, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_71 :
    m9sc_09b_odBoxOk 4
      ⟨1067, 1083, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_72 :
    m9sc_09b_odBoxOk 4
      ⟨1083, 1099, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_73 :
    m9sc_09b_odBoxOk 4
      ⟨1099, 1115, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_74 :
    m9sc_09b_odBoxOk 4
      ⟨1115, 1131, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_75 :
    m9sc_09b_odBoxOk 4
      ⟨1131, 1147, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_76 :
    m9sc_09b_odBoxOk 4
      ⟨1147, 1163, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_77 :
    m9sc_09b_odBoxOk 4
      ⟨1163, 1179, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_78 :
    m9sc_09b_odBoxOk 4
      ⟨1179, 1195, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_79 :
    m9sc_09b_odBoxOk 4
      ⟨1195, 1211, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_80 :
    m9sc_09b_odBoxOk 4
      ⟨1211, 1227, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_81 :
    m9sc_09b_odBoxOk 4
      ⟨1227, 1243, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_82 :
    m9sc_09b_odBoxOk 4
      ⟨1243, 1251, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_83 :
    m9sc_09b_odBoxOk 4
      ⟨1251, 1259, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_84 :
    m9sc_09b_odBoxOk 4
      ⟨1259, 1267, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_85 :
    m9sc_09b_odBoxOk 4
      ⟨1267, 1275, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_86 :
    m9sc_09b_odBoxOk 4
      ⟨1275, 1283, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_87 :
    m9sc_09b_odBoxOk 4
      ⟨1283, 1291, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_88 :
    m9sc_09b_odBoxOk 4
      ⟨1291, 1299, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_89 :
    m9sc_09b_odBoxOk 4
      ⟨1299, 1307, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_90 :
    m9sc_09b_odBoxOk 4
      ⟨1307, 1315, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_91 :
    m9sc_09b_odBoxOk 4
      ⟨1315, 1323, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_92 :
    m9sc_09b_odBoxOk 4
      ⟨1323, 1331, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_93 :
    m9sc_09b_odBoxOk 4
      ⟨1331, 1339, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_94 :
    m9sc_09b_odBoxOk 4
      ⟨1339, 1347, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_95 :
    m9sc_09b_odBoxOk 4
      ⟨1347, 1355, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_96 :
    m9sc_09b_odBoxOk 4
      ⟨1355, 1363, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_97 :
    m9sc_09b_odBoxOk 4
      ⟨1363, 1371, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_98 :
    m9sc_09b_odBoxOk 4
      ⟨1371, 1379, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_99 :
    m9sc_09b_odBoxOk 4
      ⟨1379, 1387, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_100 :
    m9sc_09b_odBoxOk 4
      ⟨1387, 1395, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_101 :
    m9sc_09b_odBoxOk 4
      ⟨1395, 1403, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_102 :
    m9sc_09b_odBoxOk 4
      ⟨1403, 1411, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_103 :
    m9sc_09b_odBoxOk 4
      ⟨1411, 1419, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_104 :
    m9sc_09b_odBoxOk 4
      ⟨1419, 1435, 128, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_105 :
    m9sc_09b_odBoxOk 4
      ⟨1435, 1451, 128, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_106 :
    m9sc_09b_odBoxOk 4
      ⟨1451, 1467, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_107 :
    m9sc_09b_odBoxOk 4
      ⟨1467, 1483, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_108 :
    m9sc_09b_odBoxOk 4
      ⟨1483, 1499, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_109 :
    m9sc_09b_odBoxOk 4
      ⟨1499, 1515, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_110 :
    m9sc_09b_odBoxOk 4
      ⟨1515, 1531, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_111 :
    m9sc_09b_odBoxOk 4
      ⟨1531, 1547, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_112 :
    m9sc_09b_odBoxOk 4
      ⟨1547, 1563, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_113 :
    m9sc_09b_odBoxOk 4
      ⟨1563, 1579, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_114 :
    m9sc_09b_odBoxOk 4
      ⟨1579, 1595, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_115 :
    m9sc_09b_odBoxOk 4
      ⟨1595, 1611, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_116 :
    m9sc_09b_odBoxOk 4
      ⟨1611, 1627, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_117 :
    m9sc_09b_odBoxOk 4
      ⟨1627, 1659, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_118 :
    m9sc_09b_odBoxOk 4
      ⟨1659, 1691, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_119 :
    m9sc_09b_odBoxOk 4
      ⟨1691, 1723, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_120 :
    m9sc_09b_odBoxOk 4
      ⟨1723, 1755, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_121 :
    m9sc_09b_odBoxOk 4
      ⟨1755, 1787, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_122 :
    m9sc_09b_odBoxOk 4
      ⟨1787, 1819, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_123 :
    m9sc_09b_odBoxOk 4
      ⟨1819, 1851, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_124 :
    m9sc_09b_odBoxOk 4
      ⟨1851, 1883, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_125 :
    m9sc_09b_odBoxOk 4
      ⟨1883, 1915, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_126 :
    m9sc_09b_odBoxOk 4
      ⟨1915, 1947, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_127 :
    m9sc_09b_odBoxOk 4
      ⟨1947, 1979, 128, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_128 :
    m9sc_09b_odBoxOk 4
      ⟨1979, 2011, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_129 :
    m9sc_09b_odBoxOk 4
      ⟨2011, 2075, 128, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_130 :
    m9sc_09b_odBoxOk 4
      ⟨2075, 2139, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_131 :
    m9sc_09b_odBoxOk 4
      ⟨2139, 2203, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_132 :
    m9sc_09b_odBoxOk 4
      ⟨2203, 2267, 128, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_133 :
    m9sc_09b_odBoxOk 4
      ⟨2267, 2331, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_134 :
    m9sc_09b_odBoxOk 4
      ⟨2331, 2395, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_135 :
    m9sc_09b_odBoxOk 4
      ⟨2395, 2459, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_136 :
    m9sc_09b_odBoxOk 4
      ⟨2459, 2523, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_137 :
    m9sc_09b_odBoxOk 4
      ⟨2523, 2587, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_138 :
    m9sc_09b_odBoxOk 4
      ⟨2587, 2651, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_139 :
    m9sc_09b_odBoxOk 4
      ⟨2651, 2715, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_140 :
    m9sc_09b_odBoxOk 4
      ⟨2715, 2779, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_141 :
    m9sc_09b_odBoxOk 4
      ⟨2779, 2843, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_142 :
    m9sc_09b_odBoxOk 4
      ⟨2843, 2907, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_143 :
    m9sc_09b_odBoxOk 4
      ⟨2907, 3035, 128, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_144 :
    m9sc_09b_odBoxOk 4
      ⟨3035, 3163, 128, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_145 :
    m9sc_09b_odBoxOk 4
      ⟨3163, 3291, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_146 :
    m9sc_09b_odBoxOk 4
      ⟨3291, 3419, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_147 :
    m9sc_09b_odBoxOk 4
      ⟨3419, 3547, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_148 :
    m9sc_09b_odBoxOk 4
      ⟨3547, 3675, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_149 :
    m9sc_09b_odBoxOk 4
      ⟨3675, 3803, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_150 :
    m9sc_09b_odBoxOk 4
      ⟨3803, 3931, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_151 :
    m9sc_09b_odBoxOk 4
      ⟨3931, 4059, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_152 :
    m9sc_09b_odBoxOk 4
      ⟨4059, 4187, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_153 :
    m9sc_09b_odBoxOk 4
      ⟨4187, 4315, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_154 :
    m9sc_09b_odBoxOk 4
      ⟨4315, 4443, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_155 :
    m9sc_09b_odBoxOk 4
      ⟨4443, 4571, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_156 :
    m9sc_09b_odBoxOk 4
      ⟨4571, 4699, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_157 :
    m9sc_09b_odBoxOk 4
      ⟨4699, 4955, 128, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_158 :
    m9sc_09b_odBoxOk 4
      ⟨4955, 5211, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_159 :
    m9sc_09b_odBoxOk 4
      ⟨5211, 5467, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_160 :
    m9sc_09b_odBoxOk 4
      ⟨5467, 5723, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_161 :
    m9sc_09b_odBoxOk 4
      ⟨11446, 11867, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_162 :
    m9sc_09b_odBoxOk 4
      ⟨11867, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9sc_09b_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_pPos m9sc_09b_pNeg m9sc_09b_pPosCol m9sc_09b_pNegCol
      1033 1034 2757 2758 2000 4
      48 1
      899 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_pPos m9sc_09b_pNeg m9sc_09b_pPosCol m9sc_09b_pNegCol
      1033 1034 2757 2758 2000 4
      48 1
      5 1 (m9sc_09b_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_59 <|
  hr
private theorem m9sc_09b_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_pPos m9sc_09b_pNeg m9sc_09b_pPosCol m9sc_09b_pNegCol
      1033 1034 2757 2758 2000 4
      48 1
      1723 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_pPos m9sc_09b_pNeg m9sc_09b_pPosCol m9sc_09b_pNegCol
      1033 1034 2757 2758 2000 4
      48 1
      899 128 (m9sc_09b_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_119 <|
  hr
private theorem m9sc_09b_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_pPos m9sc_09b_pNeg m9sc_09b_pPosCol m9sc_09b_pNegCol
      1033 1034 2757 2758 2000 4
      48 1
      1723 128 m9sc_09b_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sc_09b_od4_162 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9sc_09b_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sc_09b_pPos m9sc_09b_pNeg m9sc_09b_pPosCol m9sc_09b_pNegCol
      1033 1034 2757 2758 2000 4
      48 1
      5 1 m9sc_09b_od4_boxes = true :=
  m9sc_09b_od4_ok_s0 <|
  m9sc_09b_od4_ok_s1 <|
  m9sc_09b_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
