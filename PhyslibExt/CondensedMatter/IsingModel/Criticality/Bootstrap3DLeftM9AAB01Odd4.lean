/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAB01Core

/-!
# Mixed Odd Chunk 4 for `[0.515,0.516]x[1.367813,1.369375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9aab_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aab_01_od4_0 :
    m9aab_01_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_1 :
    m9aab_01_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_2 :
    m9aab_01_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_3 :
    m9aab_01_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_4 :
    m9aab_01_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_5 :
    m9aab_01_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_6 :
    m9aab_01_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_7 :
    m9aab_01_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_8 :
    m9aab_01_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_9 :
    m9aab_01_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_10 :
    m9aab_01_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_11 :
    m9aab_01_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_12 :
    m9aab_01_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_13 :
    m9aab_01_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_14 :
    m9aab_01_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_15 :
    m9aab_01_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_16 :
    m9aab_01_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_17 :
    m9aab_01_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_18 :
    m9aab_01_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_19 :
    m9aab_01_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_20 :
    m9aab_01_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_21 :
    m9aab_01_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_22 :
    m9aab_01_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_23 :
    m9aab_01_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_24 :
    m9aab_01_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_25 :
    m9aab_01_odBoxOk 4
      ⟨389, 390, 64, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_26 :
    m9aab_01_odBoxOk 4
      ⟨780, 781, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_27 :
    m9aab_01_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_28 :
    m9aab_01_odBoxOk 4
      ⟨782, 783, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_29 :
    m9aab_01_odBoxOk 4
      ⟨783, 785, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_30 :
    m9aab_01_odBoxOk 4
      ⟨785, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_31 :
    m9aab_01_odBoxOk 4
      ⟨787, 789, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_32 :
    m9aab_01_odBoxOk 4
      ⟨789, 791, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_33 :
    m9aab_01_odBoxOk 4
      ⟨791, 793, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_34 :
    m9aab_01_odBoxOk 4
      ⟨793, 795, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_35 :
    m9aab_01_odBoxOk 4
      ⟨795, 799, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_36 :
    m9aab_01_odBoxOk 4
      ⟨799, 803, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_37 :
    m9aab_01_odBoxOk 4
      ⟨803, 807, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_38 :
    m9aab_01_odBoxOk 4
      ⟨807, 811, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_39 :
    m9aab_01_odBoxOk 4
      ⟨811, 815, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_40 :
    m9aab_01_odBoxOk 4
      ⟨815, 819, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_41 :
    m9aab_01_odBoxOk 4
      ⟨819, 823, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_42 :
    m9aab_01_odBoxOk 4
      ⟨823, 827, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_43 :
    m9aab_01_odBoxOk 4
      ⟨827, 835, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_44 :
    m9aab_01_odBoxOk 4
      ⟨835, 843, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_45 :
    m9aab_01_odBoxOk 4
      ⟨843, 851, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_46 :
    m9aab_01_odBoxOk 4
      ⟨851, 859, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_47 :
    m9aab_01_odBoxOk 4
      ⟨859, 867, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_48 :
    m9aab_01_odBoxOk 4
      ⟨867, 875, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_49 :
    m9aab_01_odBoxOk 4
      ⟨875, 883, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_50 :
    m9aab_01_odBoxOk 4
      ⟨883, 891, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_51 :
    m9aab_01_odBoxOk 4
      ⟨891, 899, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_52 :
    m9aab_01_odBoxOk 4
      ⟨899, 907, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_53 :
    m9aab_01_odBoxOk 4
      ⟨907, 915, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_54 :
    m9aab_01_odBoxOk 4
      ⟨915, 923, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_55 :
    m9aab_01_odBoxOk 4
      ⟨923, 931, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_56 :
    m9aab_01_odBoxOk 4
      ⟨931, 939, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_57 :
    m9aab_01_odBoxOk 4
      ⟨939, 947, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_58 :
    m9aab_01_odBoxOk 4
      ⟨947, 955, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_59 :
    m9aab_01_odBoxOk 4
      ⟨955, 963, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_60 :
    m9aab_01_odBoxOk 4
      ⟨963, 979, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_61 :
    m9aab_01_odBoxOk 4
      ⟨979, 995, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_62 :
    m9aab_01_odBoxOk 4
      ⟨995, 1011, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_63 :
    m9aab_01_odBoxOk 4
      ⟨1011, 1027, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_64 :
    m9aab_01_odBoxOk 4
      ⟨1027, 1043, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_65 :
    m9aab_01_odBoxOk 4
      ⟨1043, 1059, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_66 :
    m9aab_01_odBoxOk 4
      ⟨1059, 1075, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_67 :
    m9aab_01_odBoxOk 4
      ⟨1075, 1091, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_68 :
    m9aab_01_odBoxOk 4
      ⟨1091, 1107, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_69 :
    m9aab_01_odBoxOk 4
      ⟨1107, 1123, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_70 :
    m9aab_01_odBoxOk 4
      ⟨1123, 1139, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_71 :
    m9aab_01_odBoxOk 4
      ⟨1139, 1155, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_72 :
    m9aab_01_odBoxOk 4
      ⟨1155, 1171, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_73 :
    m9aab_01_odBoxOk 4
      ⟨1171, 1187, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_74 :
    m9aab_01_odBoxOk 4
      ⟨1187, 1195, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_75 :
    m9aab_01_odBoxOk 4
      ⟨1195, 1203, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_76 :
    m9aab_01_odBoxOk 4
      ⟨1203, 1211, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_77 :
    m9aab_01_odBoxOk 4
      ⟨1211, 1219, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_78 :
    m9aab_01_odBoxOk 4
      ⟨1219, 1227, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_79 :
    m9aab_01_odBoxOk 4
      ⟨1227, 1235, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_80 :
    m9aab_01_odBoxOk 4
      ⟨1235, 1243, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_81 :
    m9aab_01_odBoxOk 4
      ⟨1243, 1251, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_82 :
    m9aab_01_odBoxOk 4
      ⟨1251, 1259, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_83 :
    m9aab_01_odBoxOk 4
      ⟨1259, 1267, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_84 :
    m9aab_01_odBoxOk 4
      ⟨1267, 1275, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_85 :
    m9aab_01_odBoxOk 4
      ⟨1275, 1283, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_86 :
    m9aab_01_odBoxOk 4
      ⟨1283, 1291, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_87 :
    m9aab_01_odBoxOk 4
      ⟨1291, 1299, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_88 :
    m9aab_01_odBoxOk 4
      ⟨1299, 1307, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_89 :
    m9aab_01_odBoxOk 4
      ⟨1307, 1315, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_90 :
    m9aab_01_odBoxOk 4
      ⟨1315, 1323, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_91 :
    m9aab_01_odBoxOk 4
      ⟨1323, 1331, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_92 :
    m9aab_01_odBoxOk 4
      ⟨1331, 1339, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_93 :
    m9aab_01_odBoxOk 4
      ⟨1339, 1347, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_94 :
    m9aab_01_odBoxOk 4
      ⟨1347, 1355, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_95 :
    m9aab_01_odBoxOk 4
      ⟨1355, 1363, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_96 :
    m9aab_01_odBoxOk 4
      ⟨1363, 1371, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_97 :
    m9aab_01_odBoxOk 4
      ⟨1371, 1387, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_98 :
    m9aab_01_odBoxOk 4
      ⟨1387, 1403, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_99 :
    m9aab_01_odBoxOk 4
      ⟨1403, 1419, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_100 :
    m9aab_01_odBoxOk 4
      ⟨1419, 1435, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_101 :
    m9aab_01_odBoxOk 4
      ⟨1435, 1451, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_102 :
    m9aab_01_odBoxOk 4
      ⟨1451, 1467, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_103 :
    m9aab_01_odBoxOk 4
      ⟨1467, 1483, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_104 :
    m9aab_01_odBoxOk 4
      ⟨1483, 1499, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_105 :
    m9aab_01_odBoxOk 4
      ⟨1499, 1515, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_106 :
    m9aab_01_odBoxOk 4
      ⟨1515, 1531, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_107 :
    m9aab_01_odBoxOk 4
      ⟨1531, 1547, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_108 :
    m9aab_01_odBoxOk 4
      ⟨1547, 1563, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_109 :
    m9aab_01_odBoxOk 4
      ⟨1563, 1579, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_110 :
    m9aab_01_odBoxOk 4
      ⟨1579, 1595, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_111 :
    m9aab_01_odBoxOk 4
      ⟨1595, 1611, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_112 :
    m9aab_01_odBoxOk 4
      ⟨1611, 1627, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_113 :
    m9aab_01_odBoxOk 4
      ⟨1627, 1643, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_114 :
    m9aab_01_odBoxOk 4
      ⟨1643, 1659, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_115 :
    m9aab_01_odBoxOk 4
      ⟨1659, 1675, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_116 :
    m9aab_01_odBoxOk 4
      ⟨1675, 1707, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_117 :
    m9aab_01_odBoxOk 4
      ⟨1707, 1739, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_118 :
    m9aab_01_odBoxOk 4
      ⟨1739, 1771, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_119 :
    m9aab_01_odBoxOk 4
      ⟨1771, 1803, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_120 :
    m9aab_01_odBoxOk 4
      ⟨1803, 1835, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_121 :
    m9aab_01_odBoxOk 4
      ⟨1835, 1867, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_122 :
    m9aab_01_odBoxOk 4
      ⟨1867, 1899, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_123 :
    m9aab_01_odBoxOk 4
      ⟨1899, 1931, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_124 :
    m9aab_01_odBoxOk 4
      ⟨1931, 1963, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_125 :
    m9aab_01_odBoxOk 4
      ⟨1963, 1995, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_126 :
    m9aab_01_odBoxOk 4
      ⟨1995, 2027, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_127 :
    m9aab_01_odBoxOk 4
      ⟨2027, 2059, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_128 :
    m9aab_01_odBoxOk 4
      ⟨2059, 2091, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_129 :
    m9aab_01_odBoxOk 4
      ⟨2091, 2123, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_130 :
    m9aab_01_odBoxOk 4
      ⟨2123, 2155, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_131 :
    m9aab_01_odBoxOk 4
      ⟨2155, 2187, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_132 :
    m9aab_01_odBoxOk 4
      ⟨2187, 2219, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_133 :
    m9aab_01_odBoxOk 4
      ⟨2219, 2283, 128, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_134 :
    m9aab_01_odBoxOk 4
      ⟨2283, 2347, 128, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_135 :
    m9aab_01_odBoxOk 4
      ⟨2347, 2411, 128, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_136 :
    m9aab_01_odBoxOk 4
      ⟨2411, 2475, 128, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_137 :
    m9aab_01_odBoxOk 4
      ⟨2475, 2539, 128, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_138 :
    m9aab_01_odBoxOk 4
      ⟨2539, 2603, 128, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_139 :
    m9aab_01_odBoxOk 4
      ⟨2603, 2667, 128, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_140 :
    m9aab_01_odBoxOk 4
      ⟨2667, 2731, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_141 :
    m9aab_01_odBoxOk 4
      ⟨2731, 2795, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_142 :
    m9aab_01_odBoxOk 4
      ⟨2795, 2859, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_143 :
    m9aab_01_odBoxOk 4
      ⟨2859, 2923, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_144 :
    m9aab_01_odBoxOk 4
      ⟨2923, 2987, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_145 :
    m9aab_01_odBoxOk 4
      ⟨2987, 3051, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_146 :
    m9aab_01_odBoxOk 4
      ⟨3051, 3115, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_147 :
    m9aab_01_odBoxOk 4
      ⟨3115, 3179, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_148 :
    m9aab_01_odBoxOk 4
      ⟨3179, 3243, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_149 :
    m9aab_01_odBoxOk 4
      ⟨3243, 3307, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_150 :
    m9aab_01_odBoxOk 4
      ⟨3307, 3371, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_151 :
    m9aab_01_odBoxOk 4
      ⟨3371, 3499, 128, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_152 :
    m9aab_01_odBoxOk 4
      ⟨3499, 3627, 128, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_153 :
    m9aab_01_odBoxOk 4
      ⟨3627, 3755, 128, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_154 :
    m9aab_01_odBoxOk 4
      ⟨3755, 3883, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_155 :
    m9aab_01_odBoxOk 4
      ⟨3883, 4011, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_156 :
    m9aab_01_odBoxOk 4
      ⟨4011, 4139, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_157 :
    m9aab_01_odBoxOk 4
      ⟨4139, 4267, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_158 :
    m9aab_01_odBoxOk 4
      ⟨4267, 4395, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_159 :
    m9aab_01_odBoxOk 4
      ⟨4395, 4523, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_160 :
    m9aab_01_odBoxOk 4
      ⟨4523, 4651, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_161 :
    m9aab_01_odBoxOk 4
      ⟨4651, 4779, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_162 :
    m9aab_01_odBoxOk 4
      ⟨4779, 4907, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_163 :
    m9aab_01_odBoxOk 4
      ⟨4907, 5035, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_164 :
    m9aab_01_odBoxOk 4
      ⟨5035, 5163, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_165 :
    m9aab_01_odBoxOk 4
      ⟨5163, 5291, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_166 :
    m9aab_01_odBoxOk 4
      ⟨5291, 5419, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_167 :
    m9aab_01_odBoxOk 4
      ⟨5419, 5547, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_168 :
    m9aab_01_odBoxOk 4
      ⟨5547, 5675, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_169 :
    m9aab_01_odBoxOk 4
      ⟨5675, 5931, 128, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_170 :
    m9aab_01_odBoxOk 4
      ⟨5931, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_01_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_01_pPos m9aab_01_pNeg m9aab_01_pPosCol m9aab_01_pNegCol
      8240 8256 21885 21910 16000 4
      48 1
      963 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_01_pPos m9aab_01_pNeg m9aab_01_pPosCol m9aab_01_pNegCol
      8240 8256 21885 21910 16000 4
      48 1
      5 1 (m9aab_01_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_59 <|
  hr
private theorem m9aab_01_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_01_pPos m9aab_01_pNeg m9aab_01_pPosCol m9aab_01_pNegCol
      8240 8256 21885 21910 16000 4
      48 1
      1803 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_01_pPos m9aab_01_pNeg m9aab_01_pPosCol m9aab_01_pNegCol
      8240 8256 21885 21910 16000 4
      48 1
      963 128 (m9aab_01_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_119 <|
  hr
private theorem m9aab_01_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_01_pPos m9aab_01_pNeg m9aab_01_pPosCol m9aab_01_pNegCol
      8240 8256 21885 21910 16000 4
      48 1
      1803 128 m9aab_01_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_01_od4_170 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aab_01_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_01_pPos m9aab_01_pNeg m9aab_01_pPosCol m9aab_01_pNegCol
      8240 8256 21885 21910 16000 4
      48 1
      5 1 m9aab_01_od4_boxes = true :=
  m9aab_01_od4_ok_s0 <|
  m9aab_01_od4_ok_s1 <|
  m9aab_01_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
