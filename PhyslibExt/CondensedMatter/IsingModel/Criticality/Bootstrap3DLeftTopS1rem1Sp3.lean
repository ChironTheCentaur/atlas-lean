/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem1Core

/-!
# Single Spin Chunk 3 for `[0.50225, 0.502625] x [1.15, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [8..8]` for `ltS1rem1` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1rem1_sp8_0 :
    ltS1rem1_boxOk 8 ⟨1152, 1153, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_1 :
    ltS1rem1_boxOk 8 ⟨1153, 1154, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_2 :
    ltS1rem1_boxOk 8 ⟨1154, 1155, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_3 :
    ltS1rem1_boxOk 8 ⟨1155, 1156, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_4 :
    ltS1rem1_boxOk 8 ⟨1156, 1157, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_5 :
    ltS1rem1_boxOk 8 ⟨1157, 1158, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_6 :
    ltS1rem1_boxOk 8 ⟨1158, 1159, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_7 :
    ltS1rem1_boxOk 8 ⟨1159, 1160, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_8 :
    ltS1rem1_boxOk 8 ⟨1160, 1161, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_9 :
    ltS1rem1_boxOk 8 ⟨1161, 1162, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_10 :
    ltS1rem1_boxOk 8 ⟨1162, 1163, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_11 :
    ltS1rem1_boxOk 8 ⟨1163, 1165, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_12 :
    ltS1rem1_boxOk 8 ⟨1165, 1167, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_13 :
    ltS1rem1_boxOk 8 ⟨1167, 1169, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_14 :
    ltS1rem1_boxOk 8 ⟨1169, 1171, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_15 :
    ltS1rem1_boxOk 8 ⟨1171, 1173, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_16 :
    ltS1rem1_boxOk 8 ⟨1173, 1175, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_17 :
    ltS1rem1_boxOk 8 ⟨1175, 1177, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_18 :
    ltS1rem1_boxOk 8 ⟨1177, 1179, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_19 :
    ltS1rem1_boxOk 8 ⟨1179, 1181, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_20 :
    ltS1rem1_boxOk 8 ⟨1181, 1183, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_21 :
    ltS1rem1_boxOk 8 ⟨1183, 1185, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_22 :
    ltS1rem1_boxOk 8 ⟨1185, 1187, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_23 :
    ltS1rem1_boxOk 8 ⟨1187, 1189, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_24 :
    ltS1rem1_boxOk 8 ⟨1189, 1191, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_25 :
    ltS1rem1_boxOk 8 ⟨1191, 1195, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_26 :
    ltS1rem1_boxOk 8 ⟨1195, 1199, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_27 :
    ltS1rem1_boxOk 8 ⟨1199, 1203, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_28 :
    ltS1rem1_boxOk 8 ⟨1203, 1207, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_29 :
    ltS1rem1_boxOk 8 ⟨1207, 1211, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_30 :
    ltS1rem1_boxOk 8 ⟨1211, 1215, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_31 :
    ltS1rem1_boxOk 8 ⟨1215, 1219, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_32 :
    ltS1rem1_boxOk 8 ⟨1219, 1223, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_33 :
    ltS1rem1_boxOk 8 ⟨1223, 1227, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_34 :
    ltS1rem1_boxOk 8 ⟨1227, 1231, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_35 :
    ltS1rem1_boxOk 8 ⟨1231, 1235, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_36 :
    ltS1rem1_boxOk 8 ⟨1235, 1239, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_37 :
    ltS1rem1_boxOk 8 ⟨1239, 1243, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_38 :
    ltS1rem1_boxOk 8 ⟨1243, 1247, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_39 :
    ltS1rem1_boxOk 8 ⟨1247, 1251, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_40 :
    ltS1rem1_boxOk 8 ⟨1251, 1259, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_41 :
    ltS1rem1_boxOk 8 ⟨1259, 1267, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_42 :
    ltS1rem1_boxOk 8 ⟨1267, 1275, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_43 :
    ltS1rem1_boxOk 8 ⟨1275, 1283, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_44 :
    ltS1rem1_boxOk 8 ⟨1283, 1291, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_45 :
    ltS1rem1_boxOk 8 ⟨1291, 1299, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_46 :
    ltS1rem1_boxOk 8 ⟨1299, 1307, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_47 :
    ltS1rem1_boxOk 8 ⟨1307, 1315, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_48 :
    ltS1rem1_boxOk 8 ⟨1315, 1323, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_49 :
    ltS1rem1_boxOk 8 ⟨1323, 1331, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_50 :
    ltS1rem1_boxOk 8 ⟨1331, 1339, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_51 :
    ltS1rem1_boxOk 8 ⟨1339, 1347, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_52 :
    ltS1rem1_boxOk 8 ⟨1347, 1355, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_53 :
    ltS1rem1_boxOk 8 ⟨1355, 1363, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_54 :
    ltS1rem1_boxOk 8 ⟨1363, 1371, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_55 :
    ltS1rem1_boxOk 8 ⟨1371, 1379, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_56 :
    ltS1rem1_boxOk 8 ⟨1379, 1395, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_57 :
    ltS1rem1_boxOk 8 ⟨1395, 1411, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_58 :
    ltS1rem1_boxOk 8 ⟨1411, 1427, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_59 :
    ltS1rem1_boxOk 8 ⟨1427, 1443, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_60 :
    ltS1rem1_boxOk 8 ⟨1443, 1459, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_61 :
    ltS1rem1_boxOk 8 ⟨1459, 1475, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_62 :
    ltS1rem1_boxOk 8 ⟨1475, 1491, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_63 :
    ltS1rem1_boxOk 8 ⟨1491, 1507, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_64 :
    ltS1rem1_boxOk 8 ⟨1507, 1523, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_65 :
    ltS1rem1_boxOk 8 ⟨1523, 1539, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_66 :
    ltS1rem1_boxOk 8 ⟨1539, 1555, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_67 :
    ltS1rem1_boxOk 8 ⟨1555, 1571, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_68 :
    ltS1rem1_boxOk 8 ⟨1571, 1587, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_69 :
    ltS1rem1_boxOk 8 ⟨1587, 1603, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_70 :
    ltS1rem1_boxOk 8 ⟨1603, 1619, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_71 :
    ltS1rem1_boxOk 8 ⟨1619, 1635, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_72 :
    ltS1rem1_boxOk 8 ⟨1635, 1667, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_73 :
    ltS1rem1_boxOk 8 ⟨1667, 1699, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_74 :
    ltS1rem1_boxOk 8 ⟨1699, 1731, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_75 :
    ltS1rem1_boxOk 8 ⟨1731, 1763, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_76 :
    ltS1rem1_boxOk 8 ⟨1763, 1795, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_77 :
    ltS1rem1_boxOk 8 ⟨1795, 1827, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_78 :
    ltS1rem1_boxOk 8 ⟨1827, 1859, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_79 :
    ltS1rem1_boxOk 8 ⟨1859, 1891, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_80 :
    ltS1rem1_boxOk 8 ⟨1891, 1923, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_81 :
    ltS1rem1_boxOk 8 ⟨1923, 1955, 128, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_82 :
    ltS1rem1_boxOk 8 ⟨1955, 1987, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_83 :
    ltS1rem1_boxOk 8 ⟨1987, 2019, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_84 :
    ltS1rem1_boxOk 8 ⟨2019, 2051, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_85 :
    ltS1rem1_boxOk 8 ⟨2051, 2115, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_86 :
    ltS1rem1_boxOk 8 ⟨2115, 2179, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_87 :
    ltS1rem1_boxOk 8 ⟨2179, 2243, 128, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_88 :
    ltS1rem1_boxOk 8 ⟨2243, 2307, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_89 :
    ltS1rem1_boxOk 8 ⟨2307, 2371, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_90 :
    ltS1rem1_boxOk 8 ⟨2371, 2435, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_91 :
    ltS1rem1_boxOk 8 ⟨2435, 2499, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_92 :
    ltS1rem1_boxOk 8 ⟨2499, 2563, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_93 :
    ltS1rem1_boxOk 8 ⟨2563, 2627, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_94 :
    ltS1rem1_boxOk 8 ⟨2627, 2691, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_95 :
    ltS1rem1_boxOk 8 ⟨2691, 2755, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_96 :
    ltS1rem1_boxOk 8 ⟨2755, 2883, 128, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_97 :
    ltS1rem1_boxOk 8 ⟨2883, 3011, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_98 :
    ltS1rem1_boxOk 8 ⟨3011, 3139, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_99 :
    ltS1rem1_boxOk 8 ⟨3139, 3267, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_100 :
    ltS1rem1_boxOk 8 ⟨3267, 3395, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_101 :
    ltS1rem1_boxOk 8 ⟨3395, 3523, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_102 :
    ltS1rem1_boxOk 8 ⟨3523, 3651, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_103 :
    ltS1rem1_boxOk 8 ⟨3651, 3779, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_104 :
    ltS1rem1_boxOk 8 ⟨3779, 3907, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_105 :
    ltS1rem1_boxOk 8 ⟨3907, 4035, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_106 :
    ltS1rem1_boxOk 8 ⟨4035, 4291, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_107 :
    ltS1rem1_boxOk 8 ⟨4291, 4547, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_108 :
    ltS1rem1_boxOk 8 ⟨4547, 4803, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_109 :
    ltS1rem1_boxOk 8 ⟨4803, 5059, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_110 :
    ltS1rem1_boxOk 8 ⟨5059, 5315, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_111 :
    ltS1rem1_boxOk 8 ⟨5315, 5571, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_112 :
    ltS1rem1_boxOk 8 ⟨5571, 5827, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_113 :
    ltS1rem1_boxOk 8 ⟨5827, 6083, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_114 :
    ltS1rem1_boxOk 8 ⟨6083, 6339, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_115 :
    ltS1rem1_boxOk 8 ⟨6339, 6851, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_116 :
    ltS1rem1_boxOk 8 ⟨13702, 14531, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_117 :
    ltS1rem1_boxOk 8 ⟨14531, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp8_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem1_m11 ltS1rem1_m11Col ltS1rem1_hsI
      8 60 1
      1443 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem1_m11 ltS1rem1_m11Col ltS1rem1_hsI
      8 60 1
      9 1 (ltS1rem1_sp8_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_59 <|
  hr
private theorem ltS1rem1_sp8_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem1_m11 ltS1rem1_m11Col ltS1rem1_hsI
      8 60 1
      1443 128 ltS1rem1_sp8_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp8_117 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1rem1_sp8_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem1_m11 ltS1rem1_m11Col ltS1rem1_hsI
      8 60 1
      9 1 ltS1rem1_sp8_boxes = true :=
  ltS1rem1_sp8_ok_s0 <|
  ltS1rem1_sp8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
