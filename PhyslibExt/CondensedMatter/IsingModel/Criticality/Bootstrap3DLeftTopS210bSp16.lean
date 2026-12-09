/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS210bCore

/-!
# Single Spin Chunk 16 for `[0.505980, 0.506000] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [34..34]` for `ltS210b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS210b_sp34_0 :
    ltS210b_boxOk 34 ⟨1120, 1121, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_1 :
    ltS210b_boxOk 34 ⟨1121, 1122, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_2 :
    ltS210b_boxOk 34 ⟨1122, 1123, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_3 :
    ltS210b_boxOk 34 ⟨1123, 1125, 32, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_4 :
    ltS210b_boxOk 34 ⟨1125, 1127, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_5 :
    ltS210b_boxOk 34 ⟨1127, 1129, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_6 :
    ltS210b_boxOk 34 ⟨1129, 1131, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_7 :
    ltS210b_boxOk 34 ⟨1131, 1133, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_8 :
    ltS210b_boxOk 34 ⟨1133, 1135, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_9 :
    ltS210b_boxOk 34 ⟨1135, 1137, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_10 :
    ltS210b_boxOk 34 ⟨1137, 1139, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_11 :
    ltS210b_boxOk 34 ⟨1139, 1141, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_12 :
    ltS210b_boxOk 34 ⟨1141, 1143, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_13 :
    ltS210b_boxOk 34 ⟨1143, 1145, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_14 :
    ltS210b_boxOk 34 ⟨1145, 1147, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_15 :
    ltS210b_boxOk 34 ⟨1147, 1149, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_16 :
    ltS210b_boxOk 34 ⟨1149, 1151, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_17 :
    ltS210b_boxOk 34 ⟨1151, 1153, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_18 :
    ltS210b_boxOk 34 ⟨1153, 1155, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_19 :
    ltS210b_boxOk 34 ⟨1155, 1157, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_20 :
    ltS210b_boxOk 34 ⟨1157, 1159, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_21 :
    ltS210b_boxOk 34 ⟨1159, 1161, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_22 :
    ltS210b_boxOk 34 ⟨1161, 1163, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_23 :
    ltS210b_boxOk 34 ⟨1163, 1167, 32, 12, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_24 :
    ltS210b_boxOk 34 ⟨1167, 1171, 32, 12, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_25 :
    ltS210b_boxOk 34 ⟨1171, 1175, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_26 :
    ltS210b_boxOk 34 ⟨1175, 1179, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_27 :
    ltS210b_boxOk 34 ⟨1179, 1183, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_28 :
    ltS210b_boxOk 34 ⟨1183, 1187, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_29 :
    ltS210b_boxOk 34 ⟨1187, 1191, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_30 :
    ltS210b_boxOk 34 ⟨1191, 1195, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_31 :
    ltS210b_boxOk 34 ⟨1195, 1199, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_32 :
    ltS210b_boxOk 34 ⟨1199, 1203, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_33 :
    ltS210b_boxOk 34 ⟨1203, 1207, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_34 :
    ltS210b_boxOk 34 ⟨1207, 1211, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_35 :
    ltS210b_boxOk 34 ⟨1211, 1215, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_36 :
    ltS210b_boxOk 34 ⟨1215, 1219, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_37 :
    ltS210b_boxOk 34 ⟨1219, 1223, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_38 :
    ltS210b_boxOk 34 ⟨1223, 1227, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_39 :
    ltS210b_boxOk 34 ⟨1227, 1231, 32, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_40 :
    ltS210b_boxOk 34 ⟨1231, 1235, 32, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_41 :
    ltS210b_boxOk 34 ⟨1235, 1239, 32, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_42 :
    ltS210b_boxOk 34 ⟨1239, 1243, 32, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_43 :
    ltS210b_boxOk 34 ⟨1243, 1247, 32, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_44 :
    ltS210b_boxOk 34 ⟨1247, 1251, 32, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_45 :
    ltS210b_boxOk 34 ⟨1251, 1255, 32, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_46 :
    ltS210b_boxOk 34 ⟨1255, 1259, 32, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_47 :
    ltS210b_boxOk 34 ⟨1259, 1263, 32, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_48 :
    ltS210b_boxOk 34 ⟨1263, 1267, 32, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_49 :
    ltS210b_boxOk 34 ⟨1267, 1275, 32, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_50 :
    ltS210b_boxOk 34 ⟨1275, 1283, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_51 :
    ltS210b_boxOk 34 ⟨1283, 1291, 32, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_52 :
    ltS210b_boxOk 34 ⟨1291, 1299, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_53 :
    ltS210b_boxOk 34 ⟨1299, 1307, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_54 :
    ltS210b_boxOk 34 ⟨1307, 1315, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_55 :
    ltS210b_boxOk 34 ⟨1315, 1323, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_56 :
    ltS210b_boxOk 34 ⟨1323, 1331, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_57 :
    ltS210b_boxOk 34 ⟨1331, 1339, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_58 :
    ltS210b_boxOk 34 ⟨1339, 1347, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_59 :
    ltS210b_boxOk 34 ⟨1347, 1355, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_60 :
    ltS210b_boxOk 34 ⟨1355, 1363, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_61 :
    ltS210b_boxOk 34 ⟨1363, 1371, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_62 :
    ltS210b_boxOk 34 ⟨1371, 1379, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_63 :
    ltS210b_boxOk 34 ⟨1379, 1387, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_64 :
    ltS210b_boxOk 34 ⟨1387, 1395, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_65 :
    ltS210b_boxOk 34 ⟨1395, 1403, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_66 :
    ltS210b_boxOk 34 ⟨1403, 1411, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_67 :
    ltS210b_boxOk 34 ⟨1411, 1419, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_68 :
    ltS210b_boxOk 34 ⟨1419, 1427, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_69 :
    ltS210b_boxOk 34 ⟨1427, 1435, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_70 :
    ltS210b_boxOk 34 ⟨1435, 1443, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_71 :
    ltS210b_boxOk 34 ⟨1443, 1459, 32, 8, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_72 :
    ltS210b_boxOk 34 ⟨1459, 1475, 32, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_73 :
    ltS210b_boxOk 34 ⟨1475, 1491, 32, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_74 :
    ltS210b_boxOk 34 ⟨1491, 1507, 32, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_75 :
    ltS210b_boxOk 34 ⟨1507, 1523, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_76 :
    ltS210b_boxOk 34 ⟨1523, 1539, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_77 :
    ltS210b_boxOk 34 ⟨1539, 1555, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_78 :
    ltS210b_boxOk 34 ⟨1555, 1571, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_79 :
    ltS210b_boxOk 34 ⟨1571, 1587, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_80 :
    ltS210b_boxOk 34 ⟨1587, 1603, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_81 :
    ltS210b_boxOk 34 ⟨1603, 1619, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_82 :
    ltS210b_boxOk 34 ⟨1619, 1635, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_83 :
    ltS210b_boxOk 34 ⟨1635, 1651, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_84 :
    ltS210b_boxOk 34 ⟨1651, 1667, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_85 :
    ltS210b_boxOk 34 ⟨1667, 1683, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_86 :
    ltS210b_boxOk 34 ⟨1683, 1699, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_87 :
    ltS210b_boxOk 34 ⟨1699, 1715, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_88 :
    ltS210b_boxOk 34 ⟨1715, 1731, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_89 :
    ltS210b_boxOk 34 ⟨1731, 1747, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_90 :
    ltS210b_boxOk 34 ⟨1747, 1779, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_91 :
    ltS210b_boxOk 34 ⟨1779, 1811, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_92 :
    ltS210b_boxOk 34 ⟨1811, 1843, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_93 :
    ltS210b_boxOk 34 ⟨1843, 1875, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_94 :
    ltS210b_boxOk 34 ⟨3750, 3795, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_95 :
    ltS210b_boxOk 34 ⟨3795, 3840, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp34_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      34 60 1
      1355 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      34 60 1
      35 1 (ltS210b_sp34_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_59 <|
  hr
private theorem ltS210b_sp34_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      34 60 1
      1355 32 ltS210b_sp34_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp34_95 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS210b_sp34_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      34 60 1
      35 1 ltS210b_sp34_boxes = true :=
  ltS210b_sp34_ok_s0 <|
  ltS210b_sp34_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
