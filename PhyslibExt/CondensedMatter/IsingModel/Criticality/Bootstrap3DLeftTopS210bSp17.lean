/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS210bCore

/-!
# Single Spin Chunk 17 for `[0.505980, 0.506000] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [36..36]` for `ltS210b` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS210b_sp36_0 :
    ltS210b_boxOk 36 ⟨1184, 1185, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_1 :
    ltS210b_boxOk 36 ⟨1185, 1187, 32, 12, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_2 :
    ltS210b_boxOk 36 ⟨1187, 1189, 32, 12, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_3 :
    ltS210b_boxOk 36 ⟨1189, 1191, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_4 :
    ltS210b_boxOk 36 ⟨1191, 1193, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_5 :
    ltS210b_boxOk 36 ⟨1193, 1195, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_6 :
    ltS210b_boxOk 36 ⟨1195, 1197, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_7 :
    ltS210b_boxOk 36 ⟨1197, 1199, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_8 :
    ltS210b_boxOk 36 ⟨1199, 1201, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_9 :
    ltS210b_boxOk 36 ⟨1201, 1203, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_10 :
    ltS210b_boxOk 36 ⟨1203, 1205, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_11 :
    ltS210b_boxOk 36 ⟨1205, 1207, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_12 :
    ltS210b_boxOk 36 ⟨1207, 1209, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_13 :
    ltS210b_boxOk 36 ⟨1209, 1211, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_14 :
    ltS210b_boxOk 36 ⟨1211, 1213, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_15 :
    ltS210b_boxOk 36 ⟨1213, 1215, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_16 :
    ltS210b_boxOk 36 ⟨1215, 1217, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_17 :
    ltS210b_boxOk 36 ⟨1217, 1219, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_18 :
    ltS210b_boxOk 36 ⟨1219, 1221, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_19 :
    ltS210b_boxOk 36 ⟨1221, 1223, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_20 :
    ltS210b_boxOk 36 ⟨1223, 1225, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_21 :
    ltS210b_boxOk 36 ⟨1225, 1229, 32, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_22 :
    ltS210b_boxOk 36 ⟨1229, 1233, 32, 11, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_23 :
    ltS210b_boxOk 36 ⟨1233, 1237, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_24 :
    ltS210b_boxOk 36 ⟨1237, 1241, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_25 :
    ltS210b_boxOk 36 ⟨1241, 1245, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_26 :
    ltS210b_boxOk 36 ⟨1245, 1249, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_27 :
    ltS210b_boxOk 36 ⟨1249, 1253, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_28 :
    ltS210b_boxOk 36 ⟨1253, 1257, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_29 :
    ltS210b_boxOk 36 ⟨1257, 1261, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_30 :
    ltS210b_boxOk 36 ⟨1261, 1265, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_31 :
    ltS210b_boxOk 36 ⟨1265, 1269, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_32 :
    ltS210b_boxOk 36 ⟨1269, 1273, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_33 :
    ltS210b_boxOk 36 ⟨1273, 1277, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_34 :
    ltS210b_boxOk 36 ⟨1277, 1281, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_35 :
    ltS210b_boxOk 36 ⟨1281, 1285, 32, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_36 :
    ltS210b_boxOk 36 ⟨1285, 1289, 32, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_37 :
    ltS210b_boxOk 36 ⟨1289, 1293, 32, 10, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_38 :
    ltS210b_boxOk 36 ⟨1293, 1297, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_39 :
    ltS210b_boxOk 36 ⟨1297, 1301, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_40 :
    ltS210b_boxOk 36 ⟨1301, 1305, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_41 :
    ltS210b_boxOk 36 ⟨1305, 1309, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_42 :
    ltS210b_boxOk 36 ⟨1309, 1313, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_43 :
    ltS210b_boxOk 36 ⟨1313, 1317, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_44 :
    ltS210b_boxOk 36 ⟨1317, 1321, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_45 :
    ltS210b_boxOk 36 ⟨1321, 1325, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_46 :
    ltS210b_boxOk 36 ⟨1325, 1329, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_47 :
    ltS210b_boxOk 36 ⟨1329, 1337, 32, 10, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_48 :
    ltS210b_boxOk 36 ⟨1337, 1345, 32, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_49 :
    ltS210b_boxOk 36 ⟨1345, 1353, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_50 :
    ltS210b_boxOk 36 ⟨1353, 1361, 32, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_51 :
    ltS210b_boxOk 36 ⟨1361, 1369, 32, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_52 :
    ltS210b_boxOk 36 ⟨1369, 1377, 32, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_53 :
    ltS210b_boxOk 36 ⟨1377, 1385, 32, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_54 :
    ltS210b_boxOk 36 ⟨1385, 1393, 32, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_55 :
    ltS210b_boxOk 36 ⟨1393, 1401, 32, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_56 :
    ltS210b_boxOk 36 ⟨1401, 1409, 32, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_57 :
    ltS210b_boxOk 36 ⟨1409, 1417, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_58 :
    ltS210b_boxOk 36 ⟨1417, 1425, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_59 :
    ltS210b_boxOk 36 ⟨1425, 1433, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_60 :
    ltS210b_boxOk 36 ⟨1433, 1441, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_61 :
    ltS210b_boxOk 36 ⟨1441, 1449, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_62 :
    ltS210b_boxOk 36 ⟨1449, 1457, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_63 :
    ltS210b_boxOk 36 ⟨1457, 1465, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_64 :
    ltS210b_boxOk 36 ⟨1465, 1473, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_65 :
    ltS210b_boxOk 36 ⟨1473, 1481, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_66 :
    ltS210b_boxOk 36 ⟨1481, 1489, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_67 :
    ltS210b_boxOk 36 ⟨1489, 1497, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_68 :
    ltS210b_boxOk 36 ⟨1497, 1513, 32, 7, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_69 :
    ltS210b_boxOk 36 ⟨1513, 1529, 32, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_70 :
    ltS210b_boxOk 36 ⟨1529, 1545, 32, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_71 :
    ltS210b_boxOk 36 ⟨1545, 1561, 32, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_72 :
    ltS210b_boxOk 36 ⟨1561, 1577, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_73 :
    ltS210b_boxOk 36 ⟨1577, 1593, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_74 :
    ltS210b_boxOk 36 ⟨1593, 1609, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_75 :
    ltS210b_boxOk 36 ⟨1609, 1625, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_76 :
    ltS210b_boxOk 36 ⟨1625, 1641, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_77 :
    ltS210b_boxOk 36 ⟨1641, 1657, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_78 :
    ltS210b_boxOk 36 ⟨1657, 1673, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_79 :
    ltS210b_boxOk 36 ⟨1673, 1689, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_80 :
    ltS210b_boxOk 36 ⟨1689, 1705, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_81 :
    ltS210b_boxOk 36 ⟨1705, 1721, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_82 :
    ltS210b_boxOk 36 ⟨1721, 1737, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_83 :
    ltS210b_boxOk 36 ⟨1737, 1753, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_84 :
    ltS210b_boxOk 36 ⟨1753, 1769, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_85 :
    ltS210b_boxOk 36 ⟨1769, 1785, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_86 :
    ltS210b_boxOk 36 ⟨1785, 1801, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_87 :
    ltS210b_boxOk 36 ⟨1801, 1833, 32, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_88 :
    ltS210b_boxOk 36 ⟨1833, 1865, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_89 :
    ltS210b_boxOk 36 ⟨3730, 3785, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_90 :
    ltS210b_boxOk 36 ⟨3785, 3840, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS210b_sp36_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      36 60 1
      1433 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      36 60 1
      37 1 (ltS210b_sp36_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_59 <|
  hr
private theorem ltS210b_sp36_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      36 60 1
      1433 32 ltS210b_sp36_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS210b_sp36_90 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS210b_sp36_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS210b_m11 ltS210b_m11Col ltS210b_hsI
      36 60 1
      37 1 ltS210b_sp36_boxes = true :=
  ltS210b_sp36_ok_s0 <|
  ltS210b_sp36_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
