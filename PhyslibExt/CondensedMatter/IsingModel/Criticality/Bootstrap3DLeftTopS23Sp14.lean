/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS23Core

/-!
# Single Spin Chunk 14 for `[0.5044, 0.5048] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [30..30]` for `ltS23` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS23_sp30_0 :
    ltS23_boxOk 30 ⟨992, 993, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_1 :
    ltS23_boxOk 30 ⟨993, 994, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_2 :
    ltS23_boxOk 30 ⟨994, 995, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_3 :
    ltS23_boxOk 30 ⟨995, 996, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_4 :
    ltS23_boxOk 30 ⟨996, 997, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_5 :
    ltS23_boxOk 30 ⟨997, 999, 32, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_6 :
    ltS23_boxOk 30 ⟨999, 1001, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_7 :
    ltS23_boxOk 30 ⟨1001, 1003, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_8 :
    ltS23_boxOk 30 ⟨1003, 1005, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_9 :
    ltS23_boxOk 30 ⟨1005, 1007, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_10 :
    ltS23_boxOk 30 ⟨1007, 1009, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_11 :
    ltS23_boxOk 30 ⟨1009, 1011, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_12 :
    ltS23_boxOk 30 ⟨1011, 1013, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_13 :
    ltS23_boxOk 30 ⟨1013, 1015, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_14 :
    ltS23_boxOk 30 ⟨1015, 1017, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_15 :
    ltS23_boxOk 30 ⟨1017, 1019, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_16 :
    ltS23_boxOk 30 ⟨1019, 1021, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_17 :
    ltS23_boxOk 30 ⟨1021, 1023, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_18 :
    ltS23_boxOk 30 ⟨1023, 1025, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_19 :
    ltS23_boxOk 30 ⟨1025, 1027, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_20 :
    ltS23_boxOk 30 ⟨1027, 1029, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_21 :
    ltS23_boxOk 30 ⟨1029, 1031, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_22 :
    ltS23_boxOk 30 ⟨1031, 1033, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_23 :
    ltS23_boxOk 30 ⟨1033, 1035, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_24 :
    ltS23_boxOk 30 ⟨1035, 1037, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_25 :
    ltS23_boxOk 30 ⟨1037, 1039, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_26 :
    ltS23_boxOk 30 ⟨1039, 1041, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_27 :
    ltS23_boxOk 30 ⟨1041, 1045, 32, 14, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_28 :
    ltS23_boxOk 30 ⟨1045, 1049, 32, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_29 :
    ltS23_boxOk 30 ⟨1049, 1053, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_30 :
    ltS23_boxOk 30 ⟨1053, 1057, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_31 :
    ltS23_boxOk 30 ⟨1057, 1061, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_32 :
    ltS23_boxOk 30 ⟨1061, 1065, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_33 :
    ltS23_boxOk 30 ⟨1065, 1069, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_34 :
    ltS23_boxOk 30 ⟨1069, 1073, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_35 :
    ltS23_boxOk 30 ⟨1073, 1077, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_36 :
    ltS23_boxOk 30 ⟨1077, 1081, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_37 :
    ltS23_boxOk 30 ⟨1081, 1085, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_38 :
    ltS23_boxOk 30 ⟨1085, 1089, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_39 :
    ltS23_boxOk 30 ⟨1089, 1093, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_40 :
    ltS23_boxOk 30 ⟨1093, 1097, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_41 :
    ltS23_boxOk 30 ⟨1097, 1101, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_42 :
    ltS23_boxOk 30 ⟨1101, 1105, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_43 :
    ltS23_boxOk 30 ⟨1105, 1109, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_44 :
    ltS23_boxOk 30 ⟨1109, 1113, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_45 :
    ltS23_boxOk 30 ⟨1113, 1117, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_46 :
    ltS23_boxOk 30 ⟨1117, 1121, 32, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_47 :
    ltS23_boxOk 30 ⟨1121, 1125, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_48 :
    ltS23_boxOk 30 ⟨1125, 1129, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_49 :
    ltS23_boxOk 30 ⟨1129, 1133, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_50 :
    ltS23_boxOk 30 ⟨1133, 1137, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_51 :
    ltS23_boxOk 30 ⟨1137, 1141, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_52 :
    ltS23_boxOk 30 ⟨1141, 1145, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_53 :
    ltS23_boxOk 30 ⟨1145, 1149, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_54 :
    ltS23_boxOk 30 ⟨1149, 1157, 32, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_55 :
    ltS23_boxOk 30 ⟨1157, 1165, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_56 :
    ltS23_boxOk 30 ⟨1165, 1173, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_57 :
    ltS23_boxOk 30 ⟨1173, 1181, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_58 :
    ltS23_boxOk 30 ⟨1181, 1189, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_59 :
    ltS23_boxOk 30 ⟨1189, 1197, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_60 :
    ltS23_boxOk 30 ⟨1197, 1205, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_61 :
    ltS23_boxOk 30 ⟨1205, 1213, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_62 :
    ltS23_boxOk 30 ⟨1213, 1221, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_63 :
    ltS23_boxOk 30 ⟨1221, 1229, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_64 :
    ltS23_boxOk 30 ⟨1229, 1237, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_65 :
    ltS23_boxOk 30 ⟨1237, 1245, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_66 :
    ltS23_boxOk 30 ⟨1245, 1253, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_67 :
    ltS23_boxOk 30 ⟨1253, 1261, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_68 :
    ltS23_boxOk 30 ⟨1261, 1269, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_69 :
    ltS23_boxOk 30 ⟨1269, 1277, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_70 :
    ltS23_boxOk 30 ⟨1277, 1285, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_71 :
    ltS23_boxOk 30 ⟨1285, 1293, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_72 :
    ltS23_boxOk 30 ⟨1293, 1301, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_73 :
    ltS23_boxOk 30 ⟨1301, 1309, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_74 :
    ltS23_boxOk 30 ⟨1309, 1317, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_75 :
    ltS23_boxOk 30 ⟨1317, 1325, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_76 :
    ltS23_boxOk 30 ⟨1325, 1341, 32, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_77 :
    ltS23_boxOk 30 ⟨1341, 1357, 32, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_78 :
    ltS23_boxOk 30 ⟨1357, 1373, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_79 :
    ltS23_boxOk 30 ⟨1373, 1389, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_80 :
    ltS23_boxOk 30 ⟨1389, 1405, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_81 :
    ltS23_boxOk 30 ⟨1405, 1421, 32, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_82 :
    ltS23_boxOk 30 ⟨1421, 1437, 32, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_83 :
    ltS23_boxOk 30 ⟨1437, 1453, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_84 :
    ltS23_boxOk 30 ⟨1453, 1469, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_85 :
    ltS23_boxOk 30 ⟨1469, 1485, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_86 :
    ltS23_boxOk 30 ⟨1485, 1501, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_87 :
    ltS23_boxOk 30 ⟨1501, 1517, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_88 :
    ltS23_boxOk 30 ⟨1517, 1533, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_89 :
    ltS23_boxOk 30 ⟨1533, 1549, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_90 :
    ltS23_boxOk 30 ⟨1549, 1565, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_91 :
    ltS23_boxOk 30 ⟨1565, 1581, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_92 :
    ltS23_boxOk 30 ⟨1581, 1597, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_93 :
    ltS23_boxOk 30 ⟨1597, 1613, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_94 :
    ltS23_boxOk 30 ⟨1613, 1629, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_95 :
    ltS23_boxOk 30 ⟨1629, 1645, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_96 :
    ltS23_boxOk 30 ⟨1645, 1677, 32, 5, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_97 :
    ltS23_boxOk 30 ⟨1677, 1709, 32, 4, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_98 :
    ltS23_boxOk 30 ⟨1709, 1741, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_99 :
    ltS23_boxOk 30 ⟨1741, 1773, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_100 :
    ltS23_boxOk 30 ⟨1773, 1805, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_101 :
    ltS23_boxOk 30 ⟨1805, 1837, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_102 :
    ltS23_boxOk 30 ⟨1837, 1869, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_103 :
    ltS23_boxOk 30 ⟨3738, 3789, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_104 :
    ltS23_boxOk 30 ⟨3789, 3840, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS23_sp30_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      30 60 1
      1197 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      30 60 1
      31 1 (ltS23_sp30_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_59 <|
  hr
private theorem ltS23_sp30_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      30 60 1
      1197 32 ltS23_sp30_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS23_sp30_104 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS23_sp30_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS23_m11 ltS23_m11Col ltS23_hsI
      30 60 1
      31 1 ltS23_sp30_boxes = true :=
  ltS23_sp30_ok_s0 <|
  ltS23_sp30_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
