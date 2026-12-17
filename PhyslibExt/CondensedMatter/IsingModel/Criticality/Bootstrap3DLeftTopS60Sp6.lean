/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS60Core

/-!
# Single Spin Chunk 6 for `[0.51500, 0.51530] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [14..14]` for `ltS60` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS60_sp14_0 :
    ltS60_boxOk 14 ⟨960, 961, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_1 :
    ltS60_boxOk 14 ⟨961, 963, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_2 :
    ltS60_boxOk 14 ⟨963, 965, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_3 :
    ltS60_boxOk 14 ⟨965, 967, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_4 :
    ltS60_boxOk 14 ⟨967, 969, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_5 :
    ltS60_boxOk 14 ⟨969, 971, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_6 :
    ltS60_boxOk 14 ⟨971, 973, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_7 :
    ltS60_boxOk 14 ⟨973, 975, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_8 :
    ltS60_boxOk 14 ⟨975, 977, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_9 :
    ltS60_boxOk 14 ⟨977, 979, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_10 :
    ltS60_boxOk 14 ⟨979, 981, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_11 :
    ltS60_boxOk 14 ⟨981, 983, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_12 :
    ltS60_boxOk 14 ⟨983, 985, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_13 :
    ltS60_boxOk 14 ⟨985, 987, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_14 :
    ltS60_boxOk 14 ⟨987, 989, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_15 :
    ltS60_boxOk 14 ⟨989, 991, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_16 :
    ltS60_boxOk 14 ⟨991, 993, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_17 :
    ltS60_boxOk 14 ⟨993, 997, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_18 :
    ltS60_boxOk 14 ⟨997, 1001, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_19 :
    ltS60_boxOk 14 ⟨1001, 1005, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_20 :
    ltS60_boxOk 14 ⟨1005, 1009, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_21 :
    ltS60_boxOk 14 ⟨1009, 1013, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_22 :
    ltS60_boxOk 14 ⟨1013, 1017, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_23 :
    ltS60_boxOk 14 ⟨1017, 1021, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_24 :
    ltS60_boxOk 14 ⟨1021, 1025, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_25 :
    ltS60_boxOk 14 ⟨1025, 1029, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_26 :
    ltS60_boxOk 14 ⟨1029, 1033, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_27 :
    ltS60_boxOk 14 ⟨1033, 1037, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_28 :
    ltS60_boxOk 14 ⟨1037, 1041, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_29 :
    ltS60_boxOk 14 ⟨1041, 1045, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_30 :
    ltS60_boxOk 14 ⟨1045, 1049, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_31 :
    ltS60_boxOk 14 ⟨1049, 1053, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_32 :
    ltS60_boxOk 14 ⟨1053, 1057, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_33 :
    ltS60_boxOk 14 ⟨1057, 1061, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_34 :
    ltS60_boxOk 14 ⟨1061, 1065, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_35 :
    ltS60_boxOk 14 ⟨1065, 1069, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_36 :
    ltS60_boxOk 14 ⟨1069, 1073, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_37 :
    ltS60_boxOk 14 ⟨1073, 1081, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_38 :
    ltS60_boxOk 14 ⟨1081, 1089, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_39 :
    ltS60_boxOk 14 ⟨1089, 1097, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_40 :
    ltS60_boxOk 14 ⟨1097, 1105, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_41 :
    ltS60_boxOk 14 ⟨1105, 1113, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_42 :
    ltS60_boxOk 14 ⟨1113, 1121, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_43 :
    ltS60_boxOk 14 ⟨1121, 1129, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_44 :
    ltS60_boxOk 14 ⟨1129, 1137, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_45 :
    ltS60_boxOk 14 ⟨1137, 1145, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_46 :
    ltS60_boxOk 14 ⟨1145, 1153, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_47 :
    ltS60_boxOk 14 ⟨1153, 1161, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_48 :
    ltS60_boxOk 14 ⟨1161, 1169, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_49 :
    ltS60_boxOk 14 ⟨1169, 1177, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_50 :
    ltS60_boxOk 14 ⟨1177, 1185, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_51 :
    ltS60_boxOk 14 ⟨1185, 1193, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_52 :
    ltS60_boxOk 14 ⟨1193, 1201, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_53 :
    ltS60_boxOk 14 ⟨1201, 1217, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_54 :
    ltS60_boxOk 14 ⟨1217, 1233, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_55 :
    ltS60_boxOk 14 ⟨1233, 1249, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_56 :
    ltS60_boxOk 14 ⟨1249, 1265, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_57 :
    ltS60_boxOk 14 ⟨1265, 1281, 64, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_58 :
    ltS60_boxOk 14 ⟨1281, 1297, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_59 :
    ltS60_boxOk 14 ⟨1297, 1313, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_60 :
    ltS60_boxOk 14 ⟨1313, 1329, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_61 :
    ltS60_boxOk 14 ⟨1329, 1345, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_62 :
    ltS60_boxOk 14 ⟨1345, 1361, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_63 :
    ltS60_boxOk 14 ⟨1361, 1377, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_64 :
    ltS60_boxOk 14 ⟨1377, 1393, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_65 :
    ltS60_boxOk 14 ⟨1393, 1409, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_66 :
    ltS60_boxOk 14 ⟨1409, 1425, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_67 :
    ltS60_boxOk 14 ⟨1425, 1457, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_68 :
    ltS60_boxOk 14 ⟨1457, 1489, 64, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_69 :
    ltS60_boxOk 14 ⟨1489, 1521, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_70 :
    ltS60_boxOk 14 ⟨1521, 1553, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_71 :
    ltS60_boxOk 14 ⟨1553, 1585, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_72 :
    ltS60_boxOk 14 ⟨1585, 1617, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_73 :
    ltS60_boxOk 14 ⟨1617, 1649, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_74 :
    ltS60_boxOk 14 ⟨1649, 1681, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_75 :
    ltS60_boxOk 14 ⟨1681, 1713, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_76 :
    ltS60_boxOk 14 ⟨1713, 1745, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_77 :
    ltS60_boxOk 14 ⟨1745, 1777, 64, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_78 :
    ltS60_boxOk 14 ⟨1777, 1809, 64, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_79 :
    ltS60_boxOk 14 ⟨1809, 1841, 64, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_80 :
    ltS60_boxOk 14 ⟨1841, 1905, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_81 :
    ltS60_boxOk 14 ⟨1905, 1969, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_82 :
    ltS60_boxOk 14 ⟨1969, 2033, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_83 :
    ltS60_boxOk 14 ⟨2033, 2097, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_84 :
    ltS60_boxOk 14 ⟨2097, 2161, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_85 :
    ltS60_boxOk 14 ⟨2161, 2225, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_86 :
    ltS60_boxOk 14 ⟨2225, 2289, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_87 :
    ltS60_boxOk 14 ⟨2289, 2353, 64, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_88 :
    ltS60_boxOk 14 ⟨2353, 2417, 64, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_89 :
    ltS60_boxOk 14 ⟨2417, 2481, 64, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_90 :
    ltS60_boxOk 14 ⟨2481, 2545, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_91 :
    ltS60_boxOk 14 ⟨2545, 2609, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_92 :
    ltS60_boxOk 14 ⟨2609, 2673, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_93 :
    ltS60_boxOk 14 ⟨2673, 2801, 64, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_94 :
    ltS60_boxOk 14 ⟨2801, 2929, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_95 :
    ltS60_boxOk 14 ⟨2929, 3057, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_96 :
    ltS60_boxOk 14 ⟨3057, 3185, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_97 :
    ltS60_boxOk 14 ⟨3185, 3313, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_98 :
    ltS60_boxOk 14 ⟨3313, 3441, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_99 :
    ltS60_boxOk 14 ⟨3441, 3569, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_100 :
    ltS60_boxOk 14 ⟨3569, 3697, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_101 :
    ltS60_boxOk 14 ⟨3697, 3840, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS60_sp14_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      14 60 1
      1313 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      14 60 1
      15 1 (ltS60_sp14_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_59 <|
  hr
private theorem ltS60_sp14_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      14 60 1
      1313 64 ltS60_sp14_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS60_sp14_101 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS60_sp14_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS60_m11 ltS60_m11Col ltS60_hsI
      14 60 1
      15 1 ltS60_sp14_boxes = true :=
  ltS60_sp14_ok_s0 <|
  ltS60_sp14_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
