/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS21Core

/-!
# Single Spin Chunk 12 for `[0.5035, 0.5040] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [26..26]` for `ltS21` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS21_sp26_0 :
    ltS21_boxOk 26 ⟨864, 865, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_1 :
    ltS21_boxOk 26 ⟨865, 866, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_2 :
    ltS21_boxOk 26 ⟨866, 867, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_3 :
    ltS21_boxOk 26 ⟨867, 868, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_4 :
    ltS21_boxOk 26 ⟨868, 869, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_5 :
    ltS21_boxOk 26 ⟨869, 870, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_6 :
    ltS21_boxOk 26 ⟨870, 871, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_7 :
    ltS21_boxOk 26 ⟨871, 873, 32, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_8 :
    ltS21_boxOk 26 ⟨873, 875, 32, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_9 :
    ltS21_boxOk 26 ⟨875, 877, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_10 :
    ltS21_boxOk 26 ⟨877, 879, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_11 :
    ltS21_boxOk 26 ⟨879, 881, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_12 :
    ltS21_boxOk 26 ⟨881, 883, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_13 :
    ltS21_boxOk 26 ⟨883, 885, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_14 :
    ltS21_boxOk 26 ⟨885, 887, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_15 :
    ltS21_boxOk 26 ⟨887, 889, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_16 :
    ltS21_boxOk 26 ⟨889, 891, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_17 :
    ltS21_boxOk 26 ⟨891, 893, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_18 :
    ltS21_boxOk 26 ⟨893, 895, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_19 :
    ltS21_boxOk 26 ⟨895, 897, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_20 :
    ltS21_boxOk 26 ⟨897, 899, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_21 :
    ltS21_boxOk 26 ⟨899, 901, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_22 :
    ltS21_boxOk 26 ⟨901, 903, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_23 :
    ltS21_boxOk 26 ⟨903, 905, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_24 :
    ltS21_boxOk 26 ⟨905, 907, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_25 :
    ltS21_boxOk 26 ⟨907, 909, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_26 :
    ltS21_boxOk 26 ⟨909, 911, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_27 :
    ltS21_boxOk 26 ⟨911, 913, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_28 :
    ltS21_boxOk 26 ⟨913, 915, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_29 :
    ltS21_boxOk 26 ⟨915, 917, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_30 :
    ltS21_boxOk 26 ⟨917, 919, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_31 :
    ltS21_boxOk 26 ⟨919, 921, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_32 :
    ltS21_boxOk 26 ⟨921, 923, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_33 :
    ltS21_boxOk 26 ⟨923, 927, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_34 :
    ltS21_boxOk 26 ⟨927, 931, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_35 :
    ltS21_boxOk 26 ⟨931, 935, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_36 :
    ltS21_boxOk 26 ⟨935, 939, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_37 :
    ltS21_boxOk 26 ⟨939, 943, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_38 :
    ltS21_boxOk 26 ⟨943, 947, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_39 :
    ltS21_boxOk 26 ⟨947, 951, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_40 :
    ltS21_boxOk 26 ⟨951, 955, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_41 :
    ltS21_boxOk 26 ⟨955, 959, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_42 :
    ltS21_boxOk 26 ⟨959, 963, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_43 :
    ltS21_boxOk 26 ⟨963, 967, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_44 :
    ltS21_boxOk 26 ⟨967, 971, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_45 :
    ltS21_boxOk 26 ⟨971, 975, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_46 :
    ltS21_boxOk 26 ⟨975, 979, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_47 :
    ltS21_boxOk 26 ⟨979, 983, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_48 :
    ltS21_boxOk 26 ⟨983, 987, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_49 :
    ltS21_boxOk 26 ⟨987, 991, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_50 :
    ltS21_boxOk 26 ⟨991, 995, 32, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_51 :
    ltS21_boxOk 26 ⟨995, 999, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_52 :
    ltS21_boxOk 26 ⟨999, 1003, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_53 :
    ltS21_boxOk 26 ⟨1003, 1007, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_54 :
    ltS21_boxOk 26 ⟨1007, 1011, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_55 :
    ltS21_boxOk 26 ⟨1011, 1015, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_56 :
    ltS21_boxOk 26 ⟨1015, 1019, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_57 :
    ltS21_boxOk 26 ⟨1019, 1023, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_58 :
    ltS21_boxOk 26 ⟨1023, 1027, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_59 :
    ltS21_boxOk 26 ⟨1027, 1031, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_60 :
    ltS21_boxOk 26 ⟨1031, 1035, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_61 :
    ltS21_boxOk 26 ⟨1035, 1043, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_62 :
    ltS21_boxOk 26 ⟨1043, 1051, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_63 :
    ltS21_boxOk 26 ⟨1051, 1059, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_64 :
    ltS21_boxOk 26 ⟨1059, 1067, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_65 :
    ltS21_boxOk 26 ⟨1067, 1075, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_66 :
    ltS21_boxOk 26 ⟨1075, 1083, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_67 :
    ltS21_boxOk 26 ⟨1083, 1091, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_68 :
    ltS21_boxOk 26 ⟨1091, 1099, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_69 :
    ltS21_boxOk 26 ⟨1099, 1107, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_70 :
    ltS21_boxOk 26 ⟨1107, 1115, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_71 :
    ltS21_boxOk 26 ⟨1115, 1123, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_72 :
    ltS21_boxOk 26 ⟨1123, 1131, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_73 :
    ltS21_boxOk 26 ⟨1131, 1139, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_74 :
    ltS21_boxOk 26 ⟨1139, 1147, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_75 :
    ltS21_boxOk 26 ⟨1147, 1155, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_76 :
    ltS21_boxOk 26 ⟨1155, 1163, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_77 :
    ltS21_boxOk 26 ⟨1163, 1171, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_78 :
    ltS21_boxOk 26 ⟨1171, 1179, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_79 :
    ltS21_boxOk 26 ⟨1179, 1187, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_80 :
    ltS21_boxOk 26 ⟨1187, 1195, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_81 :
    ltS21_boxOk 26 ⟨1195, 1203, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_82 :
    ltS21_boxOk 26 ⟨1203, 1211, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_83 :
    ltS21_boxOk 26 ⟨1211, 1227, 32, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_84 :
    ltS21_boxOk 26 ⟨1227, 1243, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_85 :
    ltS21_boxOk 26 ⟨1243, 1259, 32, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_86 :
    ltS21_boxOk 26 ⟨1259, 1275, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_87 :
    ltS21_boxOk 26 ⟨1275, 1291, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_88 :
    ltS21_boxOk 26 ⟨1291, 1307, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_89 :
    ltS21_boxOk 26 ⟨1307, 1323, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_90 :
    ltS21_boxOk 26 ⟨1323, 1339, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_91 :
    ltS21_boxOk 26 ⟨1339, 1355, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_92 :
    ltS21_boxOk 26 ⟨1355, 1371, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_93 :
    ltS21_boxOk 26 ⟨1371, 1387, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_94 :
    ltS21_boxOk 26 ⟨1387, 1403, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_95 :
    ltS21_boxOk 26 ⟨1403, 1419, 32, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_96 :
    ltS21_boxOk 26 ⟨1419, 1435, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_97 :
    ltS21_boxOk 26 ⟨1435, 1451, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_98 :
    ltS21_boxOk 26 ⟨1451, 1467, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_99 :
    ltS21_boxOk 26 ⟨1467, 1483, 32, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_100 :
    ltS21_boxOk 26 ⟨1483, 1499, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_101 :
    ltS21_boxOk 26 ⟨1499, 1515, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_102 :
    ltS21_boxOk 26 ⟨1515, 1531, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_103 :
    ltS21_boxOk 26 ⟨1531, 1563, 32, 7, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_104 :
    ltS21_boxOk 26 ⟨1563, 1595, 32, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_105 :
    ltS21_boxOk 26 ⟨1595, 1627, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_106 :
    ltS21_boxOk 26 ⟨1627, 1659, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_107 :
    ltS21_boxOk 26 ⟨1659, 1691, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_108 :
    ltS21_boxOk 26 ⟨1691, 1723, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_109 :
    ltS21_boxOk 26 ⟨1723, 1755, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_110 :
    ltS21_boxOk 26 ⟨1755, 1787, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_111 :
    ltS21_boxOk 26 ⟨1787, 1819, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_112 :
    ltS21_boxOk 26 ⟨1819, 1851, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_113 :
    ltS21_boxOk 26 ⟨1851, 1883, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_114 :
    ltS21_boxOk 26 ⟨1883, 1920, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS21_sp26_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      26 60 1
      1031 32 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      26 60 1
      27 1 (ltS21_sp26_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_59 <|
  hr
private theorem ltS21_sp26_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      26 60 1
      1031 32 ltS21_sp26_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS21_sp26_114 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS21_sp26_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS21_m11 ltS21_m11Col ltS21_hsI
      26 60 1
      27 1 ltS21_sp26_boxes = true :=
  ltS21_sp26_ok_s0 <|
  ltS21_sp26_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
