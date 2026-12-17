/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS32Core

/-!
# Single Spin Chunk 2 for `[0.5085, 0.5089] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS32` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS32_sp6_0 :
    ltS32_boxOk 6 ⟨896, 897, 128, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_1 :
    ltS32_boxOk 6 ⟨897, 898, 128, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_2 :
    ltS32_boxOk 6 ⟨898, 899, 128, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_3 :
    ltS32_boxOk 6 ⟨1798, 1799, 256, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_4 :
    ltS32_boxOk 6 ⟨1799, 1800, 256, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_5 :
    ltS32_boxOk 6 ⟨1800, 1801, 256, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_6 :
    ltS32_boxOk 6 ⟨1801, 1802, 256, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_7 :
    ltS32_boxOk 6 ⟨901, 902, 128, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_8 :
    ltS32_boxOk 6 ⟨902, 903, 128, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_9 :
    ltS32_boxOk 6 ⟨903, 905, 128, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_10 :
    ltS32_boxOk 6 ⟨905, 907, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_11 :
    ltS32_boxOk 6 ⟨907, 909, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_12 :
    ltS32_boxOk 6 ⟨909, 913, 128, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_13 :
    ltS32_boxOk 6 ⟨913, 917, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_14 :
    ltS32_boxOk 6 ⟨917, 921, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_15 :
    ltS32_boxOk 6 ⟨921, 925, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_16 :
    ltS32_boxOk 6 ⟨925, 929, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_17 :
    ltS32_boxOk 6 ⟨929, 937, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_18 :
    ltS32_boxOk 6 ⟨937, 945, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_19 :
    ltS32_boxOk 6 ⟨945, 953, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_20 :
    ltS32_boxOk 6 ⟨953, 961, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_21 :
    ltS32_boxOk 6 ⟨961, 969, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_22 :
    ltS32_boxOk 6 ⟨969, 977, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_23 :
    ltS32_boxOk 6 ⟨977, 985, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_24 :
    ltS32_boxOk 6 ⟨985, 993, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_25 :
    ltS32_boxOk 6 ⟨993, 1001, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_26 :
    ltS32_boxOk 6 ⟨1001, 1017, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_27 :
    ltS32_boxOk 6 ⟨1017, 1033, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_28 :
    ltS32_boxOk 6 ⟨1033, 1049, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_29 :
    ltS32_boxOk 6 ⟨1049, 1065, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_30 :
    ltS32_boxOk 6 ⟨1065, 1081, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_31 :
    ltS32_boxOk 6 ⟨1081, 1097, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_32 :
    ltS32_boxOk 6 ⟨1097, 1113, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_33 :
    ltS32_boxOk 6 ⟨1113, 1129, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_34 :
    ltS32_boxOk 6 ⟨1129, 1145, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_35 :
    ltS32_boxOk 6 ⟨1145, 1161, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_36 :
    ltS32_boxOk 6 ⟨1161, 1177, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_37 :
    ltS32_boxOk 6 ⟨1177, 1193, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_38 :
    ltS32_boxOk 6 ⟨1193, 1209, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_39 :
    ltS32_boxOk 6 ⟨1209, 1225, 128, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_40 :
    ltS32_boxOk 6 ⟨1225, 1241, 128, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_41 :
    ltS32_boxOk 6 ⟨1241, 1257, 128, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_42 :
    ltS32_boxOk 6 ⟨1257, 1273, 128, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_43 :
    ltS32_boxOk 6 ⟨1273, 1289, 128, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_44 :
    ltS32_boxOk 6 ⟨1289, 1305, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_45 :
    ltS32_boxOk 6 ⟨1305, 1321, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_46 :
    ltS32_boxOk 6 ⟨1321, 1337, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_47 :
    ltS32_boxOk 6 ⟨1337, 1353, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_48 :
    ltS32_boxOk 6 ⟨1353, 1369, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_49 :
    ltS32_boxOk 6 ⟨1369, 1401, 128, 31, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_50 :
    ltS32_boxOk 6 ⟨1401, 1433, 128, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_51 :
    ltS32_boxOk 6 ⟨1433, 1465, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_52 :
    ltS32_boxOk 6 ⟨1465, 1497, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_53 :
    ltS32_boxOk 6 ⟨1497, 1529, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_54 :
    ltS32_boxOk 6 ⟨1529, 1561, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_55 :
    ltS32_boxOk 6 ⟨1561, 1593, 128, 30, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_56 :
    ltS32_boxOk 6 ⟨1593, 1625, 128, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_57 :
    ltS32_boxOk 6 ⟨1625, 1657, 128, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_58 :
    ltS32_boxOk 6 ⟨1657, 1689, 128, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_59 :
    ltS32_boxOk 6 ⟨1689, 1721, 128, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_60 :
    ltS32_boxOk 6 ⟨1721, 1785, 128, 30, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_61 :
    ltS32_boxOk 6 ⟨1785, 1849, 128, 30, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_62 :
    ltS32_boxOk 6 ⟨1849, 1913, 128, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_63 :
    ltS32_boxOk 6 ⟨1913, 1977, 128, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_64 :
    ltS32_boxOk 6 ⟨1977, 2041, 128, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_65 :
    ltS32_boxOk 6 ⟨2041, 2105, 128, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_66 :
    ltS32_boxOk 6 ⟨2105, 2169, 128, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_67 :
    ltS32_boxOk 6 ⟨2169, 2233, 128, 28, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_68 :
    ltS32_boxOk 6 ⟨2233, 2297, 128, 28, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_69 :
    ltS32_boxOk 6 ⟨2297, 2361, 128, 28, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_70 :
    ltS32_boxOk 6 ⟨2361, 2425, 128, 27, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_71 :
    ltS32_boxOk 6 ⟨2425, 2553, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_72 :
    ltS32_boxOk 6 ⟨2553, 2681, 128, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_73 :
    ltS32_boxOk 6 ⟨2681, 2809, 128, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_74 :
    ltS32_boxOk 6 ⟨2809, 2937, 128, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_75 :
    ltS32_boxOk 6 ⟨2937, 3065, 128, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_76 :
    ltS32_boxOk 6 ⟨3065, 3193, 128, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_77 :
    ltS32_boxOk 6 ⟨3193, 3321, 128, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_78 :
    ltS32_boxOk 6 ⟨3321, 3449, 128, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_79 :
    ltS32_boxOk 6 ⟨3449, 3577, 128, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_80 :
    ltS32_boxOk 6 ⟨3577, 3705, 128, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_81 :
    ltS32_boxOk 6 ⟨3705, 3833, 128, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_82 :
    ltS32_boxOk 6 ⟨3833, 3961, 128, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_83 :
    ltS32_boxOk 6 ⟨3961, 4089, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_84 :
    ltS32_boxOk 6 ⟨4089, 4345, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_85 :
    ltS32_boxOk 6 ⟨4345, 4601, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_86 :
    ltS32_boxOk 6 ⟨4601, 4857, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_87 :
    ltS32_boxOk 6 ⟨4857, 5113, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_88 :
    ltS32_boxOk 6 ⟨5113, 5369, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_89 :
    ltS32_boxOk 6 ⟨5369, 5625, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_90 :
    ltS32_boxOk 6 ⟨5625, 5881, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_91 :
    ltS32_boxOk 6 ⟨5881, 6137, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_92 :
    ltS32_boxOk 6 ⟨6137, 6393, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_93 :
    ltS32_boxOk 6 ⟨6393, 6649, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_94 :
    ltS32_boxOk 6 ⟨6649, 6905, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_95 :
    ltS32_boxOk 6 ⟨6905, 7161, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_96 :
    ltS32_boxOk 6 ⟨7161, 7417, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_97 :
    ltS32_boxOk 6 ⟨7417, 7929, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_98 :
    ltS32_boxOk 6 ⟨7929, 8441, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_99 :
    ltS32_boxOk 6 ⟨16882, 17657, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_100 :
    ltS32_boxOk 6 ⟨17657, 18432, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS32_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      6 72 1
      1721 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      6 72 1
      7 1 (ltS32_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_59 <|
  hr
private theorem ltS32_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      6 72 1
      1721 128 ltS32_sp6_boxes_c1 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS32_sp6_100 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS32_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS32_m11 ltS32_m11Col ltS32_hsI
      6 72 1
      7 1 ltS32_sp6_boxes = true :=
  ltS32_sp6_ok_s0 <|
  ltS32_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
