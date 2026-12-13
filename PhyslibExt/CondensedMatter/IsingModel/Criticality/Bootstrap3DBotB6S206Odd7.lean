/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S206Core

/-!
# Mixed Odd Chunk 7 for `[0.5177,0.5184]x[1.395,1.3955]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6s2_06` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2_06_od7_0 :
    b6s2_06_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_1 :
    b6s2_06_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_2 :
    b6s2_06_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_3 :
    b6s2_06_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_4 :
    b6s2_06_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_5 :
    b6s2_06_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_6 :
    b6s2_06_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_7 :
    b6s2_06_odBoxOk 7
      ⟨137, 138, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_8 :
    b6s2_06_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_9 :
    b6s2_06_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_10 :
    b6s2_06_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_11 :
    b6s2_06_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_12 :
    b6s2_06_odBoxOk 7
      ⟨280, 281, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_13 :
    b6s2_06_odBoxOk 7
      ⟨281, 282, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_14 :
    b6s2_06_odBoxOk 7
      ⟨564, 565, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_15 :
    b6s2_06_odBoxOk 7
      ⟨565, 566, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_16 :
    b6s2_06_odBoxOk 7
      ⟨566, 567, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_17 :
    b6s2_06_odBoxOk 7
      ⟨567, 568, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_18 :
    b6s2_06_odBoxOk 7
      ⟨1136, 1137, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_19 :
    b6s2_06_odBoxOk 7
      ⟨1137, 1138, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_20 :
    b6s2_06_odBoxOk 7
      ⟨1138, 1139, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_21 :
    b6s2_06_odBoxOk 7
      ⟨1139, 1141, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_22 :
    b6s2_06_odBoxOk 7
      ⟨1141, 1143, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_23 :
    b6s2_06_odBoxOk 7
      ⟨1143, 1145, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_24 :
    b6s2_06_odBoxOk 7
      ⟨1145, 1147, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_25 :
    b6s2_06_odBoxOk 7
      ⟨1147, 1151, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_26 :
    b6s2_06_odBoxOk 7
      ⟨1151, 1155, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_27 :
    b6s2_06_odBoxOk 7
      ⟨1155, 1159, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_28 :
    b6s2_06_odBoxOk 7
      ⟨1159, 1163, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_29 :
    b6s2_06_odBoxOk 7
      ⟨1163, 1171, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_30 :
    b6s2_06_odBoxOk 7
      ⟨1171, 1179, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_31 :
    b6s2_06_odBoxOk 7
      ⟨1179, 1187, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_32 :
    b6s2_06_odBoxOk 7
      ⟨1187, 1195, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_33 :
    b6s2_06_odBoxOk 7
      ⟨1195, 1203, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_34 :
    b6s2_06_odBoxOk 7
      ⟨1203, 1219, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_35 :
    b6s2_06_odBoxOk 7
      ⟨1219, 1235, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_36 :
    b6s2_06_odBoxOk 7
      ⟨1235, 1251, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_37 :
    b6s2_06_odBoxOk 7
      ⟨1251, 1267, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_38 :
    b6s2_06_odBoxOk 7
      ⟨1267, 1283, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_39 :
    b6s2_06_odBoxOk 7
      ⟨1283, 1299, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_40 :
    b6s2_06_odBoxOk 7
      ⟨1299, 1315, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_41 :
    b6s2_06_odBoxOk 7
      ⟨1315, 1347, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_42 :
    b6s2_06_odBoxOk 7
      ⟨1347, 1379, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_43 :
    b6s2_06_odBoxOk 7
      ⟨1379, 1411, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_44 :
    b6s2_06_odBoxOk 7
      ⟨1411, 1443, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_45 :
    b6s2_06_odBoxOk 7
      ⟨1443, 1475, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_46 :
    b6s2_06_odBoxOk 7
      ⟨1475, 1507, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_47 :
    b6s2_06_odBoxOk 7
      ⟨1507, 1539, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_48 :
    b6s2_06_odBoxOk 7
      ⟨1539, 1571, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_49 :
    b6s2_06_odBoxOk 7
      ⟨1571, 1603, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_50 :
    b6s2_06_odBoxOk 7
      ⟨1603, 1635, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_51 :
    b6s2_06_odBoxOk 7
      ⟨1635, 1667, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_52 :
    b6s2_06_odBoxOk 7
      ⟨1667, 1731, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_53 :
    b6s2_06_odBoxOk 7
      ⟨1731, 1795, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_54 :
    b6s2_06_odBoxOk 7
      ⟨1795, 1859, 128, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_55 :
    b6s2_06_odBoxOk 7
      ⟨1859, 1923, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_56 :
    b6s2_06_odBoxOk 7
      ⟨1923, 1987, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_57 :
    b6s2_06_odBoxOk 7
      ⟨1987, 2051, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_58 :
    b6s2_06_odBoxOk 7
      ⟨2051, 2115, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_59 :
    b6s2_06_odBoxOk 7
      ⟨2115, 2179, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_60 :
    b6s2_06_odBoxOk 7
      ⟨2179, 2243, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_61 :
    b6s2_06_odBoxOk 7
      ⟨2243, 2307, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_62 :
    b6s2_06_odBoxOk 7
      ⟨2307, 2371, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_63 :
    b6s2_06_odBoxOk 7
      ⟨2371, 2435, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_64 :
    b6s2_06_odBoxOk 7
      ⟨2435, 2499, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_65 :
    b6s2_06_odBoxOk 7
      ⟨2499, 2563, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_66 :
    b6s2_06_odBoxOk 7
      ⟨2563, 2627, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_67 :
    b6s2_06_odBoxOk 7
      ⟨2627, 2755, 128, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_68 :
    b6s2_06_odBoxOk 7
      ⟨2755, 2883, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_69 :
    b6s2_06_odBoxOk 7
      ⟨2883, 3011, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_70 :
    b6s2_06_odBoxOk 7
      ⟨3011, 3139, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_71 :
    b6s2_06_odBoxOk 7
      ⟨3139, 3267, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_72 :
    b6s2_06_odBoxOk 7
      ⟨3267, 3395, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_73 :
    b6s2_06_odBoxOk 7
      ⟨3395, 3523, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_74 :
    b6s2_06_odBoxOk 7
      ⟨3523, 3651, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_75 :
    b6s2_06_odBoxOk 7
      ⟨3651, 3779, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_76 :
    b6s2_06_odBoxOk 7
      ⟨3779, 3907, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_77 :
    b6s2_06_odBoxOk 7
      ⟨3907, 4035, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_78 :
    b6s2_06_odBoxOk 7
      ⟨4035, 4163, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_79 :
    b6s2_06_odBoxOk 7
      ⟨4163, 4291, 128, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_80 :
    b6s2_06_odBoxOk 7
      ⟨4291, 4419, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_81 :
    b6s2_06_odBoxOk 7
      ⟨4419, 4675, 128, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_82 :
    b6s2_06_odBoxOk 7
      ⟨4675, 4931, 128, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_83 :
    b6s2_06_odBoxOk 7
      ⟨4931, 5187, 128, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_84 :
    b6s2_06_odBoxOk 7
      ⟨5187, 5443, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_85 :
    b6s2_06_odBoxOk 7
      ⟨5443, 5699, 128, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_86 :
    b6s2_06_odBoxOk 7
      ⟨11398, 11843, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_87 :
    b6s2_06_odBoxOk 7
      ⟨11843, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_06_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_06_pPos b6s2_06_pNeg b6s2_06_pPosCol b6s2_06_pNegCol
      5177 5184 13950 13955 10000 7
      48 1
      2179 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_06_pPos b6s2_06_pNeg b6s2_06_pPosCol b6s2_06_pNegCol
      5177 5184 13950 13955 10000 7
      48 1
      8 1 (b6s2_06_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_59 <|
  hr
private theorem b6s2_06_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_06_pPos b6s2_06_pNeg b6s2_06_pPosCol b6s2_06_pNegCol
      5177 5184 13950 13955 10000 7
      48 1
      2179 128 b6s2_06_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_06_od7_87 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s2_06_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_06_pPos b6s2_06_pNeg b6s2_06_pPosCol b6s2_06_pNegCol
      5177 5184 13950 13955 10000 7
      48 1
      8 1 b6s2_06_od7_boxes = true :=
  b6s2_06_od7_ok_s0 <|
  b6s2_06_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
