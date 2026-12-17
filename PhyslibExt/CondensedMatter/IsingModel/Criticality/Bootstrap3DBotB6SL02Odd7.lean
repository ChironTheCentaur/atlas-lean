/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL02Core

/-!
# Mixed Odd Chunk 7 for `[0.51805,0.5184]x[1.3965,1.39675]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6sl_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sl_02_od7_0 :
    b6sl_02_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_1 :
    b6sl_02_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_2 :
    b6sl_02_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_3 :
    b6sl_02_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_4 :
    b6sl_02_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_5 :
    b6sl_02_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_6 :
    b6sl_02_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_7 :
    b6sl_02_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_8 :
    b6sl_02_odBoxOk 7
      ⟨136, 137, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_9 :
    b6sl_02_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_10 :
    b6sl_02_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_11 :
    b6sl_02_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_12 :
    b6sl_02_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_13 :
    b6sl_02_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_14 :
    b6sl_02_odBoxOk 7
      ⟨279, 280, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_15 :
    b6sl_02_odBoxOk 7
      ⟨560, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_16 :
    b6sl_02_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_17 :
    b6sl_02_odBoxOk 7
      ⟨562, 563, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_18 :
    b6sl_02_odBoxOk 7
      ⟨1126, 1127, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_19 :
    b6sl_02_odBoxOk 7
      ⟨1127, 1128, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_20 :
    b6sl_02_odBoxOk 7
      ⟨1128, 1129, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_21 :
    b6sl_02_odBoxOk 7
      ⟨1129, 1130, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_22 :
    b6sl_02_odBoxOk 7
      ⟨1130, 1131, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_23 :
    b6sl_02_odBoxOk 7
      ⟨1131, 1132, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_24 :
    b6sl_02_odBoxOk 7
      ⟨1132, 1133, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_25 :
    b6sl_02_odBoxOk 7
      ⟨1133, 1135, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_26 :
    b6sl_02_odBoxOk 7
      ⟨1135, 1137, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_27 :
    b6sl_02_odBoxOk 7
      ⟨1137, 1139, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_28 :
    b6sl_02_odBoxOk 7
      ⟨1139, 1143, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_29 :
    b6sl_02_odBoxOk 7
      ⟨1143, 1147, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_30 :
    b6sl_02_odBoxOk 7
      ⟨1147, 1151, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_31 :
    b6sl_02_odBoxOk 7
      ⟨1151, 1155, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_32 :
    b6sl_02_odBoxOk 7
      ⟨1155, 1163, 128, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_33 :
    b6sl_02_odBoxOk 7
      ⟨1163, 1171, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_34 :
    b6sl_02_odBoxOk 7
      ⟨1171, 1179, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_35 :
    b6sl_02_odBoxOk 7
      ⟨1179, 1187, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_36 :
    b6sl_02_odBoxOk 7
      ⟨1187, 1195, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_37 :
    b6sl_02_odBoxOk 7
      ⟨1195, 1203, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_38 :
    b6sl_02_odBoxOk 7
      ⟨1203, 1219, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_39 :
    b6sl_02_odBoxOk 7
      ⟨1219, 1235, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_40 :
    b6sl_02_odBoxOk 7
      ⟨1235, 1251, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_41 :
    b6sl_02_odBoxOk 7
      ⟨1251, 1267, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_42 :
    b6sl_02_odBoxOk 7
      ⟨1267, 1283, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_43 :
    b6sl_02_odBoxOk 7
      ⟨1283, 1299, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_44 :
    b6sl_02_odBoxOk 7
      ⟨1299, 1315, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_45 :
    b6sl_02_odBoxOk 7
      ⟨1315, 1347, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_46 :
    b6sl_02_odBoxOk 7
      ⟨1347, 1379, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_47 :
    b6sl_02_odBoxOk 7
      ⟨1379, 1411, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_48 :
    b6sl_02_odBoxOk 7
      ⟨1411, 1443, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_49 :
    b6sl_02_odBoxOk 7
      ⟨1443, 1475, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_50 :
    b6sl_02_odBoxOk 7
      ⟨1475, 1507, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_51 :
    b6sl_02_odBoxOk 7
      ⟨1507, 1539, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_52 :
    b6sl_02_odBoxOk 7
      ⟨1539, 1571, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_53 :
    b6sl_02_odBoxOk 7
      ⟨1571, 1603, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_54 :
    b6sl_02_odBoxOk 7
      ⟨1603, 1635, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_55 :
    b6sl_02_odBoxOk 7
      ⟨1635, 1667, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_56 :
    b6sl_02_odBoxOk 7
      ⟨1667, 1699, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_57 :
    b6sl_02_odBoxOk 7
      ⟨1699, 1763, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_58 :
    b6sl_02_odBoxOk 7
      ⟨1763, 1827, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_59 :
    b6sl_02_odBoxOk 7
      ⟨1827, 1891, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_60 :
    b6sl_02_odBoxOk 7
      ⟨1891, 1955, 128, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_61 :
    b6sl_02_odBoxOk 7
      ⟨1955, 2019, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_62 :
    b6sl_02_odBoxOk 7
      ⟨2019, 2083, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_63 :
    b6sl_02_odBoxOk 7
      ⟨2083, 2147, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_64 :
    b6sl_02_odBoxOk 7
      ⟨2147, 2211, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_65 :
    b6sl_02_odBoxOk 7
      ⟨2211, 2275, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_66 :
    b6sl_02_odBoxOk 7
      ⟨2275, 2339, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_67 :
    b6sl_02_odBoxOk 7
      ⟨2339, 2403, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_68 :
    b6sl_02_odBoxOk 7
      ⟨2403, 2467, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_69 :
    b6sl_02_odBoxOk 7
      ⟨2467, 2531, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_70 :
    b6sl_02_odBoxOk 7
      ⟨2531, 2595, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_71 :
    b6sl_02_odBoxOk 7
      ⟨2595, 2659, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_72 :
    b6sl_02_odBoxOk 7
      ⟨2659, 2787, 128, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_73 :
    b6sl_02_odBoxOk 7
      ⟨2787, 2915, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_74 :
    b6sl_02_odBoxOk 7
      ⟨2915, 3043, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_75 :
    b6sl_02_odBoxOk 7
      ⟨3043, 3171, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_76 :
    b6sl_02_odBoxOk 7
      ⟨3171, 3299, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_77 :
    b6sl_02_odBoxOk 7
      ⟨3299, 3427, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_78 :
    b6sl_02_odBoxOk 7
      ⟨3427, 3555, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_79 :
    b6sl_02_odBoxOk 7
      ⟨3555, 3683, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_80 :
    b6sl_02_odBoxOk 7
      ⟨3683, 3811, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_81 :
    b6sl_02_odBoxOk 7
      ⟨3811, 3939, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_82 :
    b6sl_02_odBoxOk 7
      ⟨3939, 4067, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_83 :
    b6sl_02_odBoxOk 7
      ⟨4067, 4195, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_84 :
    b6sl_02_odBoxOk 7
      ⟨4195, 4451, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_85 :
    b6sl_02_odBoxOk 7
      ⟨4451, 4707, 128, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_86 :
    b6sl_02_odBoxOk 7
      ⟨4707, 4963, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_87 :
    b6sl_02_odBoxOk 7
      ⟨4963, 5219, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_88 :
    b6sl_02_odBoxOk 7
      ⟨5219, 5475, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_89 :
    b6sl_02_odBoxOk 7
      ⟨5475, 5731, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_90 :
    b6sl_02_odBoxOk 7
      ⟨11462, 11875, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_91 :
    b6sl_02_odBoxOk 7
      ⟨11875, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_02_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 7
      48 1
      1891 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 7
      48 1
      8 1 (b6sl_02_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_59 <|
  hr
private theorem b6sl_02_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 7
      48 1
      1891 128 b6sl_02_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_02_od7_91 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sl_02_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_02_pPos b6sl_02_pNeg b6sl_02_pPosCol b6sl_02_pNegCol
      10361 10368 27930 27935 20000 7
      48 1
      8 1 b6sl_02_od7_boxes = true :=
  b6sl_02_od7_ok_s0 <|
  b6sl_02_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
