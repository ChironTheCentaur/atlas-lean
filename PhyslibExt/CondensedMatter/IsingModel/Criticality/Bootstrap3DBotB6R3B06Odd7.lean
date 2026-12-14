/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3B06Core

/-!
# Mixed Odd Chunk 7 for `[0.51805,0.5184]x[1.3985,1.39875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6r3b_06` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3b_06_od7_0 :
    b6r3b_06_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_1 :
    b6r3b_06_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_2 :
    b6r3b_06_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_3 :
    b6r3b_06_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_4 :
    b6r3b_06_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_5 :
    b6r3b_06_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_6 :
    b6r3b_06_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_7 :
    b6r3b_06_odBoxOk 7
      ⟨137, 138, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_8 :
    b6r3b_06_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_9 :
    b6r3b_06_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_10 :
    b6r3b_06_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_11 :
    b6r3b_06_odBoxOk 7
      ⟨279, 280, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_12 :
    b6r3b_06_odBoxOk 7
      ⟨560, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_13 :
    b6r3b_06_odBoxOk 7
      ⟨561, 562, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_14 :
    b6r3b_06_odBoxOk 7
      ⟨562, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_15 :
    b6r3b_06_odBoxOk 7
      ⟨563, 564, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_16 :
    b6r3b_06_odBoxOk 7
      ⟨1128, 1129, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_17 :
    b6r3b_06_odBoxOk 7
      ⟨1129, 1130, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_18 :
    b6r3b_06_odBoxOk 7
      ⟨1130, 1131, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_19 :
    b6r3b_06_odBoxOk 7
      ⟨1131, 1132, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_20 :
    b6r3b_06_odBoxOk 7
      ⟨1132, 1133, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_21 :
    b6r3b_06_odBoxOk 7
      ⟨1133, 1135, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_22 :
    b6r3b_06_odBoxOk 7
      ⟨1135, 1137, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_23 :
    b6r3b_06_odBoxOk 7
      ⟨1137, 1139, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_24 :
    b6r3b_06_odBoxOk 7
      ⟨1139, 1143, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_25 :
    b6r3b_06_odBoxOk 7
      ⟨1143, 1147, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_26 :
    b6r3b_06_odBoxOk 7
      ⟨1147, 1151, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_27 :
    b6r3b_06_odBoxOk 7
      ⟨1151, 1155, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_28 :
    b6r3b_06_odBoxOk 7
      ⟨1155, 1163, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_29 :
    b6r3b_06_odBoxOk 7
      ⟨1163, 1171, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_30 :
    b6r3b_06_odBoxOk 7
      ⟨1171, 1179, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_31 :
    b6r3b_06_odBoxOk 7
      ⟨1179, 1187, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_32 :
    b6r3b_06_odBoxOk 7
      ⟨1187, 1195, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_33 :
    b6r3b_06_odBoxOk 7
      ⟨1195, 1211, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_34 :
    b6r3b_06_odBoxOk 7
      ⟨1211, 1227, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_35 :
    b6r3b_06_odBoxOk 7
      ⟨1227, 1243, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_36 :
    b6r3b_06_odBoxOk 7
      ⟨1243, 1259, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_37 :
    b6r3b_06_odBoxOk 7
      ⟨1259, 1275, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_38 :
    b6r3b_06_odBoxOk 7
      ⟨1275, 1291, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_39 :
    b6r3b_06_odBoxOk 7
      ⟨1291, 1323, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_40 :
    b6r3b_06_odBoxOk 7
      ⟨1323, 1355, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_41 :
    b6r3b_06_odBoxOk 7
      ⟨1355, 1387, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_42 :
    b6r3b_06_odBoxOk 7
      ⟨1387, 1419, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_43 :
    b6r3b_06_odBoxOk 7
      ⟨1419, 1451, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_44 :
    b6r3b_06_odBoxOk 7
      ⟨1451, 1483, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_45 :
    b6r3b_06_odBoxOk 7
      ⟨1483, 1515, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_46 :
    b6r3b_06_odBoxOk 7
      ⟨1515, 1547, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_47 :
    b6r3b_06_odBoxOk 7
      ⟨1547, 1579, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_48 :
    b6r3b_06_odBoxOk 7
      ⟨1579, 1611, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_49 :
    b6r3b_06_odBoxOk 7
      ⟨1611, 1675, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_50 :
    b6r3b_06_odBoxOk 7
      ⟨1675, 1739, 128, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_51 :
    b6r3b_06_odBoxOk 7
      ⟨1739, 1803, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_52 :
    b6r3b_06_odBoxOk 7
      ⟨1803, 1867, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_53 :
    b6r3b_06_odBoxOk 7
      ⟨1867, 1931, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_54 :
    b6r3b_06_odBoxOk 7
      ⟨1931, 1995, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_55 :
    b6r3b_06_odBoxOk 7
      ⟨1995, 2059, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_56 :
    b6r3b_06_odBoxOk 7
      ⟨2059, 2123, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_57 :
    b6r3b_06_odBoxOk 7
      ⟨2123, 2187, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_58 :
    b6r3b_06_odBoxOk 7
      ⟨2187, 2251, 128, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_59 :
    b6r3b_06_odBoxOk 7
      ⟨2251, 2315, 128, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_60 :
    b6r3b_06_odBoxOk 7
      ⟨2315, 2379, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_61 :
    b6r3b_06_odBoxOk 7
      ⟨2379, 2443, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_62 :
    b6r3b_06_odBoxOk 7
      ⟨2443, 2507, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_63 :
    b6r3b_06_odBoxOk 7
      ⟨2507, 2571, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_64 :
    b6r3b_06_odBoxOk 7
      ⟨2571, 2699, 128, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_65 :
    b6r3b_06_odBoxOk 7
      ⟨2699, 2827, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_66 :
    b6r3b_06_odBoxOk 7
      ⟨2827, 2955, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_67 :
    b6r3b_06_odBoxOk 7
      ⟨2955, 3083, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_68 :
    b6r3b_06_odBoxOk 7
      ⟨3083, 3211, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_69 :
    b6r3b_06_odBoxOk 7
      ⟨3211, 3339, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_70 :
    b6r3b_06_odBoxOk 7
      ⟨3339, 3467, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_71 :
    b6r3b_06_odBoxOk 7
      ⟨3467, 3595, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_72 :
    b6r3b_06_odBoxOk 7
      ⟨3595, 3723, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_73 :
    b6r3b_06_odBoxOk 7
      ⟨3723, 3851, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_74 :
    b6r3b_06_odBoxOk 7
      ⟨3851, 3979, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_75 :
    b6r3b_06_odBoxOk 7
      ⟨3979, 4107, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_76 :
    b6r3b_06_odBoxOk 7
      ⟨4107, 4363, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_77 :
    b6r3b_06_odBoxOk 7
      ⟨4363, 4619, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_78 :
    b6r3b_06_odBoxOk 7
      ⟨4619, 4875, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_79 :
    b6r3b_06_odBoxOk 7
      ⟨4875, 5131, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_80 :
    b6r3b_06_odBoxOk 7
      ⟨5131, 5387, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_81 :
    b6r3b_06_odBoxOk 7
      ⟨5387, 5643, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_82 :
    b6r3b_06_odBoxOk 7
      ⟨11286, 11787, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_83 :
    b6r3b_06_odBoxOk 7
      ⟨11787, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_06_pPos b6r3b_06_pNeg b6r3b_06_pPosCol b6r3b_06_pNegCol
      10361 10368 27970 27975 20000 7
      48 1
      2315 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_06_pPos b6r3b_06_pNeg b6r3b_06_pPosCol b6r3b_06_pNegCol
      10361 10368 27970 27975 20000 7
      48 1
      8 1 (b6r3b_06_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_59 <|
  hr
private theorem b6r3b_06_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_06_pPos b6r3b_06_pNeg b6r3b_06_pPosCol b6r3b_06_pNegCol
      10361 10368 27970 27975 20000 7
      48 1
      2315 128 b6r3b_06_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od7_83 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r3b_06_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_06_pPos b6r3b_06_pNeg b6r3b_06_pPosCol b6r3b_06_pNegCol
      10361 10368 27970 27975 20000 7
      48 1
      8 1 b6r3b_06_od7_boxes = true :=
  b6r3b_06_od7_ok_s0 <|
  b6r3b_06_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
