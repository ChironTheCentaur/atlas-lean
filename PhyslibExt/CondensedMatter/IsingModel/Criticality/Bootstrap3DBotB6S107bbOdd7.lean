/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S107bbCore

/-!
# Mixed Odd Chunk 7 for `[0.518225,0.5184]x[1.3935,1.394]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6s1_07bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s1_07bb_od7_0 :
    b6s1_07bb_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_1 :
    b6s1_07bb_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_2 :
    b6s1_07bb_odBoxOk 7
      ⟨66, 67, 8, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_3 :
    b6s1_07bb_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_4 :
    b6s1_07bb_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_5 :
    b6s1_07bb_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_6 :
    b6s1_07bb_odBoxOk 7
      ⟨137, 138, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_7 :
    b6s1_07bb_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_8 :
    b6s1_07bb_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_9 :
    b6s1_07bb_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_10 :
    b6s1_07bb_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_11 :
    b6s1_07bb_odBoxOk 7
      ⟨280, 281, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_12 :
    b6s1_07bb_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_13 :
    b6s1_07bb_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_14 :
    b6s1_07bb_odBoxOk 7
      ⟨564, 565, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_15 :
    b6s1_07bb_odBoxOk 7
      ⟨1130, 1131, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_16 :
    b6s1_07bb_odBoxOk 7
      ⟨1131, 1132, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_17 :
    b6s1_07bb_odBoxOk 7
      ⟨1132, 1133, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_18 :
    b6s1_07bb_odBoxOk 7
      ⟨1133, 1134, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_19 :
    b6s1_07bb_odBoxOk 7
      ⟨1134, 1135, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_20 :
    b6s1_07bb_odBoxOk 7
      ⟨1135, 1136, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_21 :
    b6s1_07bb_odBoxOk 7
      ⟨1136, 1137, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_22 :
    b6s1_07bb_odBoxOk 7
      ⟨1137, 1139, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_23 :
    b6s1_07bb_odBoxOk 7
      ⟨1139, 1141, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_24 :
    b6s1_07bb_odBoxOk 7
      ⟨1141, 1143, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_25 :
    b6s1_07bb_odBoxOk 7
      ⟨1143, 1147, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_26 :
    b6s1_07bb_odBoxOk 7
      ⟨1147, 1151, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_27 :
    b6s1_07bb_odBoxOk 7
      ⟨1151, 1155, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_28 :
    b6s1_07bb_odBoxOk 7
      ⟨1155, 1163, 128, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_29 :
    b6s1_07bb_odBoxOk 7
      ⟨1163, 1171, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_30 :
    b6s1_07bb_odBoxOk 7
      ⟨1171, 1179, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_31 :
    b6s1_07bb_odBoxOk 7
      ⟨1179, 1187, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_32 :
    b6s1_07bb_odBoxOk 7
      ⟨1187, 1195, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_33 :
    b6s1_07bb_odBoxOk 7
      ⟨1195, 1211, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_34 :
    b6s1_07bb_odBoxOk 7
      ⟨1211, 1227, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_35 :
    b6s1_07bb_odBoxOk 7
      ⟨1227, 1243, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_36 :
    b6s1_07bb_odBoxOk 7
      ⟨1243, 1259, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_37 :
    b6s1_07bb_odBoxOk 7
      ⟨1259, 1275, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_38 :
    b6s1_07bb_odBoxOk 7
      ⟨1275, 1291, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_39 :
    b6s1_07bb_odBoxOk 7
      ⟨1291, 1323, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_40 :
    b6s1_07bb_odBoxOk 7
      ⟨1323, 1355, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_41 :
    b6s1_07bb_odBoxOk 7
      ⟨1355, 1387, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_42 :
    b6s1_07bb_odBoxOk 7
      ⟨1387, 1419, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_43 :
    b6s1_07bb_odBoxOk 7
      ⟨1419, 1451, 128, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_44 :
    b6s1_07bb_odBoxOk 7
      ⟨1451, 1483, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_45 :
    b6s1_07bb_odBoxOk 7
      ⟨1483, 1515, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_46 :
    b6s1_07bb_odBoxOk 7
      ⟨1515, 1547, 128, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_47 :
    b6s1_07bb_odBoxOk 7
      ⟨1547, 1579, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_48 :
    b6s1_07bb_odBoxOk 7
      ⟨1579, 1643, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_49 :
    b6s1_07bb_odBoxOk 7
      ⟨1643, 1707, 128, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_50 :
    b6s1_07bb_odBoxOk 7
      ⟨1707, 1771, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_51 :
    b6s1_07bb_odBoxOk 7
      ⟨1771, 1835, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_52 :
    b6s1_07bb_odBoxOk 7
      ⟨1835, 1899, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_53 :
    b6s1_07bb_odBoxOk 7
      ⟨1899, 1963, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_54 :
    b6s1_07bb_odBoxOk 7
      ⟨1963, 2027, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_55 :
    b6s1_07bb_odBoxOk 7
      ⟨2027, 2091, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_56 :
    b6s1_07bb_odBoxOk 7
      ⟨2091, 2155, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_57 :
    b6s1_07bb_odBoxOk 7
      ⟨2155, 2219, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_58 :
    b6s1_07bb_odBoxOk 7
      ⟨2219, 2283, 128, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_59 :
    b6s1_07bb_odBoxOk 7
      ⟨2283, 2347, 128, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_60 :
    b6s1_07bb_odBoxOk 7
      ⟨2347, 2411, 128, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_61 :
    b6s1_07bb_odBoxOk 7
      ⟨2411, 2539, 128, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_62 :
    b6s1_07bb_odBoxOk 7
      ⟨2539, 2667, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_63 :
    b6s1_07bb_odBoxOk 7
      ⟨2667, 2795, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_64 :
    b6s1_07bb_odBoxOk 7
      ⟨2795, 2923, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_65 :
    b6s1_07bb_odBoxOk 7
      ⟨2923, 3051, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_66 :
    b6s1_07bb_odBoxOk 7
      ⟨3051, 3179, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_67 :
    b6s1_07bb_odBoxOk 7
      ⟨3179, 3307, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_68 :
    b6s1_07bb_odBoxOk 7
      ⟨3307, 3435, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_69 :
    b6s1_07bb_odBoxOk 7
      ⟨3435, 3563, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_70 :
    b6s1_07bb_odBoxOk 7
      ⟨3563, 3691, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_71 :
    b6s1_07bb_odBoxOk 7
      ⟨3691, 3819, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_72 :
    b6s1_07bb_odBoxOk 7
      ⟨3819, 4075, 128, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_73 :
    b6s1_07bb_odBoxOk 7
      ⟨4075, 4331, 128, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_74 :
    b6s1_07bb_odBoxOk 7
      ⟨4331, 4587, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_75 :
    b6s1_07bb_odBoxOk 7
      ⟨4587, 4843, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_76 :
    b6s1_07bb_odBoxOk 7
      ⟨4843, 5099, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_77 :
    b6s1_07bb_odBoxOk 7
      ⟨5099, 5355, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_78 :
    b6s1_07bb_odBoxOk 7
      ⟨5355, 5611, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_79 :
    b6s1_07bb_odBoxOk 7
      ⟨5611, 5867, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_80 :
    b6s1_07bb_odBoxOk 7
      ⟨5867, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07bb_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 7
      48 1
      2347 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 7
      48 1
      8 1 (b6s1_07bb_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_59 <|
  hr
private theorem b6s1_07bb_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 7
      48 1
      2347 128 b6s1_07bb_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07bb_od7_80 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s1_07bb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07bb_pPos b6s1_07bb_pNeg b6s1_07bb_pPosCol b6s1_07bb_pNegCol
      20729 20736 55740 55760 40000 7
      48 1
      8 1 b6s1_07bb_od7_boxes = true :=
  b6s1_07bb_od7_ok_s0 <|
  b6s1_07bb_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
