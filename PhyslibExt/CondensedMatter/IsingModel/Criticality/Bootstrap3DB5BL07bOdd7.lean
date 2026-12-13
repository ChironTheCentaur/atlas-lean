/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL07bCore

/-!
# Mixed Odd Chunk 7 for `[0.51805,0.5184]x[1.386313,1.38725]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b5bl_07b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_07b_od7_0 :
    b5bl_07b_odBoxOk 7
      ⟨128, 129, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_1 :
    b5bl_07b_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_2 :
    b5bl_07b_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_3 :
    b5bl_07b_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_4 :
    b5bl_07b_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_5 :
    b5bl_07b_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_6 :
    b5bl_07b_odBoxOk 7
      ⟨134, 135, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_7 :
    b5bl_07b_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_8 :
    b5bl_07b_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_9 :
    b5bl_07b_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_10 :
    b5bl_07b_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_11 :
    b5bl_07b_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_12 :
    b5bl_07b_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_13 :
    b5bl_07b_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_14 :
    b5bl_07b_odBoxOk 7
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_15 :
    b5bl_07b_odBoxOk 7
      ⟨279, 280, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_16 :
    b5bl_07b_odBoxOk 7
      ⟨560, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_17 :
    b5bl_07b_odBoxOk 7
      ⟨561, 562, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_18 :
    b5bl_07b_odBoxOk 7
      ⟨562, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_19 :
    b5bl_07b_odBoxOk 7
      ⟨563, 564, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_20 :
    b5bl_07b_odBoxOk 7
      ⟨564, 565, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_21 :
    b5bl_07b_odBoxOk 7
      ⟨1130, 1131, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_22 :
    b5bl_07b_odBoxOk 7
      ⟨1131, 1132, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_23 :
    b5bl_07b_odBoxOk 7
      ⟨1132, 1133, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_24 :
    b5bl_07b_odBoxOk 7
      ⟨1133, 1134, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_25 :
    b5bl_07b_odBoxOk 7
      ⟨1134, 1135, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_26 :
    b5bl_07b_odBoxOk 7
      ⟨1135, 1137, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_27 :
    b5bl_07b_odBoxOk 7
      ⟨1137, 1139, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_28 :
    b5bl_07b_odBoxOk 7
      ⟨1139, 1141, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_29 :
    b5bl_07b_odBoxOk 7
      ⟨1141, 1143, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_30 :
    b5bl_07b_odBoxOk 7
      ⟨1143, 1145, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_31 :
    b5bl_07b_odBoxOk 7
      ⟨1145, 1149, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_32 :
    b5bl_07b_odBoxOk 7
      ⟨1149, 1153, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_33 :
    b5bl_07b_odBoxOk 7
      ⟨1153, 1157, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_34 :
    b5bl_07b_odBoxOk 7
      ⟨1157, 1161, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_35 :
    b5bl_07b_odBoxOk 7
      ⟨1161, 1165, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_36 :
    b5bl_07b_odBoxOk 7
      ⟨1165, 1173, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_37 :
    b5bl_07b_odBoxOk 7
      ⟨1173, 1181, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_38 :
    b5bl_07b_odBoxOk 7
      ⟨1181, 1189, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_39 :
    b5bl_07b_odBoxOk 7
      ⟨1189, 1197, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_40 :
    b5bl_07b_odBoxOk 7
      ⟨1197, 1205, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_41 :
    b5bl_07b_odBoxOk 7
      ⟨1205, 1213, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_42 :
    b5bl_07b_odBoxOk 7
      ⟨1213, 1221, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_43 :
    b5bl_07b_odBoxOk 7
      ⟨1221, 1237, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_44 :
    b5bl_07b_odBoxOk 7
      ⟨1237, 1253, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_45 :
    b5bl_07b_odBoxOk 7
      ⟨1253, 1269, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_46 :
    b5bl_07b_odBoxOk 7
      ⟨1269, 1285, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_47 :
    b5bl_07b_odBoxOk 7
      ⟨1285, 1301, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_48 :
    b5bl_07b_odBoxOk 7
      ⟨1301, 1317, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_49 :
    b5bl_07b_odBoxOk 7
      ⟨1317, 1333, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_50 :
    b5bl_07b_odBoxOk 7
      ⟨1333, 1349, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_51 :
    b5bl_07b_odBoxOk 7
      ⟨1349, 1381, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_52 :
    b5bl_07b_odBoxOk 7
      ⟨1381, 1413, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_53 :
    b5bl_07b_odBoxOk 7
      ⟨1413, 1445, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_54 :
    b5bl_07b_odBoxOk 7
      ⟨1445, 1477, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_55 :
    b5bl_07b_odBoxOk 7
      ⟨1477, 1509, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_56 :
    b5bl_07b_odBoxOk 7
      ⟨1509, 1541, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_57 :
    b5bl_07b_odBoxOk 7
      ⟨1541, 1573, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_58 :
    b5bl_07b_odBoxOk 7
      ⟨1573, 1605, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_59 :
    b5bl_07b_odBoxOk 7
      ⟨1605, 1637, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_60 :
    b5bl_07b_odBoxOk 7
      ⟨1637, 1669, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_61 :
    b5bl_07b_odBoxOk 7
      ⟨1669, 1701, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_62 :
    b5bl_07b_odBoxOk 7
      ⟨1701, 1733, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_63 :
    b5bl_07b_odBoxOk 7
      ⟨1733, 1765, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_64 :
    b5bl_07b_odBoxOk 7
      ⟨1765, 1829, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_65 :
    b5bl_07b_odBoxOk 7
      ⟨1829, 1893, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_66 :
    b5bl_07b_odBoxOk 7
      ⟨1893, 1957, 128, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_67 :
    b5bl_07b_odBoxOk 7
      ⟨1957, 2021, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_68 :
    b5bl_07b_odBoxOk 7
      ⟨2021, 2085, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_69 :
    b5bl_07b_odBoxOk 7
      ⟨2085, 2149, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_70 :
    b5bl_07b_odBoxOk 7
      ⟨2149, 2213, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_71 :
    b5bl_07b_odBoxOk 7
      ⟨2213, 2277, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_72 :
    b5bl_07b_odBoxOk 7
      ⟨2277, 2341, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_73 :
    b5bl_07b_odBoxOk 7
      ⟨2341, 2405, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_74 :
    b5bl_07b_odBoxOk 7
      ⟨2405, 2469, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_75 :
    b5bl_07b_odBoxOk 7
      ⟨2469, 2533, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_76 :
    b5bl_07b_odBoxOk 7
      ⟨2533, 2597, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_77 :
    b5bl_07b_odBoxOk 7
      ⟨2597, 2661, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_78 :
    b5bl_07b_odBoxOk 7
      ⟨2661, 2789, 128, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_79 :
    b5bl_07b_odBoxOk 7
      ⟨2789, 2917, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_80 :
    b5bl_07b_odBoxOk 7
      ⟨2917, 3045, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_81 :
    b5bl_07b_odBoxOk 7
      ⟨3045, 3173, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_82 :
    b5bl_07b_odBoxOk 7
      ⟨3173, 3301, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_83 :
    b5bl_07b_odBoxOk 7
      ⟨3301, 3429, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_84 :
    b5bl_07b_odBoxOk 7
      ⟨3429, 3557, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_85 :
    b5bl_07b_odBoxOk 7
      ⟨3557, 3685, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_86 :
    b5bl_07b_odBoxOk 7
      ⟨3685, 3813, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_87 :
    b5bl_07b_odBoxOk 7
      ⟨3813, 3941, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_88 :
    b5bl_07b_odBoxOk 7
      ⟨3941, 4197, 128, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_89 :
    b5bl_07b_odBoxOk 7
      ⟨4197, 4453, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_90 :
    b5bl_07b_odBoxOk 7
      ⟨4453, 4709, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_91 :
    b5bl_07b_odBoxOk 7
      ⟨4709, 4965, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_92 :
    b5bl_07b_odBoxOk 7
      ⟨4965, 5221, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_93 :
    b5bl_07b_odBoxOk 7
      ⟨5221, 5477, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_94 :
    b5bl_07b_odBoxOk 7
      ⟨5477, 5733, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_95 :
    b5bl_07b_odBoxOk 7
      ⟨5733, 6144, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_07b_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_07b_pPos b5bl_07b_pNeg b5bl_07b_pPosCol b5bl_07b_pNegCol
      41444 41472 110905 110980 80000 7
      48 1
      1637 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_07b_pPos b5bl_07b_pNeg b5bl_07b_pPosCol b5bl_07b_pNegCol
      41444 41472 110905 110980 80000 7
      48 1
      8 1 (b5bl_07b_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_59 <|
  hr
private theorem b5bl_07b_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_07b_pPos b5bl_07b_pNeg b5bl_07b_pPosCol b5bl_07b_pNegCol
      41444 41472 110905 110980 80000 7
      48 1
      1637 128 b5bl_07b_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_07b_od7_95 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bl_07b_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_07b_pPos b5bl_07b_pNeg b5bl_07b_pPosCol b5bl_07b_pNegCol
      41444 41472 110905 110980 80000 7
      48 1
      8 1 b5bl_07b_od7_boxes = true :=
  b5bl_07b_od7_ok_s0 <|
  b5bl_07b_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
