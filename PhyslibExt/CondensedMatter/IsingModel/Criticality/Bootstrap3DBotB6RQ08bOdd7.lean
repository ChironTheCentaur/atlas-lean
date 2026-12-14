/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RQ08bCore

/-!
# Mixed Odd Chunk 7 for `[0.517525,0.5177]x[1.3964,1.3966]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6rq_08b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rq_08b_od7_0 :
    b6rq_08b_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_1 :
    b6rq_08b_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_2 :
    b6rq_08b_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_3 :
    b6rq_08b_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_4 :
    b6rq_08b_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_5 :
    b6rq_08b_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_6 :
    b6rq_08b_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_7 :
    b6rq_08b_odBoxOk 7
      ⟨137, 138, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_8 :
    b6rq_08b_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_9 :
    b6rq_08b_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_10 :
    b6rq_08b_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_11 :
    b6rq_08b_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_12 :
    b6rq_08b_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_13 :
    b6rq_08b_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_14 :
    b6rq_08b_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_15 :
    b6rq_08b_odBoxOk 7
      ⟨564, 565, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_16 :
    b6rq_08b_odBoxOk 7
      ⟨1130, 1131, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_17 :
    b6rq_08b_odBoxOk 7
      ⟨1131, 1132, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_18 :
    b6rq_08b_odBoxOk 7
      ⟨1132, 1133, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_19 :
    b6rq_08b_odBoxOk 7
      ⟨1133, 1134, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_20 :
    b6rq_08b_odBoxOk 7
      ⟨1134, 1135, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_21 :
    b6rq_08b_odBoxOk 7
      ⟨1135, 1136, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_22 :
    b6rq_08b_odBoxOk 7
      ⟨568, 569, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_23 :
    b6rq_08b_odBoxOk 7
      ⟨569, 570, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_24 :
    b6rq_08b_odBoxOk 7
      ⟨570, 571, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_25 :
    b6rq_08b_odBoxOk 7
      ⟨571, 573, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_26 :
    b6rq_08b_odBoxOk 7
      ⟨573, 575, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_27 :
    b6rq_08b_odBoxOk 7
      ⟨575, 577, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_28 :
    b6rq_08b_odBoxOk 7
      ⟨577, 579, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_29 :
    b6rq_08b_odBoxOk 7
      ⟨579, 583, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_30 :
    b6rq_08b_odBoxOk 7
      ⟨583, 587, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_31 :
    b6rq_08b_odBoxOk 7
      ⟨587, 591, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_32 :
    b6rq_08b_odBoxOk 7
      ⟨591, 595, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_33 :
    b6rq_08b_odBoxOk 7
      ⟨595, 599, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_34 :
    b6rq_08b_odBoxOk 7
      ⟨599, 607, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_35 :
    b6rq_08b_odBoxOk 7
      ⟨607, 615, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_36 :
    b6rq_08b_odBoxOk 7
      ⟨615, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_37 :
    b6rq_08b_odBoxOk 7
      ⟨623, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_38 :
    b6rq_08b_odBoxOk 7
      ⟨631, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_39 :
    b6rq_08b_odBoxOk 7
      ⟨639, 647, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_40 :
    b6rq_08b_odBoxOk 7
      ⟨647, 655, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_41 :
    b6rq_08b_odBoxOk 7
      ⟨655, 671, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_42 :
    b6rq_08b_odBoxOk 7
      ⟨671, 687, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_43 :
    b6rq_08b_odBoxOk 7
      ⟨687, 703, 64, 38, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_44 :
    b6rq_08b_odBoxOk 7
      ⟨703, 719, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_45 :
    b6rq_08b_odBoxOk 7
      ⟨719, 735, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_46 :
    b6rq_08b_odBoxOk 7
      ⟨735, 751, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_47 :
    b6rq_08b_odBoxOk 7
      ⟨751, 767, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_48 :
    b6rq_08b_odBoxOk 7
      ⟨767, 783, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_49 :
    b6rq_08b_odBoxOk 7
      ⟨783, 799, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_50 :
    b6rq_08b_odBoxOk 7
      ⟨799, 815, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_51 :
    b6rq_08b_odBoxOk 7
      ⟨815, 847, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_52 :
    b6rq_08b_odBoxOk 7
      ⟨847, 879, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_53 :
    b6rq_08b_odBoxOk 7
      ⟨879, 911, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_54 :
    b6rq_08b_odBoxOk 7
      ⟨911, 943, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_55 :
    b6rq_08b_odBoxOk 7
      ⟨943, 975, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_56 :
    b6rq_08b_odBoxOk 7
      ⟨975, 1007, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_57 :
    b6rq_08b_odBoxOk 7
      ⟨1007, 1039, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_58 :
    b6rq_08b_odBoxOk 7
      ⟨1039, 1071, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_59 :
    b6rq_08b_odBoxOk 7
      ⟨1071, 1103, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_60 :
    b6rq_08b_odBoxOk 7
      ⟨1103, 1135, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_61 :
    b6rq_08b_odBoxOk 7
      ⟨1135, 1167, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_62 :
    b6rq_08b_odBoxOk 7
      ⟨1167, 1199, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_63 :
    b6rq_08b_odBoxOk 7
      ⟨1199, 1231, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_64 :
    b6rq_08b_odBoxOk 7
      ⟨1231, 1263, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_65 :
    b6rq_08b_odBoxOk 7
      ⟨1263, 1295, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_66 :
    b6rq_08b_odBoxOk 7
      ⟨1295, 1359, 64, 28, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_67 :
    b6rq_08b_odBoxOk 7
      ⟨1359, 1423, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_68 :
    b6rq_08b_odBoxOk 7
      ⟨1423, 1487, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_69 :
    b6rq_08b_odBoxOk 7
      ⟨1487, 1551, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_70 :
    b6rq_08b_odBoxOk 7
      ⟨1551, 1615, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_71 :
    b6rq_08b_odBoxOk 7
      ⟨1615, 1679, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_72 :
    b6rq_08b_odBoxOk 7
      ⟨1679, 1743, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_73 :
    b6rq_08b_odBoxOk 7
      ⟨1743, 1807, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_74 :
    b6rq_08b_odBoxOk 7
      ⟨1807, 1871, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_75 :
    b6rq_08b_odBoxOk 7
      ⟨1871, 1935, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_76 :
    b6rq_08b_odBoxOk 7
      ⟨1935, 1999, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_77 :
    b6rq_08b_odBoxOk 7
      ⟨1999, 2063, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_78 :
    b6rq_08b_odBoxOk 7
      ⟨2063, 2127, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_79 :
    b6rq_08b_odBoxOk 7
      ⟨2127, 2191, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_80 :
    b6rq_08b_odBoxOk 7
      ⟨2191, 2255, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_81 :
    b6rq_08b_odBoxOk 7
      ⟨2255, 2319, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_82 :
    b6rq_08b_odBoxOk 7
      ⟨2319, 2447, 64, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_83 :
    b6rq_08b_odBoxOk 7
      ⟨2447, 2575, 64, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_84 :
    b6rq_08b_odBoxOk 7
      ⟨2575, 2703, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_85 :
    b6rq_08b_odBoxOk 7
      ⟨2703, 2831, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_86 :
    b6rq_08b_odBoxOk 7
      ⟨5662, 5903, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_87 :
    b6rq_08b_odBoxOk 7
      ⟨5903, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6rq_08b_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_08b_pPos b6rq_08b_pNeg b6rq_08b_pPosCol b6rq_08b_pNegCol
      20701 20708 55856 55864 40000 7
      48 1
      1103 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_08b_pPos b6rq_08b_pNeg b6rq_08b_pPosCol b6rq_08b_pNegCol
      20701 20708 55856 55864 40000 7
      48 1
      8 1 (b6rq_08b_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_59 <|
  hr
private theorem b6rq_08b_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_08b_pPos b6rq_08b_pNeg b6rq_08b_pPosCol b6rq_08b_pNegCol
      20701 20708 55856 55864 40000 7
      48 1
      1103 64 b6rq_08b_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rq_08b_od7_87 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6rq_08b_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rq_08b_pPos b6rq_08b_pNeg b6rq_08b_pPosCol b6rq_08b_pNegCol
      20701 20708 55856 55864 40000 7
      48 1
      8 1 b6rq_08b_od7_boxes = true :=
  b6rq_08b_od7_ok_s0 <|
  b6rq_08b_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
