/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Core

/-!
# Mixed Odd Chunk 7 for `[0.5145,0.515]x[1.368,1.3695]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `sms1_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms1_00_od7_0 :
    sms1_00_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_1 :
    sms1_00_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_2 :
    sms1_00_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_3 :
    sms1_00_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_4 :
    sms1_00_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_5 :
    sms1_00_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_6 :
    sms1_00_odBoxOk 7
      ⟨134, 135, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_7 :
    sms1_00_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_8 :
    sms1_00_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_9 :
    sms1_00_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_10 :
    sms1_00_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_11 :
    sms1_00_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_12 :
    sms1_00_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_13 :
    sms1_00_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_14 :
    sms1_00_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_15 :
    sms1_00_odBoxOk 7
      ⟨279, 280, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_16 :
    sms1_00_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_17 :
    sms1_00_odBoxOk 7
      ⟨281, 282, 32, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_18 :
    sms1_00_odBoxOk 7
      ⟨564, 565, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_19 :
    sms1_00_odBoxOk 7
      ⟨565, 566, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_20 :
    sms1_00_odBoxOk 7
      ⟨566, 567, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_21 :
    sms1_00_odBoxOk 7
      ⟨567, 568, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_22 :
    sms1_00_odBoxOk 7
      ⟨568, 569, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_23 :
    sms1_00_odBoxOk 7
      ⟨569, 571, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_24 :
    sms1_00_odBoxOk 7
      ⟨571, 573, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_25 :
    sms1_00_odBoxOk 7
      ⟨573, 575, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_26 :
    sms1_00_odBoxOk 7
      ⟨575, 577, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_27 :
    sms1_00_odBoxOk 7
      ⟨577, 579, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_28 :
    sms1_00_odBoxOk 7
      ⟨579, 581, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_29 :
    sms1_00_odBoxOk 7
      ⟨581, 583, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_30 :
    sms1_00_odBoxOk 7
      ⟨583, 587, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_31 :
    sms1_00_odBoxOk 7
      ⟨587, 591, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_32 :
    sms1_00_odBoxOk 7
      ⟨591, 595, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_33 :
    sms1_00_odBoxOk 7
      ⟨595, 599, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_34 :
    sms1_00_odBoxOk 7
      ⟨599, 603, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_35 :
    sms1_00_odBoxOk 7
      ⟨603, 607, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_36 :
    sms1_00_odBoxOk 7
      ⟨607, 615, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_37 :
    sms1_00_odBoxOk 7
      ⟨615, 623, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_38 :
    sms1_00_odBoxOk 7
      ⟨623, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_39 :
    sms1_00_odBoxOk 7
      ⟨631, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_40 :
    sms1_00_odBoxOk 7
      ⟨639, 647, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_41 :
    sms1_00_odBoxOk 7
      ⟨647, 655, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_42 :
    sms1_00_odBoxOk 7
      ⟨655, 663, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_43 :
    sms1_00_odBoxOk 7
      ⟨663, 671, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_44 :
    sms1_00_odBoxOk 7
      ⟨671, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_45 :
    sms1_00_odBoxOk 7
      ⟨687, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_46 :
    sms1_00_odBoxOk 7
      ⟨703, 719, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_47 :
    sms1_00_odBoxOk 7
      ⟨719, 735, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_48 :
    sms1_00_odBoxOk 7
      ⟨735, 751, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_49 :
    sms1_00_odBoxOk 7
      ⟨751, 767, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_50 :
    sms1_00_odBoxOk 7
      ⟨767, 783, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_51 :
    sms1_00_odBoxOk 7
      ⟨783, 799, 64, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_52 :
    sms1_00_odBoxOk 7
      ⟨799, 815, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_53 :
    sms1_00_odBoxOk 7
      ⟨815, 831, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_54 :
    sms1_00_odBoxOk 7
      ⟨831, 863, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_55 :
    sms1_00_odBoxOk 7
      ⟨863, 895, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_56 :
    sms1_00_odBoxOk 7
      ⟨895, 927, 64, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_57 :
    sms1_00_odBoxOk 7
      ⟨927, 959, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_58 :
    sms1_00_odBoxOk 7
      ⟨959, 991, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_59 :
    sms1_00_odBoxOk 7
      ⟨991, 1023, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_60 :
    sms1_00_odBoxOk 7
      ⟨1023, 1055, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_61 :
    sms1_00_odBoxOk 7
      ⟨1055, 1087, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_62 :
    sms1_00_odBoxOk 7
      ⟨1087, 1119, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_63 :
    sms1_00_odBoxOk 7
      ⟨1119, 1151, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_64 :
    sms1_00_odBoxOk 7
      ⟨1151, 1183, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_65 :
    sms1_00_odBoxOk 7
      ⟨1183, 1215, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_66 :
    sms1_00_odBoxOk 7
      ⟨1215, 1247, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_67 :
    sms1_00_odBoxOk 7
      ⟨1247, 1311, 64, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_68 :
    sms1_00_odBoxOk 7
      ⟨1311, 1375, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_69 :
    sms1_00_odBoxOk 7
      ⟨1375, 1439, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_70 :
    sms1_00_odBoxOk 7
      ⟨1439, 1503, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_71 :
    sms1_00_odBoxOk 7
      ⟨1503, 1567, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_72 :
    sms1_00_odBoxOk 7
      ⟨1567, 1631, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_73 :
    sms1_00_odBoxOk 7
      ⟨1631, 1695, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_74 :
    sms1_00_odBoxOk 7
      ⟨1695, 1759, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_75 :
    sms1_00_odBoxOk 7
      ⟨1759, 1823, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_76 :
    sms1_00_odBoxOk 7
      ⟨1823, 1887, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_77 :
    sms1_00_odBoxOk 7
      ⟨1887, 1951, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_78 :
    sms1_00_odBoxOk 7
      ⟨1951, 2015, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_79 :
    sms1_00_odBoxOk 7
      ⟨2015, 2079, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_80 :
    sms1_00_odBoxOk 7
      ⟨2079, 2207, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_81 :
    sms1_00_odBoxOk 7
      ⟨2207, 2335, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_82 :
    sms1_00_odBoxOk 7
      ⟨2335, 2463, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_83 :
    sms1_00_odBoxOk 7
      ⟨2463, 2591, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_84 :
    sms1_00_odBoxOk 7
      ⟨2591, 2719, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_85 :
    sms1_00_odBoxOk 7
      ⟨2719, 2847, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_86 :
    sms1_00_odBoxOk 7
      ⟨5694, 5919, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_87 :
    sms1_00_odBoxOk 7
      ⟨5919, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 7
      48 1
      1023 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 7
      48 1
      8 1 (sms1_00_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_59 <|
  hr
private theorem sms1_00_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 7
      48 1
      1023 64 sms1_00_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od7_87 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem sms1_00_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 7
      48 1
      8 1 sms1_00_od7_boxes = true :=
  sms1_00_od7_ok_s0 <|
  sms1_00_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
