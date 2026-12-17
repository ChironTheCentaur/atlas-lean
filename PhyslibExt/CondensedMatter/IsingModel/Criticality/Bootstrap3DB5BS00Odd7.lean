/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BS00Core

/-!
# Mixed Odd Chunk 7 for `[0.517,0.5177]x[1.3915,1.392]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b5bs_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bs_00_od7_0 :
    b5bs_00_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_1 :
    b5bs_00_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_2 :
    b5bs_00_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_3 :
    b5bs_00_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_4 :
    b5bs_00_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_5 :
    b5bs_00_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_6 :
    b5bs_00_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_7 :
    b5bs_00_odBoxOk 7
      ⟨137, 138, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_8 :
    b5bs_00_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_9 :
    b5bs_00_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_10 :
    b5bs_00_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_11 :
    b5bs_00_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_12 :
    b5bs_00_odBoxOk 7
      ⟨280, 281, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_13 :
    b5bs_00_odBoxOk 7
      ⟨281, 282, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_14 :
    b5bs_00_odBoxOk 7
      ⟨564, 565, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_15 :
    b5bs_00_odBoxOk 7
      ⟨565, 566, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_16 :
    b5bs_00_odBoxOk 7
      ⟨566, 567, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_17 :
    b5bs_00_odBoxOk 7
      ⟨567, 568, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_18 :
    b5bs_00_odBoxOk 7
      ⟨568, 569, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_19 :
    b5bs_00_odBoxOk 7
      ⟨569, 571, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_20 :
    b5bs_00_odBoxOk 7
      ⟨571, 573, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_21 :
    b5bs_00_odBoxOk 7
      ⟨573, 575, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_22 :
    b5bs_00_odBoxOk 7
      ⟨575, 577, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_23 :
    b5bs_00_odBoxOk 7
      ⟨577, 579, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_24 :
    b5bs_00_odBoxOk 7
      ⟨579, 583, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_25 :
    b5bs_00_odBoxOk 7
      ⟨583, 587, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_26 :
    b5bs_00_odBoxOk 7
      ⟨587, 591, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_27 :
    b5bs_00_odBoxOk 7
      ⟨591, 595, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_28 :
    b5bs_00_odBoxOk 7
      ⟨595, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_29 :
    b5bs_00_odBoxOk 7
      ⟨599, 607, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_30 :
    b5bs_00_odBoxOk 7
      ⟨607, 615, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_31 :
    b5bs_00_odBoxOk 7
      ⟨615, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_32 :
    b5bs_00_odBoxOk 7
      ⟨623, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_33 :
    b5bs_00_odBoxOk 7
      ⟨631, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_34 :
    b5bs_00_odBoxOk 7
      ⟨639, 647, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_35 :
    b5bs_00_odBoxOk 7
      ⟨647, 655, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_36 :
    b5bs_00_odBoxOk 7
      ⟨655, 671, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_37 :
    b5bs_00_odBoxOk 7
      ⟨671, 687, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_38 :
    b5bs_00_odBoxOk 7
      ⟨687, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_39 :
    b5bs_00_odBoxOk 7
      ⟨703, 719, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_40 :
    b5bs_00_odBoxOk 7
      ⟨719, 735, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_41 :
    b5bs_00_odBoxOk 7
      ⟨735, 751, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_42 :
    b5bs_00_odBoxOk 7
      ⟨751, 767, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_43 :
    b5bs_00_odBoxOk 7
      ⟨767, 783, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_44 :
    b5bs_00_odBoxOk 7
      ⟨783, 799, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_45 :
    b5bs_00_odBoxOk 7
      ⟨799, 815, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_46 :
    b5bs_00_odBoxOk 7
      ⟨815, 847, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_47 :
    b5bs_00_odBoxOk 7
      ⟨847, 879, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_48 :
    b5bs_00_odBoxOk 7
      ⟨879, 911, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_49 :
    b5bs_00_odBoxOk 7
      ⟨911, 943, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_50 :
    b5bs_00_odBoxOk 7
      ⟨943, 975, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_51 :
    b5bs_00_odBoxOk 7
      ⟨975, 1007, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_52 :
    b5bs_00_odBoxOk 7
      ⟨1007, 1039, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_53 :
    b5bs_00_odBoxOk 7
      ⟨1039, 1071, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_54 :
    b5bs_00_odBoxOk 7
      ⟨1071, 1103, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_55 :
    b5bs_00_odBoxOk 7
      ⟨1103, 1135, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_56 :
    b5bs_00_odBoxOk 7
      ⟨1135, 1167, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_57 :
    b5bs_00_odBoxOk 7
      ⟨1167, 1199, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_58 :
    b5bs_00_odBoxOk 7
      ⟨1199, 1231, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_59 :
    b5bs_00_odBoxOk 7
      ⟨1231, 1263, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_60 :
    b5bs_00_odBoxOk 7
      ⟨1263, 1327, 64, 29, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_61 :
    b5bs_00_odBoxOk 7
      ⟨1327, 1391, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_62 :
    b5bs_00_odBoxOk 7
      ⟨1391, 1455, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_63 :
    b5bs_00_odBoxOk 7
      ⟨1455, 1519, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_64 :
    b5bs_00_odBoxOk 7
      ⟨1519, 1583, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_65 :
    b5bs_00_odBoxOk 7
      ⟨1583, 1647, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_66 :
    b5bs_00_odBoxOk 7
      ⟨1647, 1711, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_67 :
    b5bs_00_odBoxOk 7
      ⟨1711, 1775, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_68 :
    b5bs_00_odBoxOk 7
      ⟨1775, 1839, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_69 :
    b5bs_00_odBoxOk 7
      ⟨1839, 1903, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_70 :
    b5bs_00_odBoxOk 7
      ⟨1903, 1967, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_71 :
    b5bs_00_odBoxOk 7
      ⟨1967, 2031, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_72 :
    b5bs_00_odBoxOk 7
      ⟨2031, 2159, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_73 :
    b5bs_00_odBoxOk 7
      ⟨2159, 2287, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_74 :
    b5bs_00_odBoxOk 7
      ⟨2287, 2415, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_75 :
    b5bs_00_odBoxOk 7
      ⟨2415, 2543, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_76 :
    b5bs_00_odBoxOk 7
      ⟨2543, 2671, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_77 :
    b5bs_00_odBoxOk 7
      ⟨2671, 2799, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_78 :
    b5bs_00_odBoxOk 7
      ⟨2799, 2927, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od7_79 :
    b5bs_00_odBoxOk 7
      ⟨2927, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b5bs_00_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_pPos b5bs_00_pNeg b5bs_00_pPosCol b5bs_00_pNegCol
      5170 5177 13915 13920 10000 7
      48 1 8 1 b5bs_00_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od7_79 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
