/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S107baCore

/-!
# Mixed Odd Chunk 7 for `[0.51805,0.518225]x[1.3935,1.394]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6s1_07ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s1_07ba_od7_0 :
    b6s1_07ba_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_1 :
    b6s1_07ba_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_2 :
    b6s1_07ba_odBoxOk 7
      ⟨66, 67, 8, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_3 :
    b6s1_07ba_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_4 :
    b6s1_07ba_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_5 :
    b6s1_07ba_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_6 :
    b6s1_07ba_odBoxOk 7
      ⟨137, 138, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_7 :
    b6s1_07ba_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_8 :
    b6s1_07ba_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_9 :
    b6s1_07ba_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_10 :
    b6s1_07ba_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_11 :
    b6s1_07ba_odBoxOk 7
      ⟨280, 281, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_12 :
    b6s1_07ba_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_13 :
    b6s1_07ba_odBoxOk 7
      ⟨563, 564, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_14 :
    b6s1_07ba_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_15 :
    b6s1_07ba_odBoxOk 7
      ⟨565, 566, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_16 :
    b6s1_07ba_odBoxOk 7
      ⟨566, 567, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_17 :
    b6s1_07ba_odBoxOk 7
      ⟨567, 568, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_18 :
    b6s1_07ba_odBoxOk 7
      ⟨568, 569, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_19 :
    b6s1_07ba_odBoxOk 7
      ⟨569, 570, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_20 :
    b6s1_07ba_odBoxOk 7
      ⟨570, 571, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_21 :
    b6s1_07ba_odBoxOk 7
      ⟨571, 573, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_22 :
    b6s1_07ba_odBoxOk 7
      ⟨573, 575, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_23 :
    b6s1_07ba_odBoxOk 7
      ⟨575, 577, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_24 :
    b6s1_07ba_odBoxOk 7
      ⟨577, 579, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_25 :
    b6s1_07ba_odBoxOk 7
      ⟨579, 583, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_26 :
    b6s1_07ba_odBoxOk 7
      ⟨583, 587, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_27 :
    b6s1_07ba_odBoxOk 7
      ⟨587, 591, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_28 :
    b6s1_07ba_odBoxOk 7
      ⟨591, 595, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_29 :
    b6s1_07ba_odBoxOk 7
      ⟨595, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_30 :
    b6s1_07ba_odBoxOk 7
      ⟨599, 607, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_31 :
    b6s1_07ba_odBoxOk 7
      ⟨607, 615, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_32 :
    b6s1_07ba_odBoxOk 7
      ⟨615, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_33 :
    b6s1_07ba_odBoxOk 7
      ⟨623, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_34 :
    b6s1_07ba_odBoxOk 7
      ⟨631, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_35 :
    b6s1_07ba_odBoxOk 7
      ⟨639, 647, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_36 :
    b6s1_07ba_odBoxOk 7
      ⟨647, 663, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_37 :
    b6s1_07ba_odBoxOk 7
      ⟨663, 679, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_38 :
    b6s1_07ba_odBoxOk 7
      ⟨679, 695, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_39 :
    b6s1_07ba_odBoxOk 7
      ⟨695, 711, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_40 :
    b6s1_07ba_odBoxOk 7
      ⟨711, 727, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_41 :
    b6s1_07ba_odBoxOk 7
      ⟨727, 743, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_42 :
    b6s1_07ba_odBoxOk 7
      ⟨743, 759, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_43 :
    b6s1_07ba_odBoxOk 7
      ⟨759, 775, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_44 :
    b6s1_07ba_odBoxOk 7
      ⟨775, 791, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_45 :
    b6s1_07ba_odBoxOk 7
      ⟨791, 823, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_46 :
    b6s1_07ba_odBoxOk 7
      ⟨823, 855, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_47 :
    b6s1_07ba_odBoxOk 7
      ⟨855, 887, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_48 :
    b6s1_07ba_odBoxOk 7
      ⟨887, 919, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_49 :
    b6s1_07ba_odBoxOk 7
      ⟨919, 951, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_50 :
    b6s1_07ba_odBoxOk 7
      ⟨951, 983, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_51 :
    b6s1_07ba_odBoxOk 7
      ⟨983, 1015, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_52 :
    b6s1_07ba_odBoxOk 7
      ⟨1015, 1047, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_53 :
    b6s1_07ba_odBoxOk 7
      ⟨1047, 1079, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_54 :
    b6s1_07ba_odBoxOk 7
      ⟨1079, 1111, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_55 :
    b6s1_07ba_odBoxOk 7
      ⟨1111, 1143, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_56 :
    b6s1_07ba_odBoxOk 7
      ⟨1143, 1175, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_57 :
    b6s1_07ba_odBoxOk 7
      ⟨1175, 1207, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_58 :
    b6s1_07ba_odBoxOk 7
      ⟨1207, 1271, 64, 30, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_59 :
    b6s1_07ba_odBoxOk 7
      ⟨1271, 1335, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_60 :
    b6s1_07ba_odBoxOk 7
      ⟨1335, 1399, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_61 :
    b6s1_07ba_odBoxOk 7
      ⟨1399, 1463, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_62 :
    b6s1_07ba_odBoxOk 7
      ⟨1463, 1527, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_63 :
    b6s1_07ba_odBoxOk 7
      ⟨1527, 1591, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_64 :
    b6s1_07ba_odBoxOk 7
      ⟨1591, 1655, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_65 :
    b6s1_07ba_odBoxOk 7
      ⟨1655, 1719, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_66 :
    b6s1_07ba_odBoxOk 7
      ⟨1719, 1783, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_67 :
    b6s1_07ba_odBoxOk 7
      ⟨1783, 1847, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_68 :
    b6s1_07ba_odBoxOk 7
      ⟨1847, 1911, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_69 :
    b6s1_07ba_odBoxOk 7
      ⟨1911, 2039, 64, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_70 :
    b6s1_07ba_odBoxOk 7
      ⟨2039, 2167, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_71 :
    b6s1_07ba_odBoxOk 7
      ⟨2167, 2295, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_72 :
    b6s1_07ba_odBoxOk 7
      ⟨2295, 2423, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_73 :
    b6s1_07ba_odBoxOk 7
      ⟨2423, 2551, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_74 :
    b6s1_07ba_odBoxOk 7
      ⟨2551, 2679, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_75 :
    b6s1_07ba_odBoxOk 7
      ⟨2679, 2807, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_76 :
    b6s1_07ba_odBoxOk 7
      ⟨2807, 2935, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s1_07ba_od7_77 :
    b6s1_07ba_odBoxOk 7
      ⟨2935, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6s1_07ba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s1_07ba_pPos b6s1_07ba_pNeg b6s1_07ba_pPosCol b6s1_07ba_pNegCol
      20722 20729 55740 55760 40000 7
      48 1 8 1 b6s1_07ba_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s1_07ba_od7_77 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
