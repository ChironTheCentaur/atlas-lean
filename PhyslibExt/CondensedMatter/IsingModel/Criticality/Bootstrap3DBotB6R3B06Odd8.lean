/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3B06Core

/-!
# Mixed Odd Chunk 8 for `[0.51805,0.5184]x[1.3985,1.39875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b6r3b_06` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3b_06_od8_0 :
    b6r3b_06_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_1 :
    b6r3b_06_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_2 :
    b6r3b_06_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_3 :
    b6r3b_06_odBoxOk 8
      ⟨75, 76, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_4 :
    b6r3b_06_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_5 :
    b6r3b_06_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_6 :
    b6r3b_06_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_7 :
    b6r3b_06_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_8 :
    b6r3b_06_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_9 :
    b6r3b_06_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_10 :
    b6r3b_06_odBoxOk 8
      ⟨158, 159, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_11 :
    b6r3b_06_odBoxOk 8
      ⟨159, 160, 16, 39, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_12 :
    b6r3b_06_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_13 :
    b6r3b_06_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_14 :
    b6r3b_06_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_15 :
    b6r3b_06_odBoxOk 8
      ⟨323, 324, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_16 :
    b6r3b_06_odBoxOk 8
      ⟨648, 649, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_17 :
    b6r3b_06_odBoxOk 8
      ⟨649, 650, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_18 :
    b6r3b_06_odBoxOk 8
      ⟨650, 651, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_19 :
    b6r3b_06_odBoxOk 8
      ⟨651, 652, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_20 :
    b6r3b_06_odBoxOk 8
      ⟨652, 653, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_21 :
    b6r3b_06_odBoxOk 8
      ⟨653, 654, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_22 :
    b6r3b_06_odBoxOk 8
      ⟨654, 655, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_23 :
    b6r3b_06_odBoxOk 8
      ⟨655, 656, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_24 :
    b6r3b_06_odBoxOk 8
      ⟨656, 657, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_25 :
    b6r3b_06_odBoxOk 8
      ⟨657, 659, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_26 :
    b6r3b_06_odBoxOk 8
      ⟨659, 661, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_27 :
    b6r3b_06_odBoxOk 8
      ⟨661, 663, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_28 :
    b6r3b_06_odBoxOk 8
      ⟨663, 665, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_29 :
    b6r3b_06_odBoxOk 8
      ⟨665, 667, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_30 :
    b6r3b_06_odBoxOk 8
      ⟨667, 671, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_31 :
    b6r3b_06_odBoxOk 8
      ⟨671, 675, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_32 :
    b6r3b_06_odBoxOk 8
      ⟨675, 679, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_33 :
    b6r3b_06_odBoxOk 8
      ⟨679, 683, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_34 :
    b6r3b_06_odBoxOk 8
      ⟨683, 687, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_35 :
    b6r3b_06_odBoxOk 8
      ⟨687, 691, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_36 :
    b6r3b_06_odBoxOk 8
      ⟨691, 695, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_37 :
    b6r3b_06_odBoxOk 8
      ⟨695, 699, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_38 :
    b6r3b_06_odBoxOk 8
      ⟨699, 707, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_39 :
    b6r3b_06_odBoxOk 8
      ⟨707, 715, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_40 :
    b6r3b_06_odBoxOk 8
      ⟨715, 723, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_41 :
    b6r3b_06_odBoxOk 8
      ⟨723, 731, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_42 :
    b6r3b_06_odBoxOk 8
      ⟨731, 739, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_43 :
    b6r3b_06_odBoxOk 8
      ⟨739, 747, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_44 :
    b6r3b_06_odBoxOk 8
      ⟨747, 755, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_45 :
    b6r3b_06_odBoxOk 8
      ⟨755, 763, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_46 :
    b6r3b_06_odBoxOk 8
      ⟨763, 771, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_47 :
    b6r3b_06_odBoxOk 8
      ⟨771, 779, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_48 :
    b6r3b_06_odBoxOk 8
      ⟨779, 787, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_49 :
    b6r3b_06_odBoxOk 8
      ⟨787, 795, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_50 :
    b6r3b_06_odBoxOk 8
      ⟨795, 803, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_51 :
    b6r3b_06_odBoxOk 8
      ⟨803, 819, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_52 :
    b6r3b_06_odBoxOk 8
      ⟨819, 835, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_53 :
    b6r3b_06_odBoxOk 8
      ⟨835, 851, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_54 :
    b6r3b_06_odBoxOk 8
      ⟨851, 867, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_55 :
    b6r3b_06_odBoxOk 8
      ⟨867, 883, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_56 :
    b6r3b_06_odBoxOk 8
      ⟨883, 899, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_57 :
    b6r3b_06_odBoxOk 8
      ⟨899, 915, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_58 :
    b6r3b_06_odBoxOk 8
      ⟨915, 931, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_59 :
    b6r3b_06_odBoxOk 8
      ⟨931, 947, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_60 :
    b6r3b_06_odBoxOk 8
      ⟨947, 963, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_61 :
    b6r3b_06_odBoxOk 8
      ⟨963, 979, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_62 :
    b6r3b_06_odBoxOk 8
      ⟨979, 1011, 64, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_63 :
    b6r3b_06_odBoxOk 8
      ⟨1011, 1043, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_64 :
    b6r3b_06_odBoxOk 8
      ⟨1043, 1075, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_65 :
    b6r3b_06_odBoxOk 8
      ⟨1075, 1107, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_66 :
    b6r3b_06_odBoxOk 8
      ⟨1107, 1139, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_67 :
    b6r3b_06_odBoxOk 8
      ⟨1139, 1171, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_68 :
    b6r3b_06_odBoxOk 8
      ⟨1171, 1203, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_69 :
    b6r3b_06_odBoxOk 8
      ⟨1203, 1235, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_70 :
    b6r3b_06_odBoxOk 8
      ⟨1235, 1267, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_71 :
    b6r3b_06_odBoxOk 8
      ⟨1267, 1331, 64, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_72 :
    b6r3b_06_odBoxOk 8
      ⟨1331, 1395, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_73 :
    b6r3b_06_odBoxOk 8
      ⟨1395, 1459, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_74 :
    b6r3b_06_odBoxOk 8
      ⟨1459, 1523, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_75 :
    b6r3b_06_odBoxOk 8
      ⟨1523, 1587, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_76 :
    b6r3b_06_odBoxOk 8
      ⟨1587, 1651, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_77 :
    b6r3b_06_odBoxOk 8
      ⟨1651, 1715, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_78 :
    b6r3b_06_odBoxOk 8
      ⟨1715, 1779, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_79 :
    b6r3b_06_odBoxOk 8
      ⟨1779, 1843, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_80 :
    b6r3b_06_odBoxOk 8
      ⟨1843, 1907, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_81 :
    b6r3b_06_odBoxOk 8
      ⟨1907, 2035, 64, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_82 :
    b6r3b_06_odBoxOk 8
      ⟨2035, 2163, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_83 :
    b6r3b_06_odBoxOk 8
      ⟨2163, 2291, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_84 :
    b6r3b_06_odBoxOk 8
      ⟨2291, 2419, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_85 :
    b6r3b_06_odBoxOk 8
      ⟨2419, 2547, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_86 :
    b6r3b_06_odBoxOk 8
      ⟨2547, 2675, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_87 :
    b6r3b_06_odBoxOk 8
      ⟨2675, 2803, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_88 :
    b6r3b_06_odBoxOk 8
      ⟨2803, 2931, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_89 :
    b6r3b_06_odBoxOk 8
      ⟨2931, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3b_06_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_06_pPos b6r3b_06_pNeg b6r3b_06_pPosCol b6r3b_06_pNegCol
      10361 10368 27970 27975 20000 8
      48 1
      947 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_06_pPos b6r3b_06_pNeg b6r3b_06_pPosCol b6r3b_06_pNegCol
      10361 10368 27970 27975 20000 8
      48 1
      9 1 (b6r3b_06_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_59 <|
  hr
private theorem b6r3b_06_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_06_pPos b6r3b_06_pNeg b6r3b_06_pPosCol b6r3b_06_pNegCol
      10361 10368 27970 27975 20000 8
      48 1
      947 64 b6r3b_06_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3b_06_od8_89 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r3b_06_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3b_06_pPos b6r3b_06_pNeg b6r3b_06_pPosCol b6r3b_06_pNegCol
      10361 10368 27970 27975 20000 8
      48 1
      9 1 b6r3b_06_od8_boxes = true :=
  b6r3b_06_od8_ok_s0 <|
  b6r3b_06_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
