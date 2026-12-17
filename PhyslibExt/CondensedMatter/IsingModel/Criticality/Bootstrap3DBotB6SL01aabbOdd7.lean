/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL01aabbCore

/-!
# Mixed Odd Chunk 7 for `[0.517744,0.517787]x[1.396875,1.397]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6sl_01aabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sl_01aabb_od7_0 :
    b6sl_01aabb_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_1 :
    b6sl_01aabb_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_2 :
    b6sl_01aabb_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_3 :
    b6sl_01aabb_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_4 :
    b6sl_01aabb_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_5 :
    b6sl_01aabb_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_6 :
    b6sl_01aabb_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_7 :
    b6sl_01aabb_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_8 :
    b6sl_01aabb_odBoxOk 7
      ⟨136, 137, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_9 :
    b6sl_01aabb_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_10 :
    b6sl_01aabb_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_11 :
    b6sl_01aabb_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_12 :
    b6sl_01aabb_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_13 :
    b6sl_01aabb_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_14 :
    b6sl_01aabb_odBoxOk 7
      ⟨279, 280, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_15 :
    b6sl_01aabb_odBoxOk 7
      ⟨560, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_16 :
    b6sl_01aabb_odBoxOk 7
      ⟨561, 562, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_17 :
    b6sl_01aabb_odBoxOk 7
      ⟨562, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_18 :
    b6sl_01aabb_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_19 :
    b6sl_01aabb_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_20 :
    b6sl_01aabb_odBoxOk 7
      ⟨565, 566, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_21 :
    b6sl_01aabb_odBoxOk 7
      ⟨566, 567, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_22 :
    b6sl_01aabb_odBoxOk 7
      ⟨567, 568, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_23 :
    b6sl_01aabb_odBoxOk 7
      ⟨568, 569, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_24 :
    b6sl_01aabb_odBoxOk 7
      ⟨569, 571, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_25 :
    b6sl_01aabb_odBoxOk 7
      ⟨571, 573, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_26 :
    b6sl_01aabb_odBoxOk 7
      ⟨573, 575, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_27 :
    b6sl_01aabb_odBoxOk 7
      ⟨575, 577, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_28 :
    b6sl_01aabb_odBoxOk 7
      ⟨577, 579, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_29 :
    b6sl_01aabb_odBoxOk 7
      ⟨579, 583, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_30 :
    b6sl_01aabb_odBoxOk 7
      ⟨583, 587, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_31 :
    b6sl_01aabb_odBoxOk 7
      ⟨587, 591, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_32 :
    b6sl_01aabb_odBoxOk 7
      ⟨591, 595, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_33 :
    b6sl_01aabb_odBoxOk 7
      ⟨595, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_34 :
    b6sl_01aabb_odBoxOk 7
      ⟨599, 607, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_35 :
    b6sl_01aabb_odBoxOk 7
      ⟨607, 615, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_36 :
    b6sl_01aabb_odBoxOk 7
      ⟨615, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_37 :
    b6sl_01aabb_odBoxOk 7
      ⟨623, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_38 :
    b6sl_01aabb_odBoxOk 7
      ⟨631, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_39 :
    b6sl_01aabb_odBoxOk 7
      ⟨639, 647, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_40 :
    b6sl_01aabb_odBoxOk 7
      ⟨647, 655, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_41 :
    b6sl_01aabb_odBoxOk 7
      ⟨655, 663, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_42 :
    b6sl_01aabb_odBoxOk 7
      ⟨663, 679, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_43 :
    b6sl_01aabb_odBoxOk 7
      ⟨679, 695, 64, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_44 :
    b6sl_01aabb_odBoxOk 7
      ⟨695, 711, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_45 :
    b6sl_01aabb_odBoxOk 7
      ⟨711, 727, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_46 :
    b6sl_01aabb_odBoxOk 7
      ⟨727, 743, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_47 :
    b6sl_01aabb_odBoxOk 7
      ⟨743, 759, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_48 :
    b6sl_01aabb_odBoxOk 7
      ⟨759, 775, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_49 :
    b6sl_01aabb_odBoxOk 7
      ⟨775, 791, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_50 :
    b6sl_01aabb_odBoxOk 7
      ⟨791, 807, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_51 :
    b6sl_01aabb_odBoxOk 7
      ⟨807, 823, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_52 :
    b6sl_01aabb_odBoxOk 7
      ⟨823, 839, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_53 :
    b6sl_01aabb_odBoxOk 7
      ⟨839, 855, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_54 :
    b6sl_01aabb_odBoxOk 7
      ⟨855, 887, 64, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_55 :
    b6sl_01aabb_odBoxOk 7
      ⟨887, 919, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_56 :
    b6sl_01aabb_odBoxOk 7
      ⟨919, 951, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_57 :
    b6sl_01aabb_odBoxOk 7
      ⟨951, 983, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_58 :
    b6sl_01aabb_odBoxOk 7
      ⟨983, 1015, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_59 :
    b6sl_01aabb_odBoxOk 7
      ⟨1015, 1047, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_60 :
    b6sl_01aabb_odBoxOk 7
      ⟨1047, 1079, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_61 :
    b6sl_01aabb_odBoxOk 7
      ⟨1079, 1111, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_62 :
    b6sl_01aabb_odBoxOk 7
      ⟨1111, 1143, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_63 :
    b6sl_01aabb_odBoxOk 7
      ⟨1143, 1175, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_64 :
    b6sl_01aabb_odBoxOk 7
      ⟨1175, 1207, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_65 :
    b6sl_01aabb_odBoxOk 7
      ⟨1207, 1239, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_66 :
    b6sl_01aabb_odBoxOk 7
      ⟨1239, 1271, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_67 :
    b6sl_01aabb_odBoxOk 7
      ⟨1271, 1303, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_68 :
    b6sl_01aabb_odBoxOk 7
      ⟨1303, 1335, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_69 :
    b6sl_01aabb_odBoxOk 7
      ⟨1335, 1399, 64, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_70 :
    b6sl_01aabb_odBoxOk 7
      ⟨1399, 1463, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_71 :
    b6sl_01aabb_odBoxOk 7
      ⟨1463, 1527, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_72 :
    b6sl_01aabb_odBoxOk 7
      ⟨1527, 1591, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_73 :
    b6sl_01aabb_odBoxOk 7
      ⟨1591, 1655, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_74 :
    b6sl_01aabb_odBoxOk 7
      ⟨1655, 1719, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_75 :
    b6sl_01aabb_odBoxOk 7
      ⟨1719, 1783, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_76 :
    b6sl_01aabb_odBoxOk 7
      ⟨1783, 1847, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_77 :
    b6sl_01aabb_odBoxOk 7
      ⟨1847, 1911, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_78 :
    b6sl_01aabb_odBoxOk 7
      ⟨1911, 1975, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_79 :
    b6sl_01aabb_odBoxOk 7
      ⟨1975, 2039, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_80 :
    b6sl_01aabb_odBoxOk 7
      ⟨2039, 2103, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_81 :
    b6sl_01aabb_odBoxOk 7
      ⟨2103, 2231, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_82 :
    b6sl_01aabb_odBoxOk 7
      ⟨2231, 2359, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_83 :
    b6sl_01aabb_odBoxOk 7
      ⟨2359, 2487, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_84 :
    b6sl_01aabb_odBoxOk 7
      ⟨2487, 2615, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_85 :
    b6sl_01aabb_odBoxOk 7
      ⟨2615, 2743, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_86 :
    b6sl_01aabb_odBoxOk 7
      ⟨2743, 2871, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_87 :
    b6sl_01aabb_odBoxOk 7
      ⟨2871, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aabb_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_pPos b6sl_01aabb_pNeg b6sl_01aabb_pPosCol b6sl_01aabb_pNegCol
      82839 82846 223500 223520 160000 7
      48 1
      1047 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_pPos b6sl_01aabb_pNeg b6sl_01aabb_pPosCol b6sl_01aabb_pNegCol
      82839 82846 223500 223520 160000 7
      48 1
      8 1 (b6sl_01aabb_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_59 <|
  hr
private theorem b6sl_01aabb_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_pPos b6sl_01aabb_pNeg b6sl_01aabb_pPosCol b6sl_01aabb_pNegCol
      82839 82846 223500 223520 160000 7
      48 1
      1047 64 b6sl_01aabb_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aabb_od7_87 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6sl_01aabb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aabb_pPos b6sl_01aabb_pNeg b6sl_01aabb_pPosCol b6sl_01aabb_pNegCol
      82839 82846 223500 223520 160000 7
      48 1
      8 1 b6sl_01aabb_od7_boxes = true :=
  b6sl_01aabb_od7_ok_s0 <|
  b6sl_01aabb_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
