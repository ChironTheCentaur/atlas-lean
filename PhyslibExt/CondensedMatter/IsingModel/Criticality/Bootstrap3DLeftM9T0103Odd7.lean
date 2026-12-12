/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0103Core

/-!
# Mixed Odd Chunk 7 for `[0.515,0.516]x[1.3845,1.385]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t01_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t01_03_od7_0 :
    m9t01_03_odBoxOk 7
      ⟨64, 65, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_1 :
    m9t01_03_odBoxOk 7
      ⟨65, 66, 8, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_2 :
    m9t01_03_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_3 :
    m9t01_03_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_4 :
    m9t01_03_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_5 :
    m9t01_03_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_6 :
    m9t01_03_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_7 :
    m9t01_03_odBoxOk 7
      ⟨137, 138, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_8 :
    m9t01_03_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_9 :
    m9t01_03_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_10 :
    m9t01_03_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_11 :
    m9t01_03_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_12 :
    m9t01_03_odBoxOk 7
      ⟨280, 281, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_13 :
    m9t01_03_odBoxOk 7
      ⟨281, 282, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_14 :
    m9t01_03_odBoxOk 7
      ⟨564, 565, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_15 :
    m9t01_03_odBoxOk 7
      ⟨565, 566, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_16 :
    m9t01_03_odBoxOk 7
      ⟨566, 567, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_17 :
    m9t01_03_odBoxOk 7
      ⟨567, 568, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_18 :
    m9t01_03_odBoxOk 7
      ⟨568, 569, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_19 :
    m9t01_03_odBoxOk 7
      ⟨569, 571, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_20 :
    m9t01_03_odBoxOk 7
      ⟨571, 573, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_21 :
    m9t01_03_odBoxOk 7
      ⟨573, 575, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_22 :
    m9t01_03_odBoxOk 7
      ⟨575, 577, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_23 :
    m9t01_03_odBoxOk 7
      ⟨577, 579, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_24 :
    m9t01_03_odBoxOk 7
      ⟨579, 583, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_25 :
    m9t01_03_odBoxOk 7
      ⟨583, 587, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_26 :
    m9t01_03_odBoxOk 7
      ⟨587, 591, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_27 :
    m9t01_03_odBoxOk 7
      ⟨591, 595, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_28 :
    m9t01_03_odBoxOk 7
      ⟨595, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_29 :
    m9t01_03_odBoxOk 7
      ⟨599, 607, 64, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_30 :
    m9t01_03_odBoxOk 7
      ⟨607, 615, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_31 :
    m9t01_03_odBoxOk 7
      ⟨615, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_32 :
    m9t01_03_odBoxOk 7
      ⟨623, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_33 :
    m9t01_03_odBoxOk 7
      ⟨631, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_34 :
    m9t01_03_odBoxOk 7
      ⟨639, 647, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_35 :
    m9t01_03_odBoxOk 7
      ⟨647, 655, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_36 :
    m9t01_03_odBoxOk 7
      ⟨655, 663, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_37 :
    m9t01_03_odBoxOk 7
      ⟨663, 679, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_38 :
    m9t01_03_odBoxOk 7
      ⟨679, 695, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_39 :
    m9t01_03_odBoxOk 7
      ⟨695, 711, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_40 :
    m9t01_03_odBoxOk 7
      ⟨711, 727, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_41 :
    m9t01_03_odBoxOk 7
      ⟨727, 743, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_42 :
    m9t01_03_odBoxOk 7
      ⟨743, 759, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_43 :
    m9t01_03_odBoxOk 7
      ⟨759, 775, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_44 :
    m9t01_03_odBoxOk 7
      ⟨775, 791, 64, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_45 :
    m9t01_03_odBoxOk 7
      ⟨791, 807, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_46 :
    m9t01_03_odBoxOk 7
      ⟨807, 823, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_47 :
    m9t01_03_odBoxOk 7
      ⟨823, 839, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_48 :
    m9t01_03_odBoxOk 7
      ⟨839, 855, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_49 :
    m9t01_03_odBoxOk 7
      ⟨855, 887, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_50 :
    m9t01_03_odBoxOk 7
      ⟨887, 919, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_51 :
    m9t01_03_odBoxOk 7
      ⟨919, 951, 64, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_52 :
    m9t01_03_odBoxOk 7
      ⟨951, 983, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_53 :
    m9t01_03_odBoxOk 7
      ⟨983, 1015, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_54 :
    m9t01_03_odBoxOk 7
      ⟨1015, 1047, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_55 :
    m9t01_03_odBoxOk 7
      ⟨1047, 1079, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_56 :
    m9t01_03_odBoxOk 7
      ⟨1079, 1111, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_57 :
    m9t01_03_odBoxOk 7
      ⟨1111, 1143, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_58 :
    m9t01_03_odBoxOk 7
      ⟨1143, 1175, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_59 :
    m9t01_03_odBoxOk 7
      ⟨1175, 1207, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_60 :
    m9t01_03_odBoxOk 7
      ⟨1207, 1239, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_61 :
    m9t01_03_odBoxOk 7
      ⟨1239, 1271, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_62 :
    m9t01_03_odBoxOk 7
      ⟨1271, 1303, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_63 :
    m9t01_03_odBoxOk 7
      ⟨1303, 1335, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_64 :
    m9t01_03_odBoxOk 7
      ⟨1335, 1367, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_65 :
    m9t01_03_odBoxOk 7
      ⟨1367, 1399, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_66 :
    m9t01_03_odBoxOk 7
      ⟨1399, 1463, 64, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_67 :
    m9t01_03_odBoxOk 7
      ⟨1463, 1527, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_68 :
    m9t01_03_odBoxOk 7
      ⟨1527, 1591, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_69 :
    m9t01_03_odBoxOk 7
      ⟨1591, 1655, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_70 :
    m9t01_03_odBoxOk 7
      ⟨1655, 1719, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_71 :
    m9t01_03_odBoxOk 7
      ⟨1719, 1783, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_72 :
    m9t01_03_odBoxOk 7
      ⟨1783, 1847, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_73 :
    m9t01_03_odBoxOk 7
      ⟨1847, 1911, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_74 :
    m9t01_03_odBoxOk 7
      ⟨1911, 1975, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_75 :
    m9t01_03_odBoxOk 7
      ⟨1975, 2039, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_76 :
    m9t01_03_odBoxOk 7
      ⟨2039, 2103, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_77 :
    m9t01_03_odBoxOk 7
      ⟨2103, 2167, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_78 :
    m9t01_03_odBoxOk 7
      ⟨2167, 2231, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_79 :
    m9t01_03_odBoxOk 7
      ⟨2231, 2359, 64, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_80 :
    m9t01_03_odBoxOk 7
      ⟨2359, 2487, 64, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_81 :
    m9t01_03_odBoxOk 7
      ⟨2487, 2615, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_82 :
    m9t01_03_odBoxOk 7
      ⟨2615, 2743, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_83 :
    m9t01_03_odBoxOk 7
      ⟨2743, 2871, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_84 :
    m9t01_03_odBoxOk 7
      ⟨5742, 5943, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_85 :
    m9t01_03_odBoxOk 7
      ⟨5943, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01_03_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01_03_pPos m9t01_03_pNeg m9t01_03_pPosCol m9t01_03_pNegCol
      1030 1032 2769 2770 2000 7
      48 1
      1207 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01_03_pPos m9t01_03_pNeg m9t01_03_pPosCol m9t01_03_pNegCol
      1030 1032 2769 2770 2000 7
      48 1
      8 1 (m9t01_03_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_59 <|
  hr
private theorem m9t01_03_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01_03_pPos m9t01_03_pNeg m9t01_03_pPosCol m9t01_03_pNegCol
      1030 1032 2769 2770 2000 7
      48 1
      1207 64 m9t01_03_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01_03_od7_85 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t01_03_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01_03_pPos m9t01_03_pNeg m9t01_03_pPosCol m9t01_03_pNegCol
      1030 1032 2769 2770 2000 7
      48 1
      8 1 m9t01_03_od7_boxes = true :=
  m9t01_03_od7_ok_s0 <|
  m9t01_03_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
