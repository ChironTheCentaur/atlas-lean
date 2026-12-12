/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner01bbCore

/-!
# Mixed Odd Chunk 7 for `[0.51425,0.515]x[1.359375,1.36125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m7bbco_01bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbco_01bb_od7_0 :
    m7bbco_01bb_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_1 :
    m7bbco_01bb_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_2 :
    m7bbco_01bb_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_3 :
    m7bbco_01bb_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_4 :
    m7bbco_01bb_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_5 :
    m7bbco_01bb_odBoxOk 7
      ⟨134, 135, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_6 :
    m7bbco_01bb_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_7 :
    m7bbco_01bb_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_8 :
    m7bbco_01bb_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_9 :
    m7bbco_01bb_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_10 :
    m7bbco_01bb_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_11 :
    m7bbco_01bb_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_12 :
    m7bbco_01bb_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_13 :
    m7bbco_01bb_odBoxOk 7
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_14 :
    m7bbco_01bb_odBoxOk 7
      ⟨279, 280, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_15 :
    m7bbco_01bb_odBoxOk 7
      ⟨560, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_16 :
    m7bbco_01bb_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_17 :
    m7bbco_01bb_odBoxOk 7
      ⟨562, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_18 :
    m7bbco_01bb_odBoxOk 7
      ⟨563, 564, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_19 :
    m7bbco_01bb_odBoxOk 7
      ⟨564, 565, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_20 :
    m7bbco_01bb_odBoxOk 7
      ⟨565, 566, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_21 :
    m7bbco_01bb_odBoxOk 7
      ⟨566, 567, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_22 :
    m7bbco_01bb_odBoxOk 7
      ⟨567, 568, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_23 :
    m7bbco_01bb_odBoxOk 7
      ⟨568, 569, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_24 :
    m7bbco_01bb_odBoxOk 7
      ⟨569, 571, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_25 :
    m7bbco_01bb_odBoxOk 7
      ⟨571, 573, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_26 :
    m7bbco_01bb_odBoxOk 7
      ⟨573, 575, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_27 :
    m7bbco_01bb_odBoxOk 7
      ⟨575, 577, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_28 :
    m7bbco_01bb_odBoxOk 7
      ⟨577, 579, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_29 :
    m7bbco_01bb_odBoxOk 7
      ⟨579, 583, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_30 :
    m7bbco_01bb_odBoxOk 7
      ⟨583, 587, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_31 :
    m7bbco_01bb_odBoxOk 7
      ⟨587, 591, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_32 :
    m7bbco_01bb_odBoxOk 7
      ⟨591, 595, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_33 :
    m7bbco_01bb_odBoxOk 7
      ⟨595, 599, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_34 :
    m7bbco_01bb_odBoxOk 7
      ⟨599, 607, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_35 :
    m7bbco_01bb_odBoxOk 7
      ⟨607, 615, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_36 :
    m7bbco_01bb_odBoxOk 7
      ⟨615, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_37 :
    m7bbco_01bb_odBoxOk 7
      ⟨623, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_38 :
    m7bbco_01bb_odBoxOk 7
      ⟨631, 639, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_39 :
    m7bbco_01bb_odBoxOk 7
      ⟨639, 647, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_40 :
    m7bbco_01bb_odBoxOk 7
      ⟨647, 663, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_41 :
    m7bbco_01bb_odBoxOk 7
      ⟨663, 679, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_42 :
    m7bbco_01bb_odBoxOk 7
      ⟨679, 695, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_43 :
    m7bbco_01bb_odBoxOk 7
      ⟨695, 711, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_44 :
    m7bbco_01bb_odBoxOk 7
      ⟨711, 727, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_45 :
    m7bbco_01bb_odBoxOk 7
      ⟨727, 743, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_46 :
    m7bbco_01bb_odBoxOk 7
      ⟨743, 775, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_47 :
    m7bbco_01bb_odBoxOk 7
      ⟨775, 807, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_48 :
    m7bbco_01bb_odBoxOk 7
      ⟨807, 839, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_49 :
    m7bbco_01bb_odBoxOk 7
      ⟨839, 871, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_50 :
    m7bbco_01bb_odBoxOk 7
      ⟨871, 903, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_51 :
    m7bbco_01bb_odBoxOk 7
      ⟨903, 935, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_52 :
    m7bbco_01bb_odBoxOk 7
      ⟨935, 967, 64, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_53 :
    m7bbco_01bb_odBoxOk 7
      ⟨967, 999, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_54 :
    m7bbco_01bb_odBoxOk 7
      ⟨999, 1063, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_55 :
    m7bbco_01bb_odBoxOk 7
      ⟨1063, 1127, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_56 :
    m7bbco_01bb_odBoxOk 7
      ⟨1127, 1191, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_57 :
    m7bbco_01bb_odBoxOk 7
      ⟨1191, 1255, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_58 :
    m7bbco_01bb_odBoxOk 7
      ⟨1255, 1319, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_59 :
    m7bbco_01bb_odBoxOk 7
      ⟨1319, 1383, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_60 :
    m7bbco_01bb_odBoxOk 7
      ⟨1383, 1447, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_61 :
    m7bbco_01bb_odBoxOk 7
      ⟨1447, 1511, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_62 :
    m7bbco_01bb_odBoxOk 7
      ⟨1511, 1575, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_63 :
    m7bbco_01bb_odBoxOk 7
      ⟨1575, 1703, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_64 :
    m7bbco_01bb_odBoxOk 7
      ⟨1703, 1831, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_65 :
    m7bbco_01bb_odBoxOk 7
      ⟨1831, 1959, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_66 :
    m7bbco_01bb_odBoxOk 7
      ⟨1959, 2087, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_67 :
    m7bbco_01bb_odBoxOk 7
      ⟨2087, 2215, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_68 :
    m7bbco_01bb_odBoxOk 7
      ⟨2215, 2343, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_69 :
    m7bbco_01bb_odBoxOk 7
      ⟨2343, 2471, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_70 :
    m7bbco_01bb_odBoxOk 7
      ⟨2471, 2599, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_71 :
    m7bbco_01bb_odBoxOk 7
      ⟨2599, 2727, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_72 :
    m7bbco_01bb_odBoxOk 7
      ⟨2727, 2983, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01bb_od7_73 :
    m7bbco_01bb_odBoxOk 7
      ⟨2983, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7bbco_01bb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01bb_pPos m7bbco_01bb_pNeg m7bbco_01bb_pPosCol m7bbco_01bb_pNegCol
      4114 4120 10875 10890 8000 7
      48 1 8 1 m7bbco_01bb_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01bb_od7_73 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
