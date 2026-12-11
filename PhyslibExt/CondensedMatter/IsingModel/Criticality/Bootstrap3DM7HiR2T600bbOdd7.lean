/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM7HiR2T600bbCore

/-!
# Mixed Odd Chunk 7 for `[0.514625,0.515]x[1.372625,1.37325]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m7hr2t6_00bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr2t6_00bb_od7_0 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨64, 65, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_1 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_2 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_3 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_4 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_5 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_6 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_7 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨136, 137, 16, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_8 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_9 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_10 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_11 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_12 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_13 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_14 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨280, 281, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_15 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_16 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨563, 564, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_17 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_18 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨565, 566, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_19 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨566, 567, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_20 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨567, 568, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_21 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨568, 569, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_22 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨569, 570, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_23 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨570, 571, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_24 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨571, 573, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_25 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨573, 575, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_26 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨575, 577, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_27 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨577, 579, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_28 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨579, 583, 64, 39, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_29 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨583, 587, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_30 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨587, 591, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_31 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨591, 595, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_32 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨595, 599, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_33 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨599, 607, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_34 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨607, 615, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_35 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨615, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_36 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨623, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_37 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨631, 639, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_38 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨639, 647, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_39 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨647, 663, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_40 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨663, 679, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_41 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨679, 695, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_42 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨695, 711, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_43 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨711, 727, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_44 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨727, 743, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_45 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨743, 759, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_46 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨759, 791, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_47 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨791, 823, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_48 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨823, 855, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_49 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨855, 887, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_50 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨887, 919, 64, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_51 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨919, 951, 64, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_52 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨951, 983, 64, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_53 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨983, 1015, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_54 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨1015, 1047, 64, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_55 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨1047, 1111, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_56 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨1111, 1175, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_57 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨1175, 1239, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_58 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨1239, 1303, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_59 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨1303, 1367, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_60 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨1367, 1431, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_61 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨1431, 1495, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_62 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨1495, 1559, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_63 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨1559, 1623, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_64 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨1623, 1687, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_65 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨1687, 1815, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_66 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨1815, 1943, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_67 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨1943, 2071, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_68 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨2071, 2199, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_69 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨2199, 2327, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_70 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨2327, 2455, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_71 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨2455, 2583, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_72 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨2583, 2711, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_73 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨2711, 2839, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00bb_od7_74 :
    m7hr2t6_00bb_odBoxOk 7
      ⟨2839, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m7hr2t6_00bb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00bb_pPos m7hr2t6_00bb_pNeg m7hr2t6_00bb_pPosCol m7hr2t6_00bb_pNegCol
      4117 4120 10981 10986 8000 7
      48 1 8 1 m7hr2t6_00bb_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00bb_od7_74 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
