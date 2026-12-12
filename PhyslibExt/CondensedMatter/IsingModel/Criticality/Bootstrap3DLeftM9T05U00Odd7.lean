/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T05U00Core

/-!
# Mixed Odd Chunk 7 for `[0.516,0.5165]x[1.394,1.39425]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t05u_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05u_00_od7_0 :
    m9t05u_00_odBoxOk 7
      ⟨64, 65, 8, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_1 :
    m9t05u_00_odBoxOk 7
      ⟨65, 66, 8, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_2 :
    m9t05u_00_odBoxOk 7
      ⟨66, 67, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_3 :
    m9t05u_00_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_4 :
    m9t05u_00_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_5 :
    m9t05u_00_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_6 :
    m9t05u_00_odBoxOk 7
      ⟨137, 138, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_7 :
    m9t05u_00_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_8 :
    m9t05u_00_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_9 :
    m9t05u_00_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_10 :
    m9t05u_00_odBoxOk 7
      ⟨279, 280, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_11 :
    m9t05u_00_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_12 :
    m9t05u_00_odBoxOk 7
      ⟨562, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_13 :
    m9t05u_00_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_14 :
    m9t05u_00_odBoxOk 7
      ⟨564, 565, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_15 :
    m9t05u_00_odBoxOk 7
      ⟨565, 566, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_16 :
    m9t05u_00_odBoxOk 7
      ⟨566, 567, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_17 :
    m9t05u_00_odBoxOk 7
      ⟨567, 569, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_18 :
    m9t05u_00_odBoxOk 7
      ⟨569, 571, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_19 :
    m9t05u_00_odBoxOk 7
      ⟨571, 573, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_20 :
    m9t05u_00_odBoxOk 7
      ⟨573, 575, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_21 :
    m9t05u_00_odBoxOk 7
      ⟨575, 579, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_22 :
    m9t05u_00_odBoxOk 7
      ⟨579, 583, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_23 :
    m9t05u_00_odBoxOk 7
      ⟨583, 587, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_24 :
    m9t05u_00_odBoxOk 7
      ⟨587, 591, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_25 :
    m9t05u_00_odBoxOk 7
      ⟨591, 599, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_26 :
    m9t05u_00_odBoxOk 7
      ⟨599, 607, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_27 :
    m9t05u_00_odBoxOk 7
      ⟨607, 615, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_28 :
    m9t05u_00_odBoxOk 7
      ⟨615, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_29 :
    m9t05u_00_odBoxOk 7
      ⟨623, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_30 :
    m9t05u_00_odBoxOk 7
      ⟨631, 647, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_31 :
    m9t05u_00_odBoxOk 7
      ⟨647, 663, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_32 :
    m9t05u_00_odBoxOk 7
      ⟨663, 679, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_33 :
    m9t05u_00_odBoxOk 7
      ⟨679, 695, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_34 :
    m9t05u_00_odBoxOk 7
      ⟨695, 711, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_35 :
    m9t05u_00_odBoxOk 7
      ⟨711, 727, 64, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_36 :
    m9t05u_00_odBoxOk 7
      ⟨727, 743, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_37 :
    m9t05u_00_odBoxOk 7
      ⟨743, 775, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_38 :
    m9t05u_00_odBoxOk 7
      ⟨775, 807, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_39 :
    m9t05u_00_odBoxOk 7
      ⟨807, 839, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_40 :
    m9t05u_00_odBoxOk 7
      ⟨839, 871, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_41 :
    m9t05u_00_odBoxOk 7
      ⟨871, 903, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_42 :
    m9t05u_00_odBoxOk 7
      ⟨903, 935, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_43 :
    m9t05u_00_odBoxOk 7
      ⟨935, 967, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_44 :
    m9t05u_00_odBoxOk 7
      ⟨967, 999, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_45 :
    m9t05u_00_odBoxOk 7
      ⟨999, 1031, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_46 :
    m9t05u_00_odBoxOk 7
      ⟨1031, 1063, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_47 :
    m9t05u_00_odBoxOk 7
      ⟨1063, 1095, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_48 :
    m9t05u_00_odBoxOk 7
      ⟨1095, 1159, 64, 31, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_49 :
    m9t05u_00_odBoxOk 7
      ⟨1159, 1223, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_50 :
    m9t05u_00_odBoxOk 7
      ⟨1223, 1287, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_51 :
    m9t05u_00_odBoxOk 7
      ⟨1287, 1351, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_52 :
    m9t05u_00_odBoxOk 7
      ⟨1351, 1415, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_53 :
    m9t05u_00_odBoxOk 7
      ⟨1415, 1479, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_54 :
    m9t05u_00_odBoxOk 7
      ⟨1479, 1543, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_55 :
    m9t05u_00_odBoxOk 7
      ⟨1543, 1607, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_56 :
    m9t05u_00_odBoxOk 7
      ⟨1607, 1671, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_57 :
    m9t05u_00_odBoxOk 7
      ⟨1671, 1735, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_58 :
    m9t05u_00_odBoxOk 7
      ⟨1735, 1799, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_59 :
    m9t05u_00_odBoxOk 7
      ⟨1799, 1927, 64, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_60 :
    m9t05u_00_odBoxOk 7
      ⟨1927, 2055, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_61 :
    m9t05u_00_odBoxOk 7
      ⟨2055, 2183, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_62 :
    m9t05u_00_odBoxOk 7
      ⟨2183, 2311, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_63 :
    m9t05u_00_odBoxOk 7
      ⟨2311, 2439, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_64 :
    m9t05u_00_odBoxOk 7
      ⟨2439, 2567, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_65 :
    m9t05u_00_odBoxOk 7
      ⟨2567, 2695, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_66 :
    m9t05u_00_odBoxOk 7
      ⟨2695, 2823, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_67 :
    m9t05u_00_odBoxOk 7
      ⟨5646, 5895, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05u_00_od7_68 :
    m9t05u_00_odBoxOk 7
      ⟨5895, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t05u_00_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_00_pPos m9t05u_00_pNeg m9t05u_00_pPosCol m9t05u_00_pNegCol
      2064 2066 5576 5577 4000 7
      48 1 8 1 m9t05u_00_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05u_00_od7_68 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
