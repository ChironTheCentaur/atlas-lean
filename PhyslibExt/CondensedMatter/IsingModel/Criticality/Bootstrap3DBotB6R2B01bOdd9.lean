/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2B01bCore

/-!
# Mixed Odd Chunk 9 for `[0.517875,0.51805]x[1.398,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `b6r2b_01b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2b_01b_od9_0 :
    b6r2b_01b_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_1 :
    b6r2b_01b_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_2 :
    b6r2b_01b_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_3 :
    b6r2b_01b_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_4 :
    b6r2b_01b_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_5 :
    b6r2b_01b_odBoxOk 9
      ⟨165, 166, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_6 :
    b6r2b_01b_odBoxOk 9
      ⟨166, 167, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_7 :
    b6r2b_01b_odBoxOk 9
      ⟨334, 335, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_8 :
    b6r2b_01b_odBoxOk 9
      ⟨335, 336, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_9 :
    b6r2b_01b_odBoxOk 9
      ⟨336, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_10 :
    b6r2b_01b_odBoxOk 9
      ⟨674, 675, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_11 :
    b6r2b_01b_odBoxOk 9
      ⟨675, 676, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_12 :
    b6r2b_01b_odBoxOk 9
      ⟨676, 677, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_13 :
    b6r2b_01b_odBoxOk 9
      ⟨677, 678, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_14 :
    b6r2b_01b_odBoxOk 9
      ⟨678, 679, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_15 :
    b6r2b_01b_odBoxOk 9
      ⟨679, 681, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_16 :
    b6r2b_01b_odBoxOk 9
      ⟨681, 683, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_17 :
    b6r2b_01b_odBoxOk 9
      ⟨683, 685, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_18 :
    b6r2b_01b_odBoxOk 9
      ⟨685, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_19 :
    b6r2b_01b_odBoxOk 9
      ⟨687, 691, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_20 :
    b6r2b_01b_odBoxOk 9
      ⟨691, 695, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_21 :
    b6r2b_01b_odBoxOk 9
      ⟨695, 699, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_22 :
    b6r2b_01b_odBoxOk 9
      ⟨699, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_23 :
    b6r2b_01b_odBoxOk 9
      ⟨703, 711, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_24 :
    b6r2b_01b_odBoxOk 9
      ⟨711, 719, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_25 :
    b6r2b_01b_odBoxOk 9
      ⟨719, 727, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_26 :
    b6r2b_01b_odBoxOk 9
      ⟨727, 735, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_27 :
    b6r2b_01b_odBoxOk 9
      ⟨735, 743, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_28 :
    b6r2b_01b_odBoxOk 9
      ⟨743, 759, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_29 :
    b6r2b_01b_odBoxOk 9
      ⟨759, 775, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_30 :
    b6r2b_01b_odBoxOk 9
      ⟨775, 791, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_31 :
    b6r2b_01b_odBoxOk 9
      ⟨791, 807, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_32 :
    b6r2b_01b_odBoxOk 9
      ⟨807, 823, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_33 :
    b6r2b_01b_odBoxOk 9
      ⟨823, 839, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_34 :
    b6r2b_01b_odBoxOk 9
      ⟨839, 855, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_35 :
    b6r2b_01b_odBoxOk 9
      ⟨855, 871, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_36 :
    b6r2b_01b_odBoxOk 9
      ⟨871, 903, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_37 :
    b6r2b_01b_odBoxOk 9
      ⟨903, 935, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_38 :
    b6r2b_01b_odBoxOk 9
      ⟨935, 967, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_39 :
    b6r2b_01b_odBoxOk 9
      ⟨967, 999, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_40 :
    b6r2b_01b_odBoxOk 9
      ⟨999, 1031, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_41 :
    b6r2b_01b_odBoxOk 9
      ⟨1031, 1063, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_42 :
    b6r2b_01b_odBoxOk 9
      ⟨1063, 1095, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_43 :
    b6r2b_01b_odBoxOk 9
      ⟨1095, 1127, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_44 :
    b6r2b_01b_odBoxOk 9
      ⟨1127, 1159, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_45 :
    b6r2b_01b_odBoxOk 9
      ⟨1159, 1191, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_46 :
    b6r2b_01b_odBoxOk 9
      ⟨1191, 1223, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_47 :
    b6r2b_01b_odBoxOk 9
      ⟨1223, 1255, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_48 :
    b6r2b_01b_odBoxOk 9
      ⟨1255, 1287, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_49 :
    b6r2b_01b_odBoxOk 9
      ⟨1287, 1319, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_50 :
    b6r2b_01b_odBoxOk 9
      ⟨1319, 1383, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_51 :
    b6r2b_01b_odBoxOk 9
      ⟨1383, 1447, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_52 :
    b6r2b_01b_odBoxOk 9
      ⟨1447, 1511, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_53 :
    b6r2b_01b_odBoxOk 9
      ⟨1511, 1575, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_54 :
    b6r2b_01b_odBoxOk 9
      ⟨1575, 1639, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_55 :
    b6r2b_01b_odBoxOk 9
      ⟨1639, 1703, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_56 :
    b6r2b_01b_odBoxOk 9
      ⟨1703, 1767, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_57 :
    b6r2b_01b_odBoxOk 9
      ⟨1767, 1831, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_58 :
    b6r2b_01b_odBoxOk 9
      ⟨1831, 1895, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_59 :
    b6r2b_01b_odBoxOk 9
      ⟨1895, 1959, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_60 :
    b6r2b_01b_odBoxOk 9
      ⟨1959, 2023, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_61 :
    b6r2b_01b_odBoxOk 9
      ⟨2023, 2087, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_62 :
    b6r2b_01b_odBoxOk 9
      ⟨2087, 2215, 64, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_63 :
    b6r2b_01b_odBoxOk 9
      ⟨2215, 2343, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_64 :
    b6r2b_01b_odBoxOk 9
      ⟨2343, 2471, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_65 :
    b6r2b_01b_odBoxOk 9
      ⟨2471, 2599, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_66 :
    b6r2b_01b_odBoxOk 9
      ⟨2599, 2727, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_67 :
    b6r2b_01b_odBoxOk 9
      ⟨2727, 2855, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_68 :
    b6r2b_01b_odBoxOk 9
      ⟨5710, 5927, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2b_01b_od9_69 :
    b6r2b_01b_odBoxOk 9
      ⟨5927, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r2b_01b_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2b_01b_pPos b6r2b_01b_pNeg b6r2b_01b_pPosCol b6r2b_01b_pNegCol
      20715 20722 55920 55940 40000 9
      48 1 10 1 b6r2b_01b_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2b_01b_od9_69 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
