/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BS01Core

/-!
# Mixed Odd Chunk 9 for `[0.5177,0.5184]x[1.3915,1.392]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `b5bs_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bs_01_od9_0 :
    b5bs_01_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_1 :
    b5bs_01_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_2 :
    b5bs_01_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_3 :
    b5bs_01_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_4 :
    b5bs_01_odBoxOk 9
      ⟨164, 165, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_5 :
    b5bs_01_odBoxOk 9
      ⟨165, 166, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_6 :
    b5bs_01_odBoxOk 9
      ⟨166, 167, 16, 38, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_7 :
    b5bs_01_odBoxOk 9
      ⟨334, 335, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_8 :
    b5bs_01_odBoxOk 9
      ⟨335, 336, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_9 :
    b5bs_01_odBoxOk 9
      ⟨336, 337, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_10 :
    b5bs_01_odBoxOk 9
      ⟨674, 675, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_11 :
    b5bs_01_odBoxOk 9
      ⟨675, 676, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_12 :
    b5bs_01_odBoxOk 9
      ⟨676, 677, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_13 :
    b5bs_01_odBoxOk 9
      ⟨677, 678, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_14 :
    b5bs_01_odBoxOk 9
      ⟨339, 340, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_15 :
    b5bs_01_odBoxOk 9
      ⟨340, 341, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_16 :
    b5bs_01_odBoxOk 9
      ⟨341, 342, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_17 :
    b5bs_01_odBoxOk 9
      ⟨342, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_18 :
    b5bs_01_odBoxOk 9
      ⟨343, 345, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_19 :
    b5bs_01_odBoxOk 9
      ⟨345, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_20 :
    b5bs_01_odBoxOk 9
      ⟨347, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_21 :
    b5bs_01_odBoxOk 9
      ⟨349, 351, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_22 :
    b5bs_01_odBoxOk 9
      ⟨351, 355, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_23 :
    b5bs_01_odBoxOk 9
      ⟨355, 359, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_24 :
    b5bs_01_odBoxOk 9
      ⟨359, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_25 :
    b5bs_01_odBoxOk 9
      ⟨363, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_26 :
    b5bs_01_odBoxOk 9
      ⟨367, 371, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_27 :
    b5bs_01_odBoxOk 9
      ⟨371, 375, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_28 :
    b5bs_01_odBoxOk 9
      ⟨375, 383, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_29 :
    b5bs_01_odBoxOk 9
      ⟨383, 391, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_30 :
    b5bs_01_odBoxOk 9
      ⟨391, 399, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_31 :
    b5bs_01_odBoxOk 9
      ⟨399, 407, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_32 :
    b5bs_01_odBoxOk 9
      ⟨407, 415, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_33 :
    b5bs_01_odBoxOk 9
      ⟨415, 423, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_34 :
    b5bs_01_odBoxOk 9
      ⟨423, 431, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_35 :
    b5bs_01_odBoxOk 9
      ⟨431, 439, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_36 :
    b5bs_01_odBoxOk 9
      ⟨439, 455, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_37 :
    b5bs_01_odBoxOk 9
      ⟨455, 471, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_38 :
    b5bs_01_odBoxOk 9
      ⟨471, 487, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_39 :
    b5bs_01_odBoxOk 9
      ⟨487, 503, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_40 :
    b5bs_01_odBoxOk 9
      ⟨503, 519, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_41 :
    b5bs_01_odBoxOk 9
      ⟨519, 535, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_42 :
    b5bs_01_odBoxOk 9
      ⟨535, 551, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_43 :
    b5bs_01_odBoxOk 9
      ⟨551, 567, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_44 :
    b5bs_01_odBoxOk 9
      ⟨567, 583, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_45 :
    b5bs_01_odBoxOk 9
      ⟨583, 599, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_46 :
    b5bs_01_odBoxOk 9
      ⟨599, 615, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_47 :
    b5bs_01_odBoxOk 9
      ⟨615, 631, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_48 :
    b5bs_01_odBoxOk 9
      ⟨631, 647, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_49 :
    b5bs_01_odBoxOk 9
      ⟨647, 679, 32, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_50 :
    b5bs_01_odBoxOk 9
      ⟨679, 711, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_51 :
    b5bs_01_odBoxOk 9
      ⟨711, 743, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_52 :
    b5bs_01_odBoxOk 9
      ⟨743, 775, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_53 :
    b5bs_01_odBoxOk 9
      ⟨775, 807, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_54 :
    b5bs_01_odBoxOk 9
      ⟨807, 839, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_55 :
    b5bs_01_odBoxOk 9
      ⟨839, 871, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_56 :
    b5bs_01_odBoxOk 9
      ⟨871, 903, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_57 :
    b5bs_01_odBoxOk 9
      ⟨903, 935, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_58 :
    b5bs_01_odBoxOk 9
      ⟨935, 967, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_59 :
    b5bs_01_odBoxOk 9
      ⟨967, 999, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_60 :
    b5bs_01_odBoxOk 9
      ⟨999, 1031, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_61 :
    b5bs_01_odBoxOk 9
      ⟨1031, 1095, 32, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_62 :
    b5bs_01_odBoxOk 9
      ⟨1095, 1159, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_63 :
    b5bs_01_odBoxOk 9
      ⟨1159, 1223, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_64 :
    b5bs_01_odBoxOk 9
      ⟨1223, 1287, 32, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_65 :
    b5bs_01_odBoxOk 9
      ⟨1287, 1351, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_66 :
    b5bs_01_odBoxOk 9
      ⟨1351, 1415, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_67 :
    b5bs_01_odBoxOk 9
      ⟨2830, 2951, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_01_od9_68 :
    b5bs_01_odBoxOk 9
      ⟨2951, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b5bs_01_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_01_pPos b5bs_01_pNeg b5bs_01_pPosCol b5bs_01_pNegCol
      5177 5184 13915 13920 10000 9
      48 1 10 1 b5bs_01_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_01_od9_68 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
