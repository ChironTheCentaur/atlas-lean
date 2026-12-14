/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B08Core

/-!
# Mixed Odd Chunk 9 for `[0.51805,0.5184]x[1.3992,1.3994]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `b6r4b_08` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4b_08_od9_0 :
    b6r4b_08_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_1 :
    b6r4b_08_odBoxOk 9
      ⟨161, 163, 16, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_2 :
    b6r4b_08_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_3 :
    b6r4b_08_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_4 :
    b6r4b_08_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_5 :
    b6r4b_08_odBoxOk 9
      ⟨166, 167, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_6 :
    b6r4b_08_odBoxOk 9
      ⟨167, 168, 16, 38, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_7 :
    b6r4b_08_odBoxOk 9
      ⟨336, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_8 :
    b6r4b_08_odBoxOk 9
      ⟨337, 338, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_9 :
    b6r4b_08_odBoxOk 9
      ⟨676, 677, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_10 :
    b6r4b_08_odBoxOk 9
      ⟨677, 678, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_11 :
    b6r4b_08_odBoxOk 9
      ⟨678, 679, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_12 :
    b6r4b_08_odBoxOk 9
      ⟨679, 680, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_13 :
    b6r4b_08_odBoxOk 9
      ⟨680, 681, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_14 :
    b6r4b_08_odBoxOk 9
      ⟨681, 683, 64, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_15 :
    b6r4b_08_odBoxOk 9
      ⟨683, 685, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_16 :
    b6r4b_08_odBoxOk 9
      ⟨685, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_17 :
    b6r4b_08_odBoxOk 9
      ⟨687, 691, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_18 :
    b6r4b_08_odBoxOk 9
      ⟨691, 695, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_19 :
    b6r4b_08_odBoxOk 9
      ⟨695, 699, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_20 :
    b6r4b_08_odBoxOk 9
      ⟨699, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_21 :
    b6r4b_08_odBoxOk 9
      ⟨703, 711, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_22 :
    b6r4b_08_odBoxOk 9
      ⟨711, 719, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_23 :
    b6r4b_08_odBoxOk 9
      ⟨719, 727, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_24 :
    b6r4b_08_odBoxOk 9
      ⟨727, 735, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_25 :
    b6r4b_08_odBoxOk 9
      ⟨735, 743, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_26 :
    b6r4b_08_odBoxOk 9
      ⟨743, 759, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_27 :
    b6r4b_08_odBoxOk 9
      ⟨759, 775, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_28 :
    b6r4b_08_odBoxOk 9
      ⟨775, 791, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_29 :
    b6r4b_08_odBoxOk 9
      ⟨791, 807, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_30 :
    b6r4b_08_odBoxOk 9
      ⟨807, 823, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_31 :
    b6r4b_08_odBoxOk 9
      ⟨823, 839, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_32 :
    b6r4b_08_odBoxOk 9
      ⟨839, 855, 64, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_33 :
    b6r4b_08_odBoxOk 9
      ⟨855, 887, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_34 :
    b6r4b_08_odBoxOk 9
      ⟨887, 919, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_35 :
    b6r4b_08_odBoxOk 9
      ⟨919, 951, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_36 :
    b6r4b_08_odBoxOk 9
      ⟨951, 983, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_37 :
    b6r4b_08_odBoxOk 9
      ⟨983, 1015, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_38 :
    b6r4b_08_odBoxOk 9
      ⟨1015, 1047, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_39 :
    b6r4b_08_odBoxOk 9
      ⟨1047, 1079, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_40 :
    b6r4b_08_odBoxOk 9
      ⟨1079, 1111, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_41 :
    b6r4b_08_odBoxOk 9
      ⟨1111, 1143, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_42 :
    b6r4b_08_odBoxOk 9
      ⟨1143, 1175, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_43 :
    b6r4b_08_odBoxOk 9
      ⟨1175, 1207, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_44 :
    b6r4b_08_odBoxOk 9
      ⟨1207, 1239, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_45 :
    b6r4b_08_odBoxOk 9
      ⟨1239, 1303, 64, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_46 :
    b6r4b_08_odBoxOk 9
      ⟨1303, 1367, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_47 :
    b6r4b_08_odBoxOk 9
      ⟨1367, 1431, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_48 :
    b6r4b_08_odBoxOk 9
      ⟨1431, 1495, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_49 :
    b6r4b_08_odBoxOk 9
      ⟨1495, 1559, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_50 :
    b6r4b_08_odBoxOk 9
      ⟨1559, 1623, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_51 :
    b6r4b_08_odBoxOk 9
      ⟨1623, 1687, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_52 :
    b6r4b_08_odBoxOk 9
      ⟨1687, 1751, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_53 :
    b6r4b_08_odBoxOk 9
      ⟨1751, 1815, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_54 :
    b6r4b_08_odBoxOk 9
      ⟨1815, 1879, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_55 :
    b6r4b_08_odBoxOk 9
      ⟨1879, 1943, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_56 :
    b6r4b_08_odBoxOk 9
      ⟨1943, 2007, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_57 :
    b6r4b_08_odBoxOk 9
      ⟨2007, 2135, 64, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_58 :
    b6r4b_08_odBoxOk 9
      ⟨2135, 2263, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_59 :
    b6r4b_08_odBoxOk 9
      ⟨2263, 2391, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_60 :
    b6r4b_08_odBoxOk 9
      ⟨2391, 2519, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_61 :
    b6r4b_08_odBoxOk 9
      ⟨2519, 2647, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_62 :
    b6r4b_08_odBoxOk 9
      ⟨2647, 2775, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_63 :
    b6r4b_08_odBoxOk 9
      ⟨2775, 2903, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od9_64 :
    b6r4b_08_odBoxOk 9
      ⟨2903, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6r4b_08_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_08_pPos b6r4b_08_pNeg b6r4b_08_pPosCol b6r4b_08_pNegCol
      10361 10368 27984 27988 20000 9
      48 1 10 1 b6r4b_08_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od9_64 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
