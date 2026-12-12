/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0404bbabbCore

/-!
# Mixed Odd Chunk 9 for `[0.516875,0.517]x[1.390125,1.39025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t04_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t04_04bbabb_od9_0 :
    m9t04_04bbabb_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_1 :
    m9t04_04bbabb_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_2 :
    m9t04_04bbabb_odBoxOk 9
      ⟨81, 82, 8, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_3 :
    m9t04_04bbabb_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_4 :
    m9t04_04bbabb_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_5 :
    m9t04_04bbabb_odBoxOk 9
      ⟨166, 167, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_6 :
    m9t04_04bbabb_odBoxOk 9
      ⟨167, 168, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_7 :
    m9t04_04bbabb_odBoxOk 9
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_8 :
    m9t04_04bbabb_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_9 :
    m9t04_04bbabb_odBoxOk 9
      ⟨338, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_10 :
    m9t04_04bbabb_odBoxOk 9
      ⟨339, 340, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_11 :
    m9t04_04bbabb_odBoxOk 9
      ⟨680, 681, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_12 :
    m9t04_04bbabb_odBoxOk 9
      ⟨681, 682, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_13 :
    m9t04_04bbabb_odBoxOk 9
      ⟨341, 342, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_14 :
    m9t04_04bbabb_odBoxOk 9
      ⟨342, 343, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_15 :
    m9t04_04bbabb_odBoxOk 9
      ⟨343, 344, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_16 :
    m9t04_04bbabb_odBoxOk 9
      ⟨344, 345, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_17 :
    m9t04_04bbabb_odBoxOk 9
      ⟨345, 347, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_18 :
    m9t04_04bbabb_odBoxOk 9
      ⟨347, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_19 :
    m9t04_04bbabb_odBoxOk 9
      ⟨349, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_20 :
    m9t04_04bbabb_odBoxOk 9
      ⟨351, 355, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_21 :
    m9t04_04bbabb_odBoxOk 9
      ⟨355, 359, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_22 :
    m9t04_04bbabb_odBoxOk 9
      ⟨359, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_23 :
    m9t04_04bbabb_odBoxOk 9
      ⟨363, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_24 :
    m9t04_04bbabb_odBoxOk 9
      ⟨367, 371, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_25 :
    m9t04_04bbabb_odBoxOk 9
      ⟨371, 379, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_26 :
    m9t04_04bbabb_odBoxOk 9
      ⟨379, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_27 :
    m9t04_04bbabb_odBoxOk 9
      ⟨387, 395, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_28 :
    m9t04_04bbabb_odBoxOk 9
      ⟨395, 403, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_29 :
    m9t04_04bbabb_odBoxOk 9
      ⟨403, 411, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_30 :
    m9t04_04bbabb_odBoxOk 9
      ⟨411, 419, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_31 :
    m9t04_04bbabb_odBoxOk 9
      ⟨419, 427, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_32 :
    m9t04_04bbabb_odBoxOk 9
      ⟨427, 443, 32, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_33 :
    m9t04_04bbabb_odBoxOk 9
      ⟨443, 459, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_34 :
    m9t04_04bbabb_odBoxOk 9
      ⟨459, 475, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_35 :
    m9t04_04bbabb_odBoxOk 9
      ⟨475, 491, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_36 :
    m9t04_04bbabb_odBoxOk 9
      ⟨491, 507, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_37 :
    m9t04_04bbabb_odBoxOk 9
      ⟨507, 523, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_38 :
    m9t04_04bbabb_odBoxOk 9
      ⟨523, 539, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_39 :
    m9t04_04bbabb_odBoxOk 9
      ⟨539, 555, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_40 :
    m9t04_04bbabb_odBoxOk 9
      ⟨555, 571, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_41 :
    m9t04_04bbabb_odBoxOk 9
      ⟨571, 587, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_42 :
    m9t04_04bbabb_odBoxOk 9
      ⟨587, 603, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_43 :
    m9t04_04bbabb_odBoxOk 9
      ⟨603, 635, 32, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_44 :
    m9t04_04bbabb_odBoxOk 9
      ⟨635, 667, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_45 :
    m9t04_04bbabb_odBoxOk 9
      ⟨667, 699, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_46 :
    m9t04_04bbabb_odBoxOk 9
      ⟨699, 731, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_47 :
    m9t04_04bbabb_odBoxOk 9
      ⟨731, 763, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_48 :
    m9t04_04bbabb_odBoxOk 9
      ⟨763, 795, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_49 :
    m9t04_04bbabb_odBoxOk 9
      ⟨795, 827, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_50 :
    m9t04_04bbabb_odBoxOk 9
      ⟨827, 859, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_51 :
    m9t04_04bbabb_odBoxOk 9
      ⟨859, 891, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_52 :
    m9t04_04bbabb_odBoxOk 9
      ⟨891, 923, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_53 :
    m9t04_04bbabb_odBoxOk 9
      ⟨923, 955, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_54 :
    m9t04_04bbabb_odBoxOk 9
      ⟨955, 987, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_55 :
    m9t04_04bbabb_odBoxOk 9
      ⟨987, 1019, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_56 :
    m9t04_04bbabb_odBoxOk 9
      ⟨1019, 1051, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_57 :
    m9t04_04bbabb_odBoxOk 9
      ⟨1051, 1083, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_58 :
    m9t04_04bbabb_odBoxOk 9
      ⟨1083, 1147, 32, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_59 :
    m9t04_04bbabb_odBoxOk 9
      ⟨1147, 1211, 32, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_60 :
    m9t04_04bbabb_odBoxOk 9
      ⟨1211, 1275, 32, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_61 :
    m9t04_04bbabb_odBoxOk 9
      ⟨1275, 1339, 32, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_62 :
    m9t04_04bbabb_odBoxOk 9
      ⟨1339, 1403, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_63 :
    m9t04_04bbabb_odBoxOk 9
      ⟨1403, 1467, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od9_64 :
    m9t04_04bbabb_odBoxOk 9
      ⟨1467, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t04_04bbabb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbabb_pPos m9t04_04bbabb_pNeg m9t04_04bbabb_pPosCol m9t04_04bbabb_pNegCol
      4135 4136 11121 11122 8000 9
      48 1 10 1 m9t04_04bbabb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od9_64 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
