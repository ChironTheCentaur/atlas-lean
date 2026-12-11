/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1207Core

/-!
# Mixed Odd Chunk 9 for `[0.516,0.517]x[1.4075,1.408]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t12_07` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t12_07_od9_0 :
    m9t12_07_odBoxOk 9
      ⟨80, 81, 8, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_1 :
    m9t12_07_odBoxOk 9
      ⟨81, 82, 8, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_2 :
    m9t12_07_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_3 :
    m9t12_07_odBoxOk 9
      ⟨165, 166, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_4 :
    m9t12_07_odBoxOk 9
      ⟨166, 167, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_5 :
    m9t12_07_odBoxOk 9
      ⟨167, 168, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_6 :
    m9t12_07_odBoxOk 9
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_7 :
    m9t12_07_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_8 :
    m9t12_07_odBoxOk 9
      ⟨338, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_9 :
    m9t12_07_odBoxOk 9
      ⟨339, 340, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_10 :
    m9t12_07_odBoxOk 9
      ⟨340, 341, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_11 :
    m9t12_07_odBoxOk 9
      ⟨341, 342, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_12 :
    m9t12_07_odBoxOk 9
      ⟨342, 343, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_13 :
    m9t12_07_odBoxOk 9
      ⟨343, 344, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_14 :
    m9t12_07_odBoxOk 9
      ⟨344, 345, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_15 :
    m9t12_07_odBoxOk 9
      ⟨345, 346, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_16 :
    m9t12_07_odBoxOk 9
      ⟨346, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_17 :
    m9t12_07_odBoxOk 9
      ⟨347, 349, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_18 :
    m9t12_07_odBoxOk 9
      ⟨349, 351, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_19 :
    m9t12_07_odBoxOk 9
      ⟨351, 353, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_20 :
    m9t12_07_odBoxOk 9
      ⟨353, 355, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_21 :
    m9t12_07_odBoxOk 9
      ⟨355, 357, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_22 :
    m9t12_07_odBoxOk 9
      ⟨357, 359, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_23 :
    m9t12_07_odBoxOk 9
      ⟨359, 363, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_24 :
    m9t12_07_odBoxOk 9
      ⟨363, 367, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_25 :
    m9t12_07_odBoxOk 9
      ⟨367, 371, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_26 :
    m9t12_07_odBoxOk 9
      ⟨371, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_27 :
    m9t12_07_odBoxOk 9
      ⟨375, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_28 :
    m9t12_07_odBoxOk 9
      ⟨379, 383, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_29 :
    m9t12_07_odBoxOk 9
      ⟨383, 387, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_30 :
    m9t12_07_odBoxOk 9
      ⟨387, 395, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_31 :
    m9t12_07_odBoxOk 9
      ⟨395, 403, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_32 :
    m9t12_07_odBoxOk 9
      ⟨403, 411, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_33 :
    m9t12_07_odBoxOk 9
      ⟨411, 419, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_34 :
    m9t12_07_odBoxOk 9
      ⟨419, 427, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_35 :
    m9t12_07_odBoxOk 9
      ⟨427, 435, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_36 :
    m9t12_07_odBoxOk 9
      ⟨435, 443, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_37 :
    m9t12_07_odBoxOk 9
      ⟨443, 451, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_38 :
    m9t12_07_odBoxOk 9
      ⟨451, 467, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_39 :
    m9t12_07_odBoxOk 9
      ⟨467, 483, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_40 :
    m9t12_07_odBoxOk 9
      ⟨483, 499, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_41 :
    m9t12_07_odBoxOk 9
      ⟨499, 515, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_42 :
    m9t12_07_odBoxOk 9
      ⟨515, 531, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_43 :
    m9t12_07_odBoxOk 9
      ⟨531, 547, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_44 :
    m9t12_07_odBoxOk 9
      ⟨547, 563, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_45 :
    m9t12_07_odBoxOk 9
      ⟨563, 579, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_46 :
    m9t12_07_odBoxOk 9
      ⟨579, 611, 32, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_47 :
    m9t12_07_odBoxOk 9
      ⟨611, 643, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_48 :
    m9t12_07_odBoxOk 9
      ⟨643, 675, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_49 :
    m9t12_07_odBoxOk 9
      ⟨675, 707, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_50 :
    m9t12_07_odBoxOk 9
      ⟨707, 739, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_51 :
    m9t12_07_odBoxOk 9
      ⟨739, 771, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_52 :
    m9t12_07_odBoxOk 9
      ⟨771, 803, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_53 :
    m9t12_07_odBoxOk 9
      ⟨803, 835, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_54 :
    m9t12_07_odBoxOk 9
      ⟨835, 867, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_55 :
    m9t12_07_odBoxOk 9
      ⟨867, 931, 32, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_56 :
    m9t12_07_odBoxOk 9
      ⟨931, 995, 32, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_57 :
    m9t12_07_odBoxOk 9
      ⟨995, 1059, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_58 :
    m9t12_07_odBoxOk 9
      ⟨1059, 1123, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_59 :
    m9t12_07_odBoxOk 9
      ⟨1123, 1187, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_60 :
    m9t12_07_odBoxOk 9
      ⟨1187, 1251, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_61 :
    m9t12_07_odBoxOk 9
      ⟨1251, 1315, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_62 :
    m9t12_07_odBoxOk 9
      ⟨1315, 1379, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_63 :
    m9t12_07_odBoxOk 9
      ⟨1379, 1443, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od9_64 :
    m9t12_07_odBoxOk 9
      ⟨1443, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t12_07_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_07_pPos m9t12_07_pNeg m9t12_07_pPosCol m9t12_07_pNegCol
      1032 1034 2815 2816 2000 9
      48 1 10 1 m9t12_07_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od9_64 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
