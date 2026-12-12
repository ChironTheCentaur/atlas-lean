/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0500aaaabCore

/-!
# Mixed Odd Chunk 9 for `[0.515,0.515125]x[1.392125,1.39225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t05_00aaaab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05_00aaaab_od9_0 :
    m9t05_00aaaab_odBoxOk 9
      ⟨80, 81, 8, 38, 10, 4, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_1 :
    m9t05_00aaaab_odBoxOk 9
      ⟨81, 82, 8, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_2 :
    m9t05_00aaaab_odBoxOk 9
      ⟨82, 83, 8, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_3 :
    m9t05_00aaaab_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_4 :
    m9t05_00aaaab_odBoxOk 9
      ⟨167, 168, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_5 :
    m9t05_00aaaab_odBoxOk 9
      ⟨168, 169, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_6 :
    m9t05_00aaaab_odBoxOk 9
      ⟨338, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_7 :
    m9t05_00aaaab_odBoxOk 9
      ⟨339, 340, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_8 :
    m9t05_00aaaab_odBoxOk 9
      ⟨340, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_9 :
    m9t05_00aaaab_odBoxOk 9
      ⟨341, 342, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_10 :
    m9t05_00aaaab_odBoxOk 9
      ⟨342, 343, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_11 :
    m9t05_00aaaab_odBoxOk 9
      ⟨343, 344, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_12 :
    m9t05_00aaaab_odBoxOk 9
      ⟨172, 173, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_13 :
    m9t05_00aaaab_odBoxOk 9
      ⟨173, 174, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_14 :
    m9t05_00aaaab_odBoxOk 9
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_15 :
    m9t05_00aaaab_odBoxOk 9
      ⟨175, 177, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_16 :
    m9t05_00aaaab_odBoxOk 9
      ⟨177, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_17 :
    m9t05_00aaaab_odBoxOk 9
      ⟨179, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_18 :
    m9t05_00aaaab_odBoxOk 9
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_19 :
    m9t05_00aaaab_odBoxOk 9
      ⟨183, 187, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_20 :
    m9t05_00aaaab_odBoxOk 9
      ⟨187, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_21 :
    m9t05_00aaaab_odBoxOk 9
      ⟨191, 195, 16, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_22 :
    m9t05_00aaaab_odBoxOk 9
      ⟨195, 199, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_23 :
    m9t05_00aaaab_odBoxOk 9
      ⟨199, 203, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_24 :
    m9t05_00aaaab_odBoxOk 9
      ⟨203, 211, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_25 :
    m9t05_00aaaab_odBoxOk 9
      ⟨211, 219, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_26 :
    m9t05_00aaaab_odBoxOk 9
      ⟨219, 227, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_27 :
    m9t05_00aaaab_odBoxOk 9
      ⟨227, 235, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_28 :
    m9t05_00aaaab_odBoxOk 9
      ⟨235, 243, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_29 :
    m9t05_00aaaab_odBoxOk 9
      ⟨243, 251, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_30 :
    m9t05_00aaaab_odBoxOk 9
      ⟨251, 259, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_31 :
    m9t05_00aaaab_odBoxOk 9
      ⟨259, 267, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_32 :
    m9t05_00aaaab_odBoxOk 9
      ⟨267, 275, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_33 :
    m9t05_00aaaab_odBoxOk 9
      ⟨275, 291, 16, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_34 :
    m9t05_00aaaab_odBoxOk 9
      ⟨291, 307, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_35 :
    m9t05_00aaaab_odBoxOk 9
      ⟨307, 323, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_36 :
    m9t05_00aaaab_odBoxOk 9
      ⟨323, 339, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_37 :
    m9t05_00aaaab_odBoxOk 9
      ⟨339, 355, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_38 :
    m9t05_00aaaab_odBoxOk 9
      ⟨355, 371, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_39 :
    m9t05_00aaaab_odBoxOk 9
      ⟨371, 387, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_40 :
    m9t05_00aaaab_odBoxOk 9
      ⟨387, 403, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_41 :
    m9t05_00aaaab_odBoxOk 9
      ⟨403, 419, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_42 :
    m9t05_00aaaab_odBoxOk 9
      ⟨419, 435, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_43 :
    m9t05_00aaaab_odBoxOk 9
      ⟨435, 451, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_44 :
    m9t05_00aaaab_odBoxOk 9
      ⟨451, 483, 16, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_45 :
    m9t05_00aaaab_odBoxOk 9
      ⟨483, 515, 16, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_46 :
    m9t05_00aaaab_odBoxOk 9
      ⟨515, 547, 16, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_47 :
    m9t05_00aaaab_odBoxOk 9
      ⟨547, 579, 16, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_48 :
    m9t05_00aaaab_odBoxOk 9
      ⟨579, 611, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_49 :
    m9t05_00aaaab_odBoxOk 9
      ⟨611, 643, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_50 :
    m9t05_00aaaab_odBoxOk 9
      ⟨643, 675, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_51 :
    m9t05_00aaaab_odBoxOk 9
      ⟨675, 707, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_52 :
    m9t05_00aaaab_odBoxOk 9
      ⟨1414, 1475, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_00aaaab_od9_53 :
    m9t05_00aaaab_odBoxOk 9
      ⟨1475, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t05_00aaaab_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_00aaaab_pPos m9t05_00aaaab_pNeg m9t05_00aaaab_pPosCol m9t05_00aaaab_pNegCol
      4120 4121 11137 11138 8000 9
      48 1 10 1 m9t05_00aaaab_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_00aaaab_od9_53 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
