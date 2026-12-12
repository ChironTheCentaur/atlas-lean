/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Cap01Core

/-!
# Mixed Odd Continuum Chunk 5 for `[0.501875, 0.5030] x [1.0975, 1.1080]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `lm1Cap01` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Cap01_od5_0 :
    lm1Cap01_odBoxOk 5 ⟨48, 49, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_1 :
    lm1Cap01_odBoxOk 5 ⟨49, 50, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_2 :
    lm1Cap01_odBoxOk 5 ⟨50, 51, 8, 34, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_3 :
    lm1Cap01_odBoxOk 5 ⟨102, 103, 16, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_4 :
    lm1Cap01_odBoxOk 5 ⟨103, 104, 16, 34, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_5 :
    lm1Cap01_odBoxOk 5 ⟨208, 209, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_6 :
    lm1Cap01_odBoxOk 5 ⟨209, 210, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_7 :
    lm1Cap01_odBoxOk 5 ⟨210, 211, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_8 :
    lm1Cap01_odBoxOk 5 ⟨211, 213, 32, 34, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_9 :
    lm1Cap01_odBoxOk 5 ⟨213, 215, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_10 :
    lm1Cap01_odBoxOk 5 ⟨215, 217, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_11 :
    lm1Cap01_odBoxOk 5 ⟨217, 219, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_12 :
    lm1Cap01_odBoxOk 5 ⟨219, 223, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_13 :
    lm1Cap01_odBoxOk 5 ⟨223, 227, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_14 :
    lm1Cap01_odBoxOk 5 ⟨227, 231, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_15 :
    lm1Cap01_odBoxOk 5 ⟨231, 235, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_16 :
    lm1Cap01_odBoxOk 5 ⟨235, 243, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_17 :
    lm1Cap01_odBoxOk 5 ⟨243, 251, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_18 :
    lm1Cap01_odBoxOk 5 ⟨251, 259, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_19 :
    lm1Cap01_odBoxOk 5 ⟨259, 267, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_20 :
    lm1Cap01_odBoxOk 5 ⟨267, 275, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_21 :
    lm1Cap01_odBoxOk 5 ⟨275, 283, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_22 :
    lm1Cap01_odBoxOk 5 ⟨283, 291, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_23 :
    lm1Cap01_odBoxOk 5 ⟨291, 307, 32, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_24 :
    lm1Cap01_odBoxOk 5 ⟨307, 323, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_25 :
    lm1Cap01_odBoxOk 5 ⟨323, 339, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_26 :
    lm1Cap01_odBoxOk 5 ⟨339, 355, 32, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_27 :
    lm1Cap01_odBoxOk 5 ⟨355, 371, 32, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_28 :
    lm1Cap01_odBoxOk 5 ⟨371, 387, 32, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_29 :
    lm1Cap01_odBoxOk 5 ⟨387, 403, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_30 :
    lm1Cap01_odBoxOk 5 ⟨403, 435, 32, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_31 :
    lm1Cap01_odBoxOk 5 ⟨435, 467, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_32 :
    lm1Cap01_odBoxOk 5 ⟨467, 499, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_33 :
    lm1Cap01_odBoxOk 5 ⟨499, 531, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_34 :
    lm1Cap01_odBoxOk 5 ⟨531, 563, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_35 :
    lm1Cap01_odBoxOk 5 ⟨563, 595, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_36 :
    lm1Cap01_odBoxOk 5 ⟨595, 659, 32, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_37 :
    lm1Cap01_odBoxOk 5 ⟨659, 723, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_38 :
    lm1Cap01_odBoxOk 5 ⟨723, 787, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_39 :
    lm1Cap01_odBoxOk 5 ⟨787, 851, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_40 :
    lm1Cap01_odBoxOk 5 ⟨851, 915, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_41 :
    lm1Cap01_odBoxOk 5 ⟨915, 979, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_42 :
    lm1Cap01_odBoxOk 5 ⟨979, 1043, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_43 :
    lm1Cap01_odBoxOk 5 ⟨1043, 1171, 32, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Cap01_od5_44 :
    lm1Cap01_odBoxOk 5 ⟨1171, 1280, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1Cap01_od5_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1Cap01_pPos lm1Cap01_pNeg
      lm1Cap01_pPosCol lm1Cap01_pNegCol 4015 4024 8780 8864 8000 5
      40 1 6 1 lm1Cap01_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Cap01_od5_44 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
