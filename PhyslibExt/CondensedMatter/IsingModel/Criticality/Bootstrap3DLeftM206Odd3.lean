/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM206Core

/-!
# Mixed Odd Continuum Chunk 3 for `[0.5030, 0.5045] x [1.1650, 1.1775]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `lm206` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm206_od3_0 :
    lm206_odBoxOk 3 ⟨128, 129, 32, 36, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm206_od3_1 :
    lm206_odBoxOk 3 ⟨129, 131, 32, 36, 12, 4, true⟩ = true := by
  decide +kernel
private theorem lm206_od3_2 :
    lm206_odBoxOk 3 ⟨131, 133, 32, 36, 12, 4, true⟩ = true := by
  decide +kernel
private theorem lm206_od3_3 :
    lm206_odBoxOk 3 ⟨133, 135, 32, 36, 12, 4, true⟩ = true := by
  decide +kernel
private theorem lm206_od3_4 :
    lm206_odBoxOk 3 ⟨135, 137, 32, 36, 13, 4, true⟩ = true := by
  decide +kernel
private theorem lm206_od3_5 :
    lm206_odBoxOk 3 ⟨137, 139, 32, 36, 14, 4, true⟩ = true := by
  decide +kernel
private theorem lm206_od3_6 :
    lm206_odBoxOk 3 ⟨139, 141, 32, 36, 12, 4, true⟩ = true := by
  decide +kernel
private theorem lm206_od3_7 :
    lm206_odBoxOk 3 ⟨141, 143, 32, 36, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm206_od3_8 :
    lm206_odBoxOk 3 ⟨143, 145, 32, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm206_od3_9 :
    lm206_odBoxOk 3 ⟨145, 147, 32, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_10 :
    lm206_odBoxOk 3 ⟨147, 149, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_11 :
    lm206_odBoxOk 3 ⟨149, 151, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_12 :
    lm206_odBoxOk 3 ⟨151, 153, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_13 :
    lm206_odBoxOk 3 ⟨153, 155, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_14 :
    lm206_odBoxOk 3 ⟨155, 159, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_15 :
    lm206_odBoxOk 3 ⟨159, 163, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_16 :
    lm206_odBoxOk 3 ⟨163, 167, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_17 :
    lm206_odBoxOk 3 ⟨167, 171, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_18 :
    lm206_odBoxOk 3 ⟨171, 175, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_19 :
    lm206_odBoxOk 3 ⟨175, 179, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_20 :
    lm206_odBoxOk 3 ⟨179, 187, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_21 :
    lm206_odBoxOk 3 ⟨187, 195, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_22 :
    lm206_odBoxOk 3 ⟨195, 203, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_23 :
    lm206_odBoxOk 3 ⟨203, 211, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_24 :
    lm206_odBoxOk 3 ⟨211, 219, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_25 :
    lm206_odBoxOk 3 ⟨219, 227, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_26 :
    lm206_odBoxOk 3 ⟨227, 235, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_27 :
    lm206_odBoxOk 3 ⟨235, 243, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_28 :
    lm206_odBoxOk 3 ⟨243, 251, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_29 :
    lm206_odBoxOk 3 ⟨251, 259, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_30 :
    lm206_odBoxOk 3 ⟨259, 267, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_31 :
    lm206_odBoxOk 3 ⟨267, 275, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_32 :
    lm206_odBoxOk 3 ⟨275, 283, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_33 :
    lm206_odBoxOk 3 ⟨283, 291, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_34 :
    lm206_odBoxOk 3 ⟨291, 299, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_35 :
    lm206_odBoxOk 3 ⟨299, 307, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_36 :
    lm206_odBoxOk 3 ⟨307, 323, 32, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_37 :
    lm206_odBoxOk 3 ⟨323, 339, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_38 :
    lm206_odBoxOk 3 ⟨339, 355, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_39 :
    lm206_odBoxOk 3 ⟨355, 371, 32, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_40 :
    lm206_odBoxOk 3 ⟨371, 387, 32, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_41 :
    lm206_odBoxOk 3 ⟨387, 403, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_42 :
    lm206_odBoxOk 3 ⟨403, 435, 32, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_43 :
    lm206_odBoxOk 3 ⟨435, 467, 32, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_44 :
    lm206_odBoxOk 3 ⟨467, 499, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_45 :
    lm206_odBoxOk 3 ⟨499, 531, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_46 :
    lm206_odBoxOk 3 ⟨531, 563, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_47 :
    lm206_odBoxOk 3 ⟨563, 595, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_48 :
    lm206_odBoxOk 3 ⟨595, 659, 32, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_49 :
    lm206_odBoxOk 3 ⟨659, 723, 32, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_50 :
    lm206_odBoxOk 3 ⟨723, 787, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_51 :
    lm206_odBoxOk 3 ⟨787, 851, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_52 :
    lm206_odBoxOk 3 ⟨851, 915, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_53 :
    lm206_odBoxOk 3 ⟨915, 979, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_54 :
    lm206_odBoxOk 3 ⟨979, 1043, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_55 :
    lm206_odBoxOk 3 ⟨1043, 1171, 32, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od3_56 :
    lm206_odBoxOk 3 ⟨1171, 1280, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm206_od3_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm206_pPos lm206_pNeg
      lm206_pPosCol lm206_pNegCol 1006 1009 2330 2355 2000 3
      40 1 4 1 lm206_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od3_56 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
