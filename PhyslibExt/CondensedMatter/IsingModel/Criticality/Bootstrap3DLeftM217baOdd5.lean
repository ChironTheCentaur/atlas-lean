/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM217baCore

/-!
# Mixed Odd Continuum Chunk 5 for `[0.5045, 0.5060] x [1.18375, 1.186875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [5..5]` for `lm217ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm217ba_od5_0 :
    lm217ba_odBoxOk 5 ⟨48, 49, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_1 :
    lm217ba_odBoxOk 5 ⟨49, 50, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_2 :
    lm217ba_odBoxOk 5 ⟨100, 101, 16, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_3 :
    lm217ba_odBoxOk 5 ⟨101, 102, 16, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_4 :
    lm217ba_odBoxOk 5 ⟨102, 103, 16, 34, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_5 :
    lm217ba_odBoxOk 5 ⟨103, 104, 16, 34, 12, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_6 :
    lm217ba_odBoxOk 5 ⟨208, 209, 32, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_7 :
    lm217ba_odBoxOk 5 ⟨209, 210, 32, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_8 :
    lm217ba_odBoxOk 5 ⟨210, 211, 32, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_9 :
    lm217ba_odBoxOk 5 ⟨211, 213, 32, 34, 12, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_10 :
    lm217ba_odBoxOk 5 ⟨213, 215, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_11 :
    lm217ba_odBoxOk 5 ⟨215, 217, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_12 :
    lm217ba_odBoxOk 5 ⟨217, 219, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_13 :
    lm217ba_odBoxOk 5 ⟨219, 223, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_14 :
    lm217ba_odBoxOk 5 ⟨223, 227, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_15 :
    lm217ba_odBoxOk 5 ⟨227, 231, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_16 :
    lm217ba_odBoxOk 5 ⟨231, 235, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_17 :
    lm217ba_odBoxOk 5 ⟨235, 243, 32, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_18 :
    lm217ba_odBoxOk 5 ⟨243, 251, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_19 :
    lm217ba_odBoxOk 5 ⟨251, 259, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_20 :
    lm217ba_odBoxOk 5 ⟨259, 267, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_21 :
    lm217ba_odBoxOk 5 ⟨267, 275, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_22 :
    lm217ba_odBoxOk 5 ⟨275, 283, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_23 :
    lm217ba_odBoxOk 5 ⟨283, 291, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_24 :
    lm217ba_odBoxOk 5 ⟨291, 299, 32, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_25 :
    lm217ba_odBoxOk 5 ⟨299, 307, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_26 :
    lm217ba_odBoxOk 5 ⟨307, 323, 32, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_27 :
    lm217ba_odBoxOk 5 ⟨323, 339, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_28 :
    lm217ba_odBoxOk 5 ⟨339, 355, 32, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_29 :
    lm217ba_odBoxOk 5 ⟨355, 371, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_30 :
    lm217ba_odBoxOk 5 ⟨371, 387, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_31 :
    lm217ba_odBoxOk 5 ⟨387, 403, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_32 :
    lm217ba_odBoxOk 5 ⟨403, 419, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_33 :
    lm217ba_odBoxOk 5 ⟨419, 451, 32, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_34 :
    lm217ba_odBoxOk 5 ⟨451, 483, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_35 :
    lm217ba_odBoxOk 5 ⟨483, 515, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_36 :
    lm217ba_odBoxOk 5 ⟨515, 547, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_37 :
    lm217ba_odBoxOk 5 ⟨547, 579, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_38 :
    lm217ba_odBoxOk 5 ⟨579, 611, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_39 :
    lm217ba_odBoxOk 5 ⟨611, 675, 32, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_40 :
    lm217ba_odBoxOk 5 ⟨675, 739, 32, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_41 :
    lm217ba_odBoxOk 5 ⟨739, 803, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_42 :
    lm217ba_odBoxOk 5 ⟨803, 867, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_43 :
    lm217ba_odBoxOk 5 ⟨867, 931, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_44 :
    lm217ba_odBoxOk 5 ⟨931, 995, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_45 :
    lm217ba_odBoxOk 5 ⟨995, 1059, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_46 :
    lm217ba_odBoxOk 5 ⟨1059, 1187, 32, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od5_47 :
    lm217ba_odBoxOk 5 ⟨1187, 1280, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm217ba_od5_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217ba_pPos lm217ba_pNeg
      lm217ba_pPosCol lm217ba_pNegCol 4036 4048 9470 9495 8000 5
      40 1 6 1 lm217ba_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od5_47 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
