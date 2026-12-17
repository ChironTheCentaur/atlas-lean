/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM217baCore

/-!
# Mixed Odd Continuum Chunk 4 for `[0.5045, 0.5060] x [1.18375, 1.186875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `lm217ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm217ba_od4_0 :
    lm217ba_odBoxOk 4 ⟨40, 41, 8, 35, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_1 :
    lm217ba_odBoxOk 4 ⟨41, 42, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_2 :
    lm217ba_odBoxOk 4 ⟨42, 43, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_3 :
    lm217ba_odBoxOk 4 ⟨43, 44, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_4 :
    lm217ba_odBoxOk 4 ⟨44, 45, 8, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_5 :
    lm217ba_odBoxOk 4 ⟨90, 91, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_6 :
    lm217ba_odBoxOk 4 ⟨91, 92, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_7 :
    lm217ba_odBoxOk 4 ⟨92, 93, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_8 :
    lm217ba_odBoxOk 4 ⟨93, 94, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_9 :
    lm217ba_odBoxOk 4 ⟨94, 95, 16, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_10 :
    lm217ba_odBoxOk 4 ⟨190, 191, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_11 :
    lm217ba_odBoxOk 4 ⟨191, 192, 32, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_12 :
    lm217ba_odBoxOk 4 ⟨192, 193, 32, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_13 :
    lm217ba_odBoxOk 4 ⟨193, 194, 32, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_14 :
    lm217ba_odBoxOk 4 ⟨194, 195, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_15 :
    lm217ba_odBoxOk 4 ⟨195, 197, 32, 34, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_16 :
    lm217ba_odBoxOk 4 ⟨197, 199, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_17 :
    lm217ba_odBoxOk 4 ⟨199, 201, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_18 :
    lm217ba_odBoxOk 4 ⟨201, 205, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_19 :
    lm217ba_odBoxOk 4 ⟨205, 209, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_20 :
    lm217ba_odBoxOk 4 ⟨209, 213, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_21 :
    lm217ba_odBoxOk 4 ⟨213, 217, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_22 :
    lm217ba_odBoxOk 4 ⟨217, 225, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_23 :
    lm217ba_odBoxOk 4 ⟨225, 233, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_24 :
    lm217ba_odBoxOk 4 ⟨233, 241, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_25 :
    lm217ba_odBoxOk 4 ⟨241, 249, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_26 :
    lm217ba_odBoxOk 4 ⟨249, 257, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_27 :
    lm217ba_odBoxOk 4 ⟨257, 265, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_28 :
    lm217ba_odBoxOk 4 ⟨265, 281, 32, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_29 :
    lm217ba_odBoxOk 4 ⟨281, 297, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_30 :
    lm217ba_odBoxOk 4 ⟨297, 313, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_31 :
    lm217ba_odBoxOk 4 ⟨313, 329, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_32 :
    lm217ba_odBoxOk 4 ⟨329, 345, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_33 :
    lm217ba_odBoxOk 4 ⟨345, 361, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_34 :
    lm217ba_odBoxOk 4 ⟨361, 377, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_35 :
    lm217ba_odBoxOk 4 ⟨377, 393, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_36 :
    lm217ba_odBoxOk 4 ⟨393, 409, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_37 :
    lm217ba_odBoxOk 4 ⟨409, 441, 32, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_38 :
    lm217ba_odBoxOk 4 ⟨441, 473, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_39 :
    lm217ba_odBoxOk 4 ⟨473, 505, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_40 :
    lm217ba_odBoxOk 4 ⟨505, 537, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_41 :
    lm217ba_odBoxOk 4 ⟨537, 569, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_42 :
    lm217ba_odBoxOk 4 ⟨569, 601, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_43 :
    lm217ba_odBoxOk 4 ⟨601, 633, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_44 :
    lm217ba_odBoxOk 4 ⟨633, 665, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_45 :
    lm217ba_odBoxOk 4 ⟨665, 697, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_46 :
    lm217ba_odBoxOk 4 ⟨697, 729, 32, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_47 :
    lm217ba_odBoxOk 4 ⟨729, 793, 32, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_48 :
    lm217ba_odBoxOk 4 ⟨793, 857, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_49 :
    lm217ba_odBoxOk 4 ⟨857, 921, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_50 :
    lm217ba_odBoxOk 4 ⟨921, 985, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_51 :
    lm217ba_odBoxOk 4 ⟨985, 1049, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_52 :
    lm217ba_odBoxOk 4 ⟨1049, 1113, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_53 :
    lm217ba_odBoxOk 4 ⟨1113, 1177, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od4_54 :
    lm217ba_odBoxOk 4 ⟨1177, 1280, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm217ba_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217ba_pPos lm217ba_pNeg
      lm217ba_pPosCol lm217ba_pNegCol 4036 4048 9470 9495 8000 4
      40 1 5 1 lm217ba_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od4_54 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
