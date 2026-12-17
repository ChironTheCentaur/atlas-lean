/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM206Core

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5030, 0.5045] x [1.1650, 1.1775]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..0]` for `lm206` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm206_od0_0 :
    lm206_odBoxOk 0 ⟨24, 25, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_1 :
    lm206_odBoxOk 0 ⟨25, 27, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_2 :
    lm206_odBoxOk 0 ⟨27, 29, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_3 :
    lm206_odBoxOk 0 ⟨29, 31, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_4 :
    lm206_odBoxOk 0 ⟨31, 33, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_5 :
    lm206_odBoxOk 0 ⟨33, 35, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_6 :
    lm206_odBoxOk 0 ⟨35, 37, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_7 :
    lm206_odBoxOk 0 ⟨37, 39, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_8 :
    lm206_odBoxOk 0 ⟨39, 41, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_9 :
    lm206_odBoxOk 0 ⟨41, 43, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_10 :
    lm206_odBoxOk 0 ⟨43, 45, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_11 :
    lm206_odBoxOk 0 ⟨45, 47, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_12 :
    lm206_odBoxOk 0 ⟨47, 49, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_13 :
    lm206_odBoxOk 0 ⟨49, 51, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_14 :
    lm206_odBoxOk 0 ⟨51, 53, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_15 :
    lm206_odBoxOk 0 ⟨53, 55, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_16 :
    lm206_odBoxOk 0 ⟨55, 57, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_17 :
    lm206_odBoxOk 0 ⟨57, 59, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_18 :
    lm206_odBoxOk 0 ⟨59, 63, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_19 :
    lm206_odBoxOk 0 ⟨63, 67, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_20 :
    lm206_odBoxOk 0 ⟨67, 71, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_21 :
    lm206_odBoxOk 0 ⟨71, 75, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_22 :
    lm206_odBoxOk 0 ⟨75, 79, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_23 :
    lm206_odBoxOk 0 ⟨79, 83, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_24 :
    lm206_odBoxOk 0 ⟨83, 87, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_25 :
    lm206_odBoxOk 0 ⟨87, 91, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_26 :
    lm206_odBoxOk 0 ⟨91, 95, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_27 :
    lm206_odBoxOk 0 ⟨95, 99, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_28 :
    lm206_odBoxOk 0 ⟨99, 107, 8, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_29 :
    lm206_odBoxOk 0 ⟨107, 115, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_30 :
    lm206_odBoxOk 0 ⟨115, 123, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_31 :
    lm206_odBoxOk 0 ⟨123, 131, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_32 :
    lm206_odBoxOk 0 ⟨131, 139, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_33 :
    lm206_odBoxOk 0 ⟨139, 147, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_34 :
    lm206_odBoxOk 0 ⟨147, 155, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_35 :
    lm206_odBoxOk 0 ⟨155, 163, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_36 :
    lm206_odBoxOk 0 ⟨163, 171, 8, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_37 :
    lm206_odBoxOk 0 ⟨171, 179, 8, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_38 :
    lm206_odBoxOk 0 ⟨179, 195, 8, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_39 :
    lm206_odBoxOk 0 ⟨195, 211, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_40 :
    lm206_odBoxOk 0 ⟨211, 227, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_41 :
    lm206_odBoxOk 0 ⟨227, 243, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_42 :
    lm206_odBoxOk 0 ⟨243, 259, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_43 :
    lm206_odBoxOk 0 ⟨259, 275, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_44 :
    lm206_odBoxOk 0 ⟨275, 291, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_45 :
    lm206_odBoxOk 0 ⟨582, 611, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm206_od0_46 :
    lm206_odBoxOk 0 ⟨611, 640, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm206_od0_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm206_pPos lm206_pNeg
      lm206_pPosCol lm206_pNegCol 1006 1009 2330 2355 2000 0
      40 1 3 1 lm206_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm206_od0_46 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
