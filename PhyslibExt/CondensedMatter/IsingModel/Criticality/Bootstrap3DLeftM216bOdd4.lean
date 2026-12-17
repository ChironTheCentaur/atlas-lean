/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM216bCore

/-!
# Mixed Odd Continuum Chunk 4 for `[0.5045, 0.5060] x [1.17125, 1.1775]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `lm216b` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm216b_od4_0 :
    lm216b_odBoxOk 4 ⟨40, 41, 8, 35, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm216b_od4_1 :
    lm216b_odBoxOk 4 ⟨41, 42, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm216b_od4_2 :
    lm216b_odBoxOk 4 ⟨42, 43, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm216b_od4_3 :
    lm216b_odBoxOk 4 ⟨43, 44, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm216b_od4_4 :
    lm216b_odBoxOk 4 ⟨44, 45, 8, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_5 :
    lm216b_odBoxOk 4 ⟨90, 91, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_6 :
    lm216b_odBoxOk 4 ⟨91, 92, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_7 :
    lm216b_odBoxOk 4 ⟨92, 93, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_8 :
    lm216b_odBoxOk 4 ⟨93, 94, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_9 :
    lm216b_odBoxOk 4 ⟨94, 95, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_10 :
    lm216b_odBoxOk 4 ⟨95, 96, 16, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_11 :
    lm216b_odBoxOk 4 ⟨96, 97, 16, 34, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_12 :
    lm216b_odBoxOk 4 ⟨97, 98, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_13 :
    lm216b_odBoxOk 4 ⟨98, 99, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_14 :
    lm216b_odBoxOk 4 ⟨99, 100, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_15 :
    lm216b_odBoxOk 4 ⟨50, 51, 8, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_16 :
    lm216b_odBoxOk 4 ⟨51, 52, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_17 :
    lm216b_odBoxOk 4 ⟨52, 53, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_18 :
    lm216b_odBoxOk 4 ⟨53, 54, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_19 :
    lm216b_odBoxOk 4 ⟨27, 28, 4, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_20 :
    lm216b_odBoxOk 4 ⟨28, 29, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_21 :
    lm216b_odBoxOk 4 ⟨29, 30, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_22 :
    lm216b_odBoxOk 4 ⟨30, 31, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_23 :
    lm216b_odBoxOk 4 ⟨31, 32, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_24 :
    lm216b_odBoxOk 4 ⟨32, 33, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_25 :
    lm216b_odBoxOk 4 ⟨33, 35, 4, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_26 :
    lm216b_odBoxOk 4 ⟨35, 37, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_27 :
    lm216b_odBoxOk 4 ⟨37, 39, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_28 :
    lm216b_odBoxOk 4 ⟨39, 41, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_29 :
    lm216b_odBoxOk 4 ⟨41, 43, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_30 :
    lm216b_odBoxOk 4 ⟨43, 45, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_31 :
    lm216b_odBoxOk 4 ⟨45, 47, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_32 :
    lm216b_odBoxOk 4 ⟨47, 49, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_33 :
    lm216b_odBoxOk 4 ⟨49, 51, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_34 :
    lm216b_odBoxOk 4 ⟨51, 55, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_35 :
    lm216b_odBoxOk 4 ⟨55, 59, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_36 :
    lm216b_odBoxOk 4 ⟨59, 63, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_37 :
    lm216b_odBoxOk 4 ⟨63, 67, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_38 :
    lm216b_odBoxOk 4 ⟨67, 71, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_39 :
    lm216b_odBoxOk 4 ⟨71, 75, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_40 :
    lm216b_odBoxOk 4 ⟨75, 79, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_41 :
    lm216b_odBoxOk 4 ⟨79, 83, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_42 :
    lm216b_odBoxOk 4 ⟨83, 87, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_43 :
    lm216b_odBoxOk 4 ⟨87, 91, 4, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_44 :
    lm216b_odBoxOk 4 ⟨91, 99, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_45 :
    lm216b_odBoxOk 4 ⟨99, 107, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_46 :
    lm216b_odBoxOk 4 ⟨107, 115, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_47 :
    lm216b_odBoxOk 4 ⟨115, 123, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_48 :
    lm216b_odBoxOk 4 ⟨123, 131, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_49 :
    lm216b_odBoxOk 4 ⟨131, 139, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_50 :
    lm216b_odBoxOk 4 ⟨139, 147, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm216b_od4_51 :
    lm216b_odBoxOk 4 ⟨147, 160, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm216b_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm216b_pPos lm216b_pNeg
      lm216b_pPosCol lm216b_pNegCol 2018 2024 4685 4710 4000 4
      40 1 5 1 lm216b_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm216b_od4_51 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
