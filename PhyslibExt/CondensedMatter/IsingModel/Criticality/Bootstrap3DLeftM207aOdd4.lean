/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207aCore

/-!
# Mixed Odd Continuum Chunk 4 for `[0.5030, 0.5045] x [1.1775, 1.18375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `lm207a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm207a_od4_0 :
    lm207a_odBoxOk 4 ⟨40, 41, 8, 35, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm207a_od4_1 :
    lm207a_odBoxOk 4 ⟨41, 42, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm207a_od4_2 :
    lm207a_odBoxOk 4 ⟨42, 43, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm207a_od4_3 :
    lm207a_odBoxOk 4 ⟨43, 44, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm207a_od4_4 :
    lm207a_odBoxOk 4 ⟨44, 45, 8, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_5 :
    lm207a_odBoxOk 4 ⟨90, 91, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_6 :
    lm207a_odBoxOk 4 ⟨91, 92, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_7 :
    lm207a_odBoxOk 4 ⟨92, 93, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_8 :
    lm207a_odBoxOk 4 ⟨93, 94, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_9 :
    lm207a_odBoxOk 4 ⟨94, 95, 16, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_10 :
    lm207a_odBoxOk 4 ⟨95, 96, 16, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_11 :
    lm207a_odBoxOk 4 ⟨96, 97, 16, 34, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_12 :
    lm207a_odBoxOk 4 ⟨97, 98, 16, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_13 :
    lm207a_odBoxOk 4 ⟨98, 99, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_14 :
    lm207a_odBoxOk 4 ⟨99, 100, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_15 :
    lm207a_odBoxOk 4 ⟨50, 51, 8, 34, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_16 :
    lm207a_odBoxOk 4 ⟨51, 52, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_17 :
    lm207a_odBoxOk 4 ⟨52, 53, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_18 :
    lm207a_odBoxOk 4 ⟨53, 54, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_19 :
    lm207a_odBoxOk 4 ⟨27, 28, 4, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_20 :
    lm207a_odBoxOk 4 ⟨28, 29, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_21 :
    lm207a_odBoxOk 4 ⟨29, 30, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_22 :
    lm207a_odBoxOk 4 ⟨30, 31, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_23 :
    lm207a_odBoxOk 4 ⟨31, 32, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_24 :
    lm207a_odBoxOk 4 ⟨32, 33, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_25 :
    lm207a_odBoxOk 4 ⟨33, 34, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_26 :
    lm207a_odBoxOk 4 ⟨17, 18, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_27 :
    lm207a_odBoxOk 4 ⟨18, 19, 2, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_28 :
    lm207a_odBoxOk 4 ⟨19, 20, 2, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_29 :
    lm207a_odBoxOk 4 ⟨20, 21, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_30 :
    lm207a_odBoxOk 4 ⟨21, 22, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_31 :
    lm207a_odBoxOk 4 ⟨22, 23, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_32 :
    lm207a_odBoxOk 4 ⟨23, 24, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_33 :
    lm207a_odBoxOk 4 ⟨24, 25, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_34 :
    lm207a_odBoxOk 4 ⟨25, 26, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_35 :
    lm207a_odBoxOk 4 ⟨13, 14, 1, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_36 :
    lm207a_odBoxOk 4 ⟨14, 15, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_37 :
    lm207a_odBoxOk 4 ⟨15, 16, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_38 :
    lm207a_odBoxOk 4 ⟨16, 17, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_39 :
    lm207a_odBoxOk 4 ⟨17, 18, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_40 :
    lm207a_odBoxOk 4 ⟨18, 19, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_41 :
    lm207a_odBoxOk 4 ⟨19, 20, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_42 :
    lm207a_odBoxOk 4 ⟨20, 21, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_43 :
    lm207a_odBoxOk 4 ⟨21, 22, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_44 :
    lm207a_odBoxOk 4 ⟨22, 23, 1, 18, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_45 :
    lm207a_odBoxOk 4 ⟨23, 25, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_46 :
    lm207a_odBoxOk 4 ⟨25, 27, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_47 :
    lm207a_odBoxOk 4 ⟨27, 29, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_48 :
    lm207a_odBoxOk 4 ⟨29, 31, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_49 :
    lm207a_odBoxOk 4 ⟨31, 33, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_50 :
    lm207a_odBoxOk 4 ⟨33, 35, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_51 :
    lm207a_odBoxOk 4 ⟨35, 37, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207a_od4_52 :
    lm207a_odBoxOk 4 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm207a_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207a_pPos lm207a_pNeg
      lm207a_pPosCol lm207a_pNegCol 2012 2018 4710 4735 4000 4
      40 1 5 1 lm207a_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207a_od4_52 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
