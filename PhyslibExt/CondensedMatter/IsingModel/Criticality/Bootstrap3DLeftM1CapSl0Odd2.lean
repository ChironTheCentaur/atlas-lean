/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1CapSl0Core

/-!
# Mixed Odd Continuum Chunk 2 for `[0.501828125, 0.501875] x [1.0905, 1.1055]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `lm1CapSl0` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1CapSl0_od2_0 :
    lm1CapSl0_odBoxOk 2 ⟨48, 49, 16, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_1 :
    lm1CapSl0_odBoxOk 2 ⟨49, 50, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_2 :
    lm1CapSl0_odBoxOk 2 ⟨50, 51, 16, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_3 :
    lm1CapSl0_odBoxOk 2 ⟨51, 52, 16, 37, 12, 4, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_4 :
    lm1CapSl0_odBoxOk 2 ⟨52, 53, 16, 37, 14, 4, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_5 :
    lm1CapSl0_odBoxOk 2 ⟨53, 54, 16, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_6 :
    lm1CapSl0_odBoxOk 2 ⟨54, 55, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_7 :
    lm1CapSl0_odBoxOk 2 ⟨55, 56, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_8 :
    lm1CapSl0_odBoxOk 2 ⟨56, 57, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_9 :
    lm1CapSl0_odBoxOk 2 ⟨57, 58, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_10 :
    lm1CapSl0_odBoxOk 2 ⟨58, 59, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_11 :
    lm1CapSl0_odBoxOk 2 ⟨59, 60, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_12 :
    lm1CapSl0_odBoxOk 2 ⟨30, 31, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_13 :
    lm1CapSl0_odBoxOk 2 ⟨31, 32, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_14 :
    lm1CapSl0_odBoxOk 2 ⟨32, 33, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_15 :
    lm1CapSl0_odBoxOk 2 ⟨33, 34, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_16 :
    lm1CapSl0_odBoxOk 2 ⟨34, 35, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_17 :
    lm1CapSl0_odBoxOk 2 ⟨35, 36, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_18 :
    lm1CapSl0_odBoxOk 2 ⟨36, 37, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_19 :
    lm1CapSl0_odBoxOk 2 ⟨37, 38, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_20 :
    lm1CapSl0_odBoxOk 2 ⟨38, 39, 8, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_21 :
    lm1CapSl0_odBoxOk 2 ⟨39, 40, 8, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_22 :
    lm1CapSl0_odBoxOk 2 ⟨40, 41, 8, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_23 :
    lm1CapSl0_odBoxOk 2 ⟨41, 42, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_24 :
    lm1CapSl0_odBoxOk 2 ⟨42, 43, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_25 :
    lm1CapSl0_odBoxOk 2 ⟨43, 44, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_26 :
    lm1CapSl0_odBoxOk 2 ⟨44, 45, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_27 :
    lm1CapSl0_odBoxOk 2 ⟨45, 46, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_28 :
    lm1CapSl0_odBoxOk 2 ⟨23, 24, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_29 :
    lm1CapSl0_odBoxOk 2 ⟨24, 25, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_30 :
    lm1CapSl0_odBoxOk 2 ⟨25, 26, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_31 :
    lm1CapSl0_odBoxOk 2 ⟨26, 27, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_32 :
    lm1CapSl0_odBoxOk 2 ⟨27, 28, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_33 :
    lm1CapSl0_odBoxOk 2 ⟨28, 29, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_34 :
    lm1CapSl0_odBoxOk 2 ⟨29, 31, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_35 :
    lm1CapSl0_odBoxOk 2 ⟨31, 33, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_36 :
    lm1CapSl0_odBoxOk 2 ⟨33, 35, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_37 :
    lm1CapSl0_odBoxOk 2 ⟨35, 37, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_38 :
    lm1CapSl0_odBoxOk 2 ⟨37, 39, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_39 :
    lm1CapSl0_odBoxOk 2 ⟨39, 41, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_40 :
    lm1CapSl0_odBoxOk 2 ⟨41, 43, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_41 :
    lm1CapSl0_odBoxOk 2 ⟨43, 45, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_42 :
    lm1CapSl0_odBoxOk 2 ⟨45, 49, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_43 :
    lm1CapSl0_odBoxOk 2 ⟨49, 53, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_44 :
    lm1CapSl0_odBoxOk 2 ⟨53, 57, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_45 :
    lm1CapSl0_odBoxOk 2 ⟨57, 61, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_46 :
    lm1CapSl0_odBoxOk 2 ⟨61, 65, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_47 :
    lm1CapSl0_odBoxOk 2 ⟨65, 69, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_48 :
    lm1CapSl0_odBoxOk 2 ⟨69, 73, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_49 :
    lm1CapSl0_odBoxOk 2 ⟨73, 77, 4, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_50 :
    lm1CapSl0_odBoxOk 2 ⟨77, 81, 4, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_51 :
    lm1CapSl0_odBoxOk 2 ⟨81, 89, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_52 :
    lm1CapSl0_odBoxOk 2 ⟨89, 97, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_53 :
    lm1CapSl0_odBoxOk 2 ⟨97, 105, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_54 :
    lm1CapSl0_odBoxOk 2 ⟨105, 113, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_55 :
    lm1CapSl0_odBoxOk 2 ⟨113, 121, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_56 :
    lm1CapSl0_odBoxOk 2 ⟨121, 129, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_57 :
    lm1CapSl0_odBoxOk 2 ⟨129, 137, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_58 :
    lm1CapSl0_odBoxOk 2 ⟨137, 145, 4, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1CapSl0_od2_59 :
    lm1CapSl0_odBoxOk 2 ⟨145, 160, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1CapSl0_od2_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm1CapSl0_pPos lm1CapSl0_pNeg
      lm1CapSl0_pPosCol lm1CapSl0_pNegCol 32117 32120 69792 70752 64000 2
      40 1 3 1 lm1CapSl0_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1CapSl0_od2_59 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
