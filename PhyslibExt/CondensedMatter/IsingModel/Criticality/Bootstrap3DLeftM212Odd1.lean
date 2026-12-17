/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM212Core

/-!
# Mixed Odd Continuum Chunk 1 for `[0.5045, 0.5060] x [1.1150, 1.1275]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `lm212` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm212_od1_0 :
    lm212_odBoxOk 1 ⟨16, 17, 8, 38, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm212_od1_1 :
    lm212_odBoxOk 1 ⟨17, 18, 8, 38, 11, 4, true⟩ = true := by
  decide +kernel
private theorem lm212_od1_2 :
    lm212_odBoxOk 1 ⟨36, 37, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm212_od1_3 :
    lm212_odBoxOk 1 ⟨37, 38, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm212_od1_4 :
    lm212_odBoxOk 1 ⟨38, 39, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm212_od1_5 :
    lm212_odBoxOk 1 ⟨39, 40, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm212_od1_6 :
    lm212_odBoxOk 1 ⟨40, 41, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_7 :
    lm212_odBoxOk 1 ⟨41, 42, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_8 :
    lm212_odBoxOk 1 ⟨42, 43, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_9 :
    lm212_odBoxOk 1 ⟨43, 44, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_10 :
    lm212_odBoxOk 1 ⟨44, 45, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_11 :
    lm212_odBoxOk 1 ⟨45, 46, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_12 :
    lm212_odBoxOk 1 ⟨23, 24, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_13 :
    lm212_odBoxOk 1 ⟨24, 25, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_14 :
    lm212_odBoxOk 1 ⟨25, 26, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_15 :
    lm212_odBoxOk 1 ⟨26, 27, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_16 :
    lm212_odBoxOk 1 ⟨27, 28, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_17 :
    lm212_odBoxOk 1 ⟨28, 29, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_18 :
    lm212_odBoxOk 1 ⟨29, 30, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_19 :
    lm212_odBoxOk 1 ⟨15, 16, 4, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_20 :
    lm212_odBoxOk 1 ⟨16, 17, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_21 :
    lm212_odBoxOk 1 ⟨17, 18, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_22 :
    lm212_odBoxOk 1 ⟨18, 19, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_23 :
    lm212_odBoxOk 1 ⟨19, 20, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_24 :
    lm212_odBoxOk 1 ⟨20, 21, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_25 :
    lm212_odBoxOk 1 ⟨21, 22, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_26 :
    lm212_odBoxOk 1 ⟨22, 23, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_27 :
    lm212_odBoxOk 1 ⟨23, 24, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_28 :
    lm212_odBoxOk 1 ⟨24, 25, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_29 :
    lm212_odBoxOk 1 ⟨25, 26, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_30 :
    lm212_odBoxOk 1 ⟨26, 27, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_31 :
    lm212_odBoxOk 1 ⟨27, 28, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_32 :
    lm212_odBoxOk 1 ⟨28, 29, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_33 :
    lm212_odBoxOk 1 ⟨29, 30, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_34 :
    lm212_odBoxOk 1 ⟨30, 31, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_35 :
    lm212_odBoxOk 1 ⟨31, 32, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_36 :
    lm212_odBoxOk 1 ⟨32, 33, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_37 :
    lm212_odBoxOk 1 ⟨33, 34, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_38 :
    lm212_odBoxOk 1 ⟨34, 35, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_39 :
    lm212_odBoxOk 1 ⟨35, 36, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_40 :
    lm212_odBoxOk 1 ⟨36, 37, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_41 :
    lm212_odBoxOk 1 ⟨37, 38, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_42 :
    lm212_odBoxOk 1 ⟨38, 39, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_43 :
    lm212_odBoxOk 1 ⟨39, 41, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_44 :
    lm212_odBoxOk 1 ⟨41, 43, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_45 :
    lm212_odBoxOk 1 ⟨43, 45, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_46 :
    lm212_odBoxOk 1 ⟨45, 47, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_47 :
    lm212_odBoxOk 1 ⟨47, 49, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_48 :
    lm212_odBoxOk 1 ⟨49, 53, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_49 :
    lm212_odBoxOk 1 ⟨53, 57, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_50 :
    lm212_odBoxOk 1 ⟨57, 61, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_51 :
    lm212_odBoxOk 1 ⟨61, 65, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_52 :
    lm212_odBoxOk 1 ⟨65, 69, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_53 :
    lm212_odBoxOk 1 ⟨69, 73, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_54 :
    lm212_odBoxOk 1 ⟨73, 81, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_55 :
    lm212_odBoxOk 1 ⟨81, 89, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_56 :
    lm212_odBoxOk 1 ⟨89, 97, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_57 :
    lm212_odBoxOk 1 ⟨97, 105, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_58 :
    lm212_odBoxOk 1 ⟨105, 113, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_59 :
    lm212_odBoxOk 1 ⟨113, 121, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_60 :
    lm212_odBoxOk 1 ⟨121, 129, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_61 :
    lm212_odBoxOk 1 ⟨129, 145, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm212_od1_62 :
    lm212_odBoxOk 1 ⟨145, 160, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm212_od1_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm212_pPos lm212_pNeg
      lm212_pPosCol lm212_pNegCol 1009 1012 2230 2255 2000 1
      40 1 2 1 lm212_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm212_od1_62 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
