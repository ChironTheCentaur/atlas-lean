/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM217baCore

/-!
# Mixed Odd Continuum Chunk 1 for `[0.5045, 0.5060] x [1.18375, 1.186875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `lm217ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm217ba_od1_0 :
    lm217ba_odBoxOk 1 ⟨16, 17, 8, 38, 13, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_1 :
    lm217ba_odBoxOk 1 ⟨17, 18, 8, 38, 10, 4, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_2 :
    lm217ba_odBoxOk 1 ⟨18, 19, 8, 38, 11, 4, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_3 :
    lm217ba_odBoxOk 1 ⟨38, 39, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_4 :
    lm217ba_odBoxOk 1 ⟨39, 41, 16, 38, 12, 4, true⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_5 :
    lm217ba_odBoxOk 1 ⟨41, 42, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_6 :
    lm217ba_odBoxOk 1 ⟨42, 43, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_7 :
    lm217ba_odBoxOk 1 ⟨43, 44, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_8 :
    lm217ba_odBoxOk 1 ⟨44, 45, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_9 :
    lm217ba_odBoxOk 1 ⟨45, 46, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_10 :
    lm217ba_odBoxOk 1 ⟨23, 24, 8, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_11 :
    lm217ba_odBoxOk 1 ⟨24, 25, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_12 :
    lm217ba_odBoxOk 1 ⟨25, 26, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_13 :
    lm217ba_odBoxOk 1 ⟨26, 27, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_14 :
    lm217ba_odBoxOk 1 ⟨27, 28, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_15 :
    lm217ba_odBoxOk 1 ⟨28, 29, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_16 :
    lm217ba_odBoxOk 1 ⟨29, 30, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_17 :
    lm217ba_odBoxOk 1 ⟨30, 31, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_18 :
    lm217ba_odBoxOk 1 ⟨31, 33, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_19 :
    lm217ba_odBoxOk 1 ⟨33, 35, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_20 :
    lm217ba_odBoxOk 1 ⟨35, 37, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_21 :
    lm217ba_odBoxOk 1 ⟨37, 39, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_22 :
    lm217ba_odBoxOk 1 ⟨39, 41, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_23 :
    lm217ba_odBoxOk 1 ⟨41, 43, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_24 :
    lm217ba_odBoxOk 1 ⟨43, 45, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_25 :
    lm217ba_odBoxOk 1 ⟨45, 47, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_26 :
    lm217ba_odBoxOk 1 ⟨47, 49, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_27 :
    lm217ba_odBoxOk 1 ⟨49, 51, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_28 :
    lm217ba_odBoxOk 1 ⟨51, 53, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_29 :
    lm217ba_odBoxOk 1 ⟨53, 55, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_30 :
    lm217ba_odBoxOk 1 ⟨55, 57, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_31 :
    lm217ba_odBoxOk 1 ⟨57, 59, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_32 :
    lm217ba_odBoxOk 1 ⟨59, 61, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_33 :
    lm217ba_odBoxOk 1 ⟨61, 63, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_34 :
    lm217ba_odBoxOk 1 ⟨63, 65, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_35 :
    lm217ba_odBoxOk 1 ⟨65, 67, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_36 :
    lm217ba_odBoxOk 1 ⟨67, 69, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_37 :
    lm217ba_odBoxOk 1 ⟨69, 71, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_38 :
    lm217ba_odBoxOk 1 ⟨71, 73, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_39 :
    lm217ba_odBoxOk 1 ⟨73, 75, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_40 :
    lm217ba_odBoxOk 1 ⟨75, 77, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_41 :
    lm217ba_odBoxOk 1 ⟨77, 81, 8, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_42 :
    lm217ba_odBoxOk 1 ⟨81, 85, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_43 :
    lm217ba_odBoxOk 1 ⟨85, 89, 8, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_44 :
    lm217ba_odBoxOk 1 ⟨89, 93, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_45 :
    lm217ba_odBoxOk 1 ⟨93, 97, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_46 :
    lm217ba_odBoxOk 1 ⟨97, 101, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_47 :
    lm217ba_odBoxOk 1 ⟨101, 109, 8, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_48 :
    lm217ba_odBoxOk 1 ⟨109, 117, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_49 :
    lm217ba_odBoxOk 1 ⟨117, 125, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_50 :
    lm217ba_odBoxOk 1 ⟨125, 133, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_51 :
    lm217ba_odBoxOk 1 ⟨133, 141, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_52 :
    lm217ba_odBoxOk 1 ⟨141, 149, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_53 :
    lm217ba_odBoxOk 1 ⟨149, 165, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_54 :
    lm217ba_odBoxOk 1 ⟨165, 181, 8, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_55 :
    lm217ba_odBoxOk 1 ⟨181, 197, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_56 :
    lm217ba_odBoxOk 1 ⟨197, 213, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_57 :
    lm217ba_odBoxOk 1 ⟨213, 229, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_58 :
    lm217ba_odBoxOk 1 ⟨229, 245, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_59 :
    lm217ba_odBoxOk 1 ⟨245, 261, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_60 :
    lm217ba_odBoxOk 1 ⟨261, 293, 8, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm217ba_od1_61 :
    lm217ba_odBoxOk 1 ⟨293, 320, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm217ba_od1_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm217ba_pPos lm217ba_pNeg
      lm217ba_pPosCol lm217ba_pNegCol 4036 4048 9470 9495 8000 1
      40 1 2 1 lm217ba_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm217ba_od1_61 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
