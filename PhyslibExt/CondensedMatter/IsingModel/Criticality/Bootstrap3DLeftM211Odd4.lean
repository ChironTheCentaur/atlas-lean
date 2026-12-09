/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM211Core

/-!
# Mixed Odd Continuum Chunk 4 for `[0.5045, 0.5060] x [1.1025, 1.1150]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `lm211` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm211_od4_0 :
    lm211_odBoxOk 4 ⟨40, 41, 8, 35, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm211_od4_1 :
    lm211_odBoxOk 4 ⟨41, 42, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm211_od4_2 :
    lm211_odBoxOk 4 ⟨42, 43, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm211_od4_3 :
    lm211_odBoxOk 4 ⟨43, 44, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm211_od4_4 :
    lm211_odBoxOk 4 ⟨44, 45, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_5 :
    lm211_odBoxOk 4 ⟨45, 46, 8, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_6 :
    lm211_odBoxOk 4 ⟨92, 93, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_7 :
    lm211_odBoxOk 4 ⟨93, 94, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_8 :
    lm211_odBoxOk 4 ⟨94, 95, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_9 :
    lm211_odBoxOk 4 ⟨95, 96, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_10 :
    lm211_odBoxOk 4 ⟨48, 49, 8, 34, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_11 :
    lm211_odBoxOk 4 ⟨49, 50, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_12 :
    lm211_odBoxOk 4 ⟨50, 51, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_13 :
    lm211_odBoxOk 4 ⟨51, 52, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_14 :
    lm211_odBoxOk 4 ⟨52, 53, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_15 :
    lm211_odBoxOk 4 ⟨53, 55, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_16 :
    lm211_odBoxOk 4 ⟨55, 57, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_17 :
    lm211_odBoxOk 4 ⟨57, 59, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_18 :
    lm211_odBoxOk 4 ⟨59, 61, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_19 :
    lm211_odBoxOk 4 ⟨61, 63, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_20 :
    lm211_odBoxOk 4 ⟨63, 65, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_21 :
    lm211_odBoxOk 4 ⟨65, 69, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_22 :
    lm211_odBoxOk 4 ⟨69, 73, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_23 :
    lm211_odBoxOk 4 ⟨73, 77, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_24 :
    lm211_odBoxOk 4 ⟨77, 81, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_25 :
    lm211_odBoxOk 4 ⟨81, 85, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_26 :
    lm211_odBoxOk 4 ⟨85, 89, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_27 :
    lm211_odBoxOk 4 ⟨89, 93, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_28 :
    lm211_odBoxOk 4 ⟨93, 97, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_29 :
    lm211_odBoxOk 4 ⟨97, 101, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_30 :
    lm211_odBoxOk 4 ⟨101, 109, 8, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_31 :
    lm211_odBoxOk 4 ⟨109, 117, 8, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_32 :
    lm211_odBoxOk 4 ⟨117, 125, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_33 :
    lm211_odBoxOk 4 ⟨125, 133, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_34 :
    lm211_odBoxOk 4 ⟨133, 141, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_35 :
    lm211_odBoxOk 4 ⟨141, 149, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_36 :
    lm211_odBoxOk 4 ⟨149, 157, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_37 :
    lm211_odBoxOk 4 ⟨157, 165, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_38 :
    lm211_odBoxOk 4 ⟨165, 173, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_39 :
    lm211_odBoxOk 4 ⟨173, 181, 8, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_40 :
    lm211_odBoxOk 4 ⟨181, 197, 8, 18, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_41 :
    lm211_odBoxOk 4 ⟨197, 213, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_42 :
    lm211_odBoxOk 4 ⟨213, 229, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_43 :
    lm211_odBoxOk 4 ⟨229, 245, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_44 :
    lm211_odBoxOk 4 ⟨245, 261, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_45 :
    lm211_odBoxOk 4 ⟨261, 277, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_46 :
    lm211_odBoxOk 4 ⟨277, 293, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm211_od4_47 :
    lm211_odBoxOk 4 ⟨293, 320, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm211_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm211_pPos lm211_pNeg
      lm211_pPosCol lm211_pNegCol 1009 1012 2205 2230 2000 4
      40 1 5 1 lm211_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm211_od4_47 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
