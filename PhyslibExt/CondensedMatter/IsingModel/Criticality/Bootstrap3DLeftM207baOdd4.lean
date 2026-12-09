/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM207baCore

/-!
# Mixed Odd Continuum Chunk 4 for `[0.5030, 0.5045] x [1.18375, 1.186875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `lm207ba` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm207ba_od4_0 :
    lm207ba_odBoxOk 4 ⟨40, 41, 8, 35, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_1 :
    lm207ba_odBoxOk 4 ⟨41, 42, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_2 :
    lm207ba_odBoxOk 4 ⟨42, 43, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_3 :
    lm207ba_odBoxOk 4 ⟨43, 44, 8, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_4 :
    lm207ba_odBoxOk 4 ⟨44, 45, 8, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_5 :
    lm207ba_odBoxOk 4 ⟨90, 91, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_6 :
    lm207ba_odBoxOk 4 ⟨91, 92, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_7 :
    lm207ba_odBoxOk 4 ⟨92, 93, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_8 :
    lm207ba_odBoxOk 4 ⟨93, 94, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_9 :
    lm207ba_odBoxOk 4 ⟨94, 95, 16, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_10 :
    lm207ba_odBoxOk 4 ⟨190, 191, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_11 :
    lm207ba_odBoxOk 4 ⟨191, 192, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_12 :
    lm207ba_odBoxOk 4 ⟨192, 193, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_13 :
    lm207ba_odBoxOk 4 ⟨193, 194, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_14 :
    lm207ba_odBoxOk 4 ⟨97, 98, 16, 34, 11, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_15 :
    lm207ba_odBoxOk 4 ⟨98, 99, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_16 :
    lm207ba_odBoxOk 4 ⟨99, 100, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_17 :
    lm207ba_odBoxOk 4 ⟨100, 101, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_18 :
    lm207ba_odBoxOk 4 ⟨101, 103, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_19 :
    lm207ba_odBoxOk 4 ⟨103, 105, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_20 :
    lm207ba_odBoxOk 4 ⟨105, 107, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_21 :
    lm207ba_odBoxOk 4 ⟨107, 109, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_22 :
    lm207ba_odBoxOk 4 ⟨109, 113, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_23 :
    lm207ba_odBoxOk 4 ⟨113, 117, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_24 :
    lm207ba_odBoxOk 4 ⟨117, 121, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_25 :
    lm207ba_odBoxOk 4 ⟨121, 125, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_26 :
    lm207ba_odBoxOk 4 ⟨125, 129, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_27 :
    lm207ba_odBoxOk 4 ⟨129, 133, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_28 :
    lm207ba_odBoxOk 4 ⟨133, 141, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_29 :
    lm207ba_odBoxOk 4 ⟨141, 149, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_30 :
    lm207ba_odBoxOk 4 ⟨149, 157, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_31 :
    lm207ba_odBoxOk 4 ⟨157, 165, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_32 :
    lm207ba_odBoxOk 4 ⟨165, 173, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_33 :
    lm207ba_odBoxOk 4 ⟨173, 181, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_34 :
    lm207ba_odBoxOk 4 ⟨181, 189, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_35 :
    lm207ba_odBoxOk 4 ⟨189, 197, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_36 :
    lm207ba_odBoxOk 4 ⟨197, 205, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_37 :
    lm207ba_odBoxOk 4 ⟨205, 221, 16, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_38 :
    lm207ba_odBoxOk 4 ⟨221, 237, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_39 :
    lm207ba_odBoxOk 4 ⟨237, 253, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_40 :
    lm207ba_odBoxOk 4 ⟨253, 269, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_41 :
    lm207ba_odBoxOk 4 ⟨269, 285, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_42 :
    lm207ba_odBoxOk 4 ⟨285, 301, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_43 :
    lm207ba_odBoxOk 4 ⟨301, 317, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_44 :
    lm207ba_odBoxOk 4 ⟨317, 333, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_45 :
    lm207ba_odBoxOk 4 ⟨333, 349, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_46 :
    lm207ba_odBoxOk 4 ⟨349, 365, 16, 19, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_47 :
    lm207ba_odBoxOk 4 ⟨365, 397, 16, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_48 :
    lm207ba_odBoxOk 4 ⟨397, 429, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_49 :
    lm207ba_odBoxOk 4 ⟨429, 461, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_50 :
    lm207ba_odBoxOk 4 ⟨461, 493, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_51 :
    lm207ba_odBoxOk 4 ⟨493, 525, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_52 :
    lm207ba_odBoxOk 4 ⟨525, 557, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_53 :
    lm207ba_odBoxOk 4 ⟨557, 589, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm207ba_od4_54 :
    lm207ba_odBoxOk 4 ⟨589, 640, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm207ba_od4_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm207ba_pPos lm207ba_pNeg
      lm207ba_pPosCol lm207ba_pNegCol 4024 4036 9470 9495 8000 4
      40 1 5 1 lm207ba_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm207ba_od4_54 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
