/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aab1Core

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5170, 0.5184] × [0.5750, 0.6000]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0, 1]` for `b1aab_1` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b1aab_1_od0_0 :
    b1aab_1_odBoxOk 0 ⟨24, 25, 8, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od0_1 :
    b1aab_1_odBoxOk 0 ⟨25, 26, 8, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od0_2 :
    b1aab_1_odBoxOk 0 ⟨13, 14, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od0_3 :
    b1aab_1_odBoxOk 0 ⟨14, 15, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od0_4 :
    b1aab_1_odBoxOk 0 ⟨15, 16, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od0_5 :
    b1aab_1_odBoxOk 0 ⟨16, 17, 4, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od0_6 :
    b1aab_1_odBoxOk 0 ⟨17, 18, 4, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od0_7 :
    b1aab_1_odBoxOk 0 ⟨18, 19, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od0_8 :
    b1aab_1_odBoxOk 0 ⟨19, 20, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od0_9 :
    b1aab_1_odBoxOk 0 ⟨20, 21, 4, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od0_10 :
    b1aab_1_odBoxOk 0 ⟨21, 23, 4, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od0_11 :
    b1aab_1_odBoxOk 0 ⟨23, 25, 4, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od0_12 :
    b1aab_1_odBoxOk 0 ⟨25, 27, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od0_13 :
    b1aab_1_odBoxOk 0 ⟨27, 29, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od0_14 :
    b1aab_1_odBoxOk 0 ⟨29, 33, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od0_15 :
    b1aab_1_odBoxOk 0 ⟨33, 37, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od0_16 :
    b1aab_1_odBoxOk 0 ⟨37, 41, 4, 3, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od0_17 :
    b1aab_1_odBoxOk 0 ⟨41, 48, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b1aab_1_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1aab_1_pPos b1aab_1_pNeg
      b1aab_1_pPosCol b1aab_1_pNegCol 2585 2592 2875 3000 5000 0
      12 1 3 1 b1aab_1_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od0_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1aab_1_od1_0 :
    b1aab_1_odBoxOk 1 ⟨16, 17, 8, 10, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_1 :
    b1aab_1_odBoxOk 1 ⟨17, 18, 8, 10, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_2 :
    b1aab_1_odBoxOk 1 ⟨18, 19, 8, 10, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_3 :
    b1aab_1_odBoxOk 1 ⟨19, 20, 8, 10, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_4 :
    b1aab_1_odBoxOk 1 ⟨40, 41, 16, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_5 :
    b1aab_1_odBoxOk 1 ⟨41, 42, 16, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_6 :
    b1aab_1_odBoxOk 1 ⟨42, 43, 16, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_7 :
    b1aab_1_odBoxOk 1 ⟨43, 44, 16, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_8 :
    b1aab_1_odBoxOk 1 ⟨44, 45, 16, 10, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_9 :
    b1aab_1_odBoxOk 1 ⟨45, 46, 16, 10, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_10 :
    b1aab_1_odBoxOk 1 ⟨92, 93, 32, 10, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_11 :
    b1aab_1_odBoxOk 1 ⟨93, 94, 32, 10, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_12 :
    b1aab_1_odBoxOk 1 ⟨94, 95, 32, 10, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_13 :
    b1aab_1_odBoxOk 1 ⟨95, 96, 32, 10, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_14 :
    b1aab_1_odBoxOk 1 ⟨96, 97, 32, 9, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_15 :
    b1aab_1_odBoxOk 1 ⟨97, 99, 32, 9, 9, 2, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_16 :
    b1aab_1_odBoxOk 1 ⟨99, 101, 32, 9, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_17 :
    b1aab_1_odBoxOk 1 ⟨101, 103, 32, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_18 :
    b1aab_1_odBoxOk 1 ⟨103, 105, 32, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_19 :
    b1aab_1_odBoxOk 1 ⟨105, 109, 32, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_20 :
    b1aab_1_odBoxOk 1 ⟨109, 113, 32, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_21 :
    b1aab_1_odBoxOk 1 ⟨113, 117, 32, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_22 :
    b1aab_1_odBoxOk 1 ⟨117, 125, 32, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_23 :
    b1aab_1_odBoxOk 1 ⟨125, 133, 32, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_24 :
    b1aab_1_odBoxOk 1 ⟨133, 141, 32, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_25 :
    b1aab_1_odBoxOk 1 ⟨141, 149, 32, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_26 :
    b1aab_1_odBoxOk 1 ⟨149, 165, 32, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_27 :
    b1aab_1_odBoxOk 1 ⟨165, 181, 32, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_28 :
    b1aab_1_odBoxOk 1 ⟨181, 197, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_29 :
    b1aab_1_odBoxOk 1 ⟨197, 213, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_30 :
    b1aab_1_odBoxOk 1 ⟨213, 245, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_31 :
    b1aab_1_odBoxOk 1 ⟨245, 277, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_32 :
    b1aab_1_odBoxOk 1 ⟨277, 309, 32, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_33 :
    b1aab_1_odBoxOk 1 ⟨309, 373, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od1_34 :
    b1aab_1_odBoxOk 1 ⟨373, 384, 32, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b1aab_1_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1aab_1_pPos b1aab_1_pNeg
      b1aab_1_pPosCol b1aab_1_pNegCol 2585 2592 2875 3000 5000 1
      12 1 2 1 b1aab_1_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od1_34 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
