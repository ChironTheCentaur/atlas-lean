/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoAL20abCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5132, 0.5145] x [0.5200, 0.5275]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..6]` for `lm6LoAL20ab` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoAL20ab_od0_0 :
    lm6LoAL20ab_odBoxOk 0 ⟨24, 25, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od0_1 :
    lm6LoAL20ab_odBoxOk 0 ⟨25, 27, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od0_2 :
    lm6LoAL20ab_odBoxOk 0 ⟨27, 29, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od0_3 :
    lm6LoAL20ab_odBoxOk 0 ⟨29, 31, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od0_4 :
    lm6LoAL20ab_odBoxOk 0 ⟨31, 33, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od0_5 :
    lm6LoAL20ab_odBoxOk 0 ⟨33, 35, 8, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od0_6 :
    lm6LoAL20ab_odBoxOk 0 ⟨35, 37, 8, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od0_7 :
    lm6LoAL20ab_odBoxOk 0 ⟨37, 41, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od0_8 :
    lm6LoAL20ab_odBoxOk 0 ⟨41, 45, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od0_9 :
    lm6LoAL20ab_odBoxOk 0 ⟨45, 49, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od0_10 :
    lm6LoAL20ab_odBoxOk 0 ⟨49, 53, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od0_11 :
    lm6LoAL20ab_odBoxOk 0 ⟨53, 57, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od0_12 :
    lm6LoAL20ab_odBoxOk 0 ⟨57, 65, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od0_13 :
    lm6LoAL20ab_odBoxOk 0 ⟨65, 73, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od0_14 :
    lm6LoAL20ab_odBoxOk 0 ⟨73, 81, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od0_15 :
    lm6LoAL20ab_odBoxOk 0 ⟨81, 89, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od0_16 :
    lm6LoAL20ab_odBoxOk 0 ⟨89, 97, 8, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od0_17 :
    lm6LoAL20ab_odBoxOk 0 ⟨97, 113, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od0_18 :
    lm6LoAL20ab_odBoxOk 0 ⟨113, 129, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od0_19 :
    lm6LoAL20ab_odBoxOk 0 ⟨258, 289, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od0_20 :
    lm6LoAL20ab_odBoxOk 0 ⟨289, 320, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoAL20ab_od0_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_pPos lm6LoAL20ab_pNeg
      lm6LoAL20ab_pPosCol lm6LoAL20ab_pNegCol 2053 2058 2080 2110 4000 0
      20 1 3 1 lm6LoAL20ab_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od0_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAL20ab_od1_0 :
    lm6LoAL20ab_odBoxOk 1 ⟨16, 17, 8, 18, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_1 :
    lm6LoAL20ab_odBoxOk 1 ⟨17, 18, 8, 18, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_2 :
    lm6LoAL20ab_odBoxOk 1 ⟨18, 19, 8, 18, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_3 :
    lm6LoAL20ab_odBoxOk 1 ⟨19, 20, 8, 18, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_4 :
    lm6LoAL20ab_odBoxOk 1 ⟨20, 21, 8, 18, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_5 :
    lm6LoAL20ab_odBoxOk 1 ⟨21, 22, 8, 18, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_6 :
    lm6LoAL20ab_odBoxOk 1 ⟨22, 23, 8, 18, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_7 :
    lm6LoAL20ab_odBoxOk 1 ⟨23, 24, 8, 18, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_8 :
    lm6LoAL20ab_odBoxOk 1 ⟨24, 25, 8, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_9 :
    lm6LoAL20ab_odBoxOk 1 ⟨25, 26, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_10 :
    lm6LoAL20ab_odBoxOk 1 ⟨26, 27, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_11 :
    lm6LoAL20ab_odBoxOk 1 ⟨27, 28, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_12 :
    lm6LoAL20ab_odBoxOk 1 ⟨14, 15, 4, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_13 :
    lm6LoAL20ab_odBoxOk 1 ⟨15, 16, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_14 :
    lm6LoAL20ab_odBoxOk 1 ⟨16, 17, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_15 :
    lm6LoAL20ab_odBoxOk 1 ⟨17, 18, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_16 :
    lm6LoAL20ab_odBoxOk 1 ⟨18, 19, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_17 :
    lm6LoAL20ab_odBoxOk 1 ⟨19, 21, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_18 :
    lm6LoAL20ab_odBoxOk 1 ⟨21, 23, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_19 :
    lm6LoAL20ab_odBoxOk 1 ⟨23, 25, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_20 :
    lm6LoAL20ab_odBoxOk 1 ⟨25, 27, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_21 :
    lm6LoAL20ab_odBoxOk 1 ⟨27, 29, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_22 :
    lm6LoAL20ab_odBoxOk 1 ⟨29, 33, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_23 :
    lm6LoAL20ab_odBoxOk 1 ⟨33, 37, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_24 :
    lm6LoAL20ab_odBoxOk 1 ⟨37, 41, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_25 :
    lm6LoAL20ab_odBoxOk 1 ⟨41, 45, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_26 :
    lm6LoAL20ab_odBoxOk 1 ⟨45, 49, 4, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_27 :
    lm6LoAL20ab_odBoxOk 1 ⟨49, 53, 4, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_28 :
    lm6LoAL20ab_odBoxOk 1 ⟨53, 61, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_29 :
    lm6LoAL20ab_odBoxOk 1 ⟨61, 69, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od1_30 :
    lm6LoAL20ab_odBoxOk 1 ⟨69, 80, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoAL20ab_od1_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_pPos lm6LoAL20ab_pNeg
      lm6LoAL20ab_pPosCol lm6LoAL20ab_pNegCol 2053 2058 2080 2110 4000 1
      20 1 2 1 lm6LoAL20ab_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od1_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAL20ab_od2_0 :
    lm6LoAL20ab_odBoxOk 2 ⟨48, 49, 16, 17, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od2_1 :
    lm6LoAL20ab_odBoxOk 2 ⟨49, 51, 16, 17, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od2_2 :
    lm6LoAL20ab_odBoxOk 2 ⟨51, 53, 16, 17, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od2_3 :
    lm6LoAL20ab_odBoxOk 2 ⟨53, 57, 16, 17, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od2_4 :
    lm6LoAL20ab_odBoxOk 2 ⟨57, 61, 16, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od2_5 :
    lm6LoAL20ab_odBoxOk 2 ⟨61, 65, 16, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od2_6 :
    lm6LoAL20ab_odBoxOk 2 ⟨65, 69, 16, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od2_7 :
    lm6LoAL20ab_odBoxOk 2 ⟨69, 73, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od2_8 :
    lm6LoAL20ab_odBoxOk 2 ⟨73, 77, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od2_9 :
    lm6LoAL20ab_odBoxOk 2 ⟨77, 85, 16, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od2_10 :
    lm6LoAL20ab_odBoxOk 2 ⟨85, 93, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od2_11 :
    lm6LoAL20ab_odBoxOk 2 ⟨93, 101, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od2_12 :
    lm6LoAL20ab_odBoxOk 2 ⟨101, 109, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od2_13 :
    lm6LoAL20ab_odBoxOk 2 ⟨109, 117, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od2_14 :
    lm6LoAL20ab_odBoxOk 2 ⟨117, 133, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od2_15 :
    lm6LoAL20ab_odBoxOk 2 ⟨133, 149, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od2_16 :
    lm6LoAL20ab_odBoxOk 2 ⟨149, 165, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od2_17 :
    lm6LoAL20ab_odBoxOk 2 ⟨165, 181, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od2_18 :
    lm6LoAL20ab_odBoxOk 2 ⟨181, 197, 16, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od2_19 :
    lm6LoAL20ab_odBoxOk 2 ⟨197, 229, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od2_20 :
    lm6LoAL20ab_odBoxOk 2 ⟨229, 261, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od2_21 :
    lm6LoAL20ab_odBoxOk 2 ⟨522, 581, 32, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od2_22 :
    lm6LoAL20ab_odBoxOk 2 ⟨581, 640, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoAL20ab_od2_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_pPos lm6LoAL20ab_pNeg
      lm6LoAL20ab_pPosCol lm6LoAL20ab_pNegCol 2053 2058 2080 2110 4000 2
      20 1 3 1 lm6LoAL20ab_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od2_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAL20ab_od3_0 :
    lm6LoAL20ab_odBoxOk 3 ⟨32, 33, 8, 16, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od3_1 :
    lm6LoAL20ab_odBoxOk 3 ⟨33, 34, 8, 16, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od3_2 :
    lm6LoAL20ab_odBoxOk 3 ⟨17, 18, 4, 16, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od3_3 :
    lm6LoAL20ab_odBoxOk 3 ⟨18, 19, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od3_4 :
    lm6LoAL20ab_odBoxOk 3 ⟨19, 20, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od3_5 :
    lm6LoAL20ab_odBoxOk 3 ⟨20, 21, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od3_6 :
    lm6LoAL20ab_odBoxOk 3 ⟨21, 22, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od3_7 :
    lm6LoAL20ab_odBoxOk 3 ⟨11, 12, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od3_8 :
    lm6LoAL20ab_odBoxOk 3 ⟨12, 13, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od3_9 :
    lm6LoAL20ab_odBoxOk 3 ⟨13, 14, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od3_10 :
    lm6LoAL20ab_odBoxOk 3 ⟨14, 15, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od3_11 :
    lm6LoAL20ab_odBoxOk 3 ⟨15, 16, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od3_12 :
    lm6LoAL20ab_odBoxOk 3 ⟨8, 9, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od3_13 :
    lm6LoAL20ab_odBoxOk 3 ⟨9, 10, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od3_14 :
    lm6LoAL20ab_odBoxOk 3 ⟨10, 11, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od3_15 :
    lm6LoAL20ab_odBoxOk 3 ⟨11, 12, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od3_16 :
    lm6LoAL20ab_odBoxOk 3 ⟨12, 13, 1, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od3_17 :
    lm6LoAL20ab_odBoxOk 3 ⟨13, 15, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od3_18 :
    lm6LoAL20ab_odBoxOk 3 ⟨15, 17, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od3_19 :
    lm6LoAL20ab_odBoxOk 3 ⟨34, 37, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od3_20 :
    lm6LoAL20ab_odBoxOk 3 ⟨37, 40, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoAL20ab_od3_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_pPos lm6LoAL20ab_pNeg
      lm6LoAL20ab_pPosCol lm6LoAL20ab_pNegCol 2053 2058 2080 2110 4000 3
      20 1 4 1 lm6LoAL20ab_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od3_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAL20ab_od4_0 :
    lm6LoAL20ab_odBoxOk 4 ⟨20, 21, 4, 15, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od4_1 :
    lm6LoAL20ab_odBoxOk 4 ⟨21, 22, 4, 15, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od4_2 :
    lm6LoAL20ab_odBoxOk 4 ⟨22, 23, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od4_3 :
    lm6LoAL20ab_odBoxOk 4 ⟨23, 25, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od4_4 :
    lm6LoAL20ab_odBoxOk 4 ⟨25, 27, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od4_5 :
    lm6LoAL20ab_odBoxOk 4 ⟨27, 29, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od4_6 :
    lm6LoAL20ab_odBoxOk 4 ⟨29, 31, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od4_7 :
    lm6LoAL20ab_odBoxOk 4 ⟨31, 35, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od4_8 :
    lm6LoAL20ab_odBoxOk 4 ⟨35, 39, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od4_9 :
    lm6LoAL20ab_odBoxOk 4 ⟨39, 43, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od4_10 :
    lm6LoAL20ab_odBoxOk 4 ⟨43, 47, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od4_11 :
    lm6LoAL20ab_odBoxOk 4 ⟨47, 51, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od4_12 :
    lm6LoAL20ab_odBoxOk 4 ⟨51, 59, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od4_13 :
    lm6LoAL20ab_odBoxOk 4 ⟨59, 67, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od4_14 :
    lm6LoAL20ab_odBoxOk 4 ⟨134, 147, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od4_15 :
    lm6LoAL20ab_odBoxOk 4 ⟨147, 160, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoAL20ab_od4_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_pPos lm6LoAL20ab_pNeg
      lm6LoAL20ab_pPosCol lm6LoAL20ab_pNegCol 2053 2058 2080 2110 4000 4
      20 1 5 1 lm6LoAL20ab_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od4_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAL20ab_od5_0 :
    lm6LoAL20ab_odBoxOk 5 ⟨24, 25, 4, 14, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od5_1 :
    lm6LoAL20ab_odBoxOk 5 ⟨25, 27, 4, 14, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od5_2 :
    lm6LoAL20ab_odBoxOk 5 ⟨27, 29, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od5_3 :
    lm6LoAL20ab_odBoxOk 5 ⟨29, 31, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od5_4 :
    lm6LoAL20ab_odBoxOk 5 ⟨31, 33, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od5_5 :
    lm6LoAL20ab_odBoxOk 5 ⟨33, 35, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od5_6 :
    lm6LoAL20ab_odBoxOk 5 ⟨35, 39, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od5_7 :
    lm6LoAL20ab_odBoxOk 5 ⟨39, 43, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od5_8 :
    lm6LoAL20ab_odBoxOk 5 ⟨43, 47, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od5_9 :
    lm6LoAL20ab_odBoxOk 5 ⟨47, 51, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od5_10 :
    lm6LoAL20ab_odBoxOk 5 ⟨51, 55, 4, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od5_11 :
    lm6LoAL20ab_odBoxOk 5 ⟨55, 63, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od5_12 :
    lm6LoAL20ab_odBoxOk 5 ⟨63, 71, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od5_13 :
    lm6LoAL20ab_odBoxOk 5 ⟨71, 80, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoAL20ab_od5_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_pPos lm6LoAL20ab_pNeg
      lm6LoAL20ab_pPosCol lm6LoAL20ab_pNegCol 2053 2058 2080 2110 4000 5
      20 1 6 1 lm6LoAL20ab_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od5_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoAL20ab_od6_0 :
    lm6LoAL20ab_odBoxOk 6 ⟨14, 15, 2, 13, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od6_1 :
    lm6LoAL20ab_odBoxOk 6 ⟨15, 16, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od6_2 :
    lm6LoAL20ab_odBoxOk 6 ⟨16, 17, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od6_3 :
    lm6LoAL20ab_odBoxOk 6 ⟨17, 18, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od6_4 :
    lm6LoAL20ab_odBoxOk 6 ⟨9, 10, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od6_5 :
    lm6LoAL20ab_odBoxOk 6 ⟨10, 11, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od6_6 :
    lm6LoAL20ab_odBoxOk 6 ⟨11, 12, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od6_7 :
    lm6LoAL20ab_odBoxOk 6 ⟨12, 13, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od6_8 :
    lm6LoAL20ab_odBoxOk 6 ⟨13, 15, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od6_9 :
    lm6LoAL20ab_odBoxOk 6 ⟨15, 17, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoAL20ab_od6_10 :
    lm6LoAL20ab_odBoxOk 6 ⟨17, 20, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6LoAL20ab_od6_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I
      lm6LoAL20ab_pPos lm6LoAL20ab_pNeg
      lm6LoAL20ab_pPosCol lm6LoAL20ab_pNegCol 2053 2058 2080 2110 4000 6
      20 1 7 1 lm6LoAL20ab_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoAL20ab_od6_10 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
