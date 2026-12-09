/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1HiCapGapCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.501828125, 0.501875] x [1.0900, 1.0905]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..18]` for `lm1HiCapGap` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1HiCapGap_od0_0 :
    lm1HiCapGap_odBoxOk 0 ⟨12, 13, 4, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od0_1 :
    lm1HiCapGap_odBoxOk 0 ⟨13, 14, 4, 37, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od0_2 :
    lm1HiCapGap_odBoxOk 0 ⟨14, 15, 4, 37, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od0_3 :
    lm1HiCapGap_odBoxOk 0 ⟨15, 17, 4, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od0_4 :
    lm1HiCapGap_odBoxOk 0 ⟨17, 19, 4, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od0_5 :
    lm1HiCapGap_odBoxOk 0 ⟨19, 21, 4, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od0_6 :
    lm1HiCapGap_odBoxOk 0 ⟨21, 23, 4, 35, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od0_7 :
    lm1HiCapGap_odBoxOk 0 ⟨23, 25, 4, 35, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od0_8 :
    lm1HiCapGap_odBoxOk 0 ⟨25, 29, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od0_9 :
    lm1HiCapGap_odBoxOk 0 ⟨29, 33, 4, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od0_10 :
    lm1HiCapGap_odBoxOk 0 ⟨33, 37, 4, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od0_11 :
    lm1HiCapGap_odBoxOk 0 ⟨37, 41, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od0_12 :
    lm1HiCapGap_odBoxOk 0 ⟨41, 45, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od0_13 :
    lm1HiCapGap_odBoxOk 0 ⟨45, 49, 4, 29, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od0_14 :
    lm1HiCapGap_odBoxOk 0 ⟨49, 57, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od0_15 :
    lm1HiCapGap_odBoxOk 0 ⟨57, 65, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od0_16 :
    lm1HiCapGap_odBoxOk 0 ⟨65, 73, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od0_17 :
    lm1HiCapGap_odBoxOk 0 ⟨73, 81, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od0_18 :
    lm1HiCapGap_odBoxOk 0 ⟨81, 89, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od0_19 :
    lm1HiCapGap_odBoxOk 0 ⟨89, 97, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od0_20 :
    lm1HiCapGap_odBoxOk 0 ⟨97, 113, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od0_21 :
    lm1HiCapGap_odBoxOk 0 ⟨113, 129, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od0_22 :
    lm1HiCapGap_odBoxOk 0 ⟨129, 145, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od0_23 :
    lm1HiCapGap_odBoxOk 0 ⟨145, 160, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1HiCapGap_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1HiCapGap_pPos lm1HiCapGap_pNeg
      lm1HiCapGap_pPosCol lm1HiCapGap_pNegCol 32117 32120 69760 69792 64000 0
      40 1 3 1 lm1HiCapGap_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od0_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1HiCapGap_od1_0 :
    lm1HiCapGap_odBoxOk 1 ⟨16, 17, 8, 38, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_1 :
    lm1HiCapGap_odBoxOk 1 ⟨17, 18, 8, 38, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_2 :
    lm1HiCapGap_odBoxOk 1 ⟨18, 19, 8, 38, 7, 0, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_3 :
    lm1HiCapGap_odBoxOk 1 ⟨19, 20, 8, 38, 7, 0, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_4 :
    lm1HiCapGap_odBoxOk 1 ⟨20, 21, 8, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_5 :
    lm1HiCapGap_odBoxOk 1 ⟨21, 22, 8, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_6 :
    lm1HiCapGap_odBoxOk 1 ⟨22, 23, 8, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_7 :
    lm1HiCapGap_odBoxOk 1 ⟨23, 24, 8, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_8 :
    lm1HiCapGap_odBoxOk 1 ⟨12, 13, 4, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_9 :
    lm1HiCapGap_odBoxOk 1 ⟨13, 14, 4, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_10 :
    lm1HiCapGap_odBoxOk 1 ⟨14, 15, 4, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_11 :
    lm1HiCapGap_odBoxOk 1 ⟨15, 16, 4, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_12 :
    lm1HiCapGap_odBoxOk 1 ⟨16, 17, 4, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_13 :
    lm1HiCapGap_odBoxOk 1 ⟨17, 19, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_14 :
    lm1HiCapGap_odBoxOk 1 ⟨19, 21, 4, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_15 :
    lm1HiCapGap_odBoxOk 1 ⟨21, 23, 4, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_16 :
    lm1HiCapGap_odBoxOk 1 ⟨23, 25, 4, 35, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_17 :
    lm1HiCapGap_odBoxOk 1 ⟨25, 29, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_18 :
    lm1HiCapGap_odBoxOk 1 ⟨29, 33, 4, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_19 :
    lm1HiCapGap_odBoxOk 1 ⟨33, 37, 4, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_20 :
    lm1HiCapGap_odBoxOk 1 ⟨37, 41, 4, 31, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_21 :
    lm1HiCapGap_odBoxOk 1 ⟨41, 45, 4, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_22 :
    lm1HiCapGap_odBoxOk 1 ⟨45, 53, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_23 :
    lm1HiCapGap_odBoxOk 1 ⟨53, 61, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_24 :
    lm1HiCapGap_odBoxOk 1 ⟨61, 69, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_25 :
    lm1HiCapGap_odBoxOk 1 ⟨69, 77, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_26 :
    lm1HiCapGap_odBoxOk 1 ⟨77, 85, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_27 :
    lm1HiCapGap_odBoxOk 1 ⟨85, 101, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_28 :
    lm1HiCapGap_odBoxOk 1 ⟨101, 117, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_29 :
    lm1HiCapGap_odBoxOk 1 ⟨117, 133, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_30 :
    lm1HiCapGap_odBoxOk 1 ⟨133, 149, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od1_31 :
    lm1HiCapGap_odBoxOk 1 ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1HiCapGap_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1HiCapGap_pPos lm1HiCapGap_pNeg
      lm1HiCapGap_pPosCol lm1HiCapGap_pNegCol 32117 32120 69760 69792 64000 1
      40 1 2 1 lm1HiCapGap_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od1_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1HiCapGap_od2_0 :
    lm1HiCapGap_odBoxOk 2 ⟨24, 25, 8, 37, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_1 :
    lm1HiCapGap_odBoxOk 2 ⟨50, 51, 16, 37, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_2 :
    lm1HiCapGap_odBoxOk 2 ⟨51, 52, 16, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_3 :
    lm1HiCapGap_odBoxOk 2 ⟨52, 53, 16, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_4 :
    lm1HiCapGap_odBoxOk 2 ⟨53, 55, 16, 37, 11, 4, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_5 :
    lm1HiCapGap_odBoxOk 2 ⟨55, 57, 16, 37, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_6 :
    lm1HiCapGap_odBoxOk 2 ⟨57, 59, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_7 :
    lm1HiCapGap_odBoxOk 2 ⟨59, 61, 16, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_8 :
    lm1HiCapGap_odBoxOk 2 ⟨61, 65, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_9 :
    lm1HiCapGap_odBoxOk 2 ⟨65, 69, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_10 :
    lm1HiCapGap_odBoxOk 2 ⟨69, 73, 16, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_11 :
    lm1HiCapGap_odBoxOk 2 ⟨73, 81, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_12 :
    lm1HiCapGap_odBoxOk 2 ⟨81, 89, 16, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_13 :
    lm1HiCapGap_odBoxOk 2 ⟨89, 97, 16, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_14 :
    lm1HiCapGap_odBoxOk 2 ⟨97, 105, 16, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_15 :
    lm1HiCapGap_odBoxOk 2 ⟨105, 113, 16, 34, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_16 :
    lm1HiCapGap_odBoxOk 2 ⟨113, 129, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_17 :
    lm1HiCapGap_odBoxOk 2 ⟨129, 145, 16, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_18 :
    lm1HiCapGap_odBoxOk 2 ⟨145, 161, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_19 :
    lm1HiCapGap_odBoxOk 2 ⟨161, 177, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_20 :
    lm1HiCapGap_odBoxOk 2 ⟨177, 193, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_21 :
    lm1HiCapGap_odBoxOk 2 ⟨193, 225, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_22 :
    lm1HiCapGap_odBoxOk 2 ⟨225, 257, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_23 :
    lm1HiCapGap_odBoxOk 2 ⟨257, 289, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_24 :
    lm1HiCapGap_odBoxOk 2 ⟨289, 321, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_25 :
    lm1HiCapGap_odBoxOk 2 ⟨321, 353, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_26 :
    lm1HiCapGap_odBoxOk 2 ⟨353, 385, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_27 :
    lm1HiCapGap_odBoxOk 2 ⟨385, 449, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_28 :
    lm1HiCapGap_odBoxOk 2 ⟨449, 513, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_29 :
    lm1HiCapGap_odBoxOk 2 ⟨513, 577, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od2_30 :
    lm1HiCapGap_odBoxOk 2 ⟨577, 640, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1HiCapGap_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1HiCapGap_pPos lm1HiCapGap_pNeg
      lm1HiCapGap_pPosCol lm1HiCapGap_pNegCol 32117 32120 69760 69792 64000 2
      40 1 3 1 lm1HiCapGap_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od2_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1HiCapGap_od3_0 :
    lm1HiCapGap_odBoxOk 3 ⟨16, 17, 4, 36, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od3_1 :
    lm1HiCapGap_odBoxOk 3 ⟨17, 18, 4, 36, 7, 0, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od3_2 :
    lm1HiCapGap_odBoxOk 3 ⟨36, 37, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od3_3 :
    lm1HiCapGap_odBoxOk 3 ⟨37, 38, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od3_4 :
    lm1HiCapGap_odBoxOk 3 ⟨38, 39, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od3_5 :
    lm1HiCapGap_odBoxOk 3 ⟨39, 41, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od3_6 :
    lm1HiCapGap_odBoxOk 3 ⟨41, 43, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od3_7 :
    lm1HiCapGap_odBoxOk 3 ⟨43, 45, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od3_8 :
    lm1HiCapGap_odBoxOk 3 ⟨45, 47, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od3_9 :
    lm1HiCapGap_odBoxOk 3 ⟨47, 51, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od3_10 :
    lm1HiCapGap_odBoxOk 3 ⟨51, 55, 8, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od3_11 :
    lm1HiCapGap_odBoxOk 3 ⟨55, 59, 8, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od3_12 :
    lm1HiCapGap_odBoxOk 3 ⟨59, 67, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od3_13 :
    lm1HiCapGap_odBoxOk 3 ⟨67, 75, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od3_14 :
    lm1HiCapGap_odBoxOk 3 ⟨75, 83, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od3_15 :
    lm1HiCapGap_odBoxOk 3 ⟨83, 91, 8, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od3_16 :
    lm1HiCapGap_odBoxOk 3 ⟨91, 107, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od3_17 :
    lm1HiCapGap_odBoxOk 3 ⟨107, 123, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od3_18 :
    lm1HiCapGap_odBoxOk 3 ⟨123, 139, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od3_19 :
    lm1HiCapGap_odBoxOk 3 ⟨139, 155, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od3_20 :
    lm1HiCapGap_odBoxOk 3 ⟨155, 171, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od3_21 :
    lm1HiCapGap_odBoxOk 3 ⟨171, 203, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od3_22 :
    lm1HiCapGap_odBoxOk 3 ⟨203, 235, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od3_23 :
    lm1HiCapGap_odBoxOk 3 ⟨235, 267, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od3_24 :
    lm1HiCapGap_odBoxOk 3 ⟨267, 299, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od3_25 :
    lm1HiCapGap_odBoxOk 3 ⟨299, 320, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1HiCapGap_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1HiCapGap_pPos lm1HiCapGap_pNeg
      lm1HiCapGap_pPosCol lm1HiCapGap_pNegCol 32117 32120 69760 69792 64000 3
      40 1 4 1 lm1HiCapGap_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od3_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1HiCapGap_od4_0 :
    lm1HiCapGap_odBoxOk 4 ⟨20, 21, 4, 35, 7, 0, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od4_1 :
    lm1HiCapGap_odBoxOk 4 ⟨21, 22, 4, 35, 5, 0, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od4_2 :
    lm1HiCapGap_odBoxOk 4 ⟨22, 23, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od4_3 :
    lm1HiCapGap_odBoxOk 4 ⟨23, 24, 4, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od4_4 :
    lm1HiCapGap_odBoxOk 4 ⟨12, 13, 2, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od4_5 :
    lm1HiCapGap_odBoxOk 4 ⟨13, 14, 2, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od4_6 :
    lm1HiCapGap_odBoxOk 4 ⟨14, 15, 2, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od4_7 :
    lm1HiCapGap_odBoxOk 4 ⟨15, 16, 2, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od4_8 :
    lm1HiCapGap_odBoxOk 4 ⟨8, 9, 1, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od4_9 :
    lm1HiCapGap_odBoxOk 4 ⟨9, 10, 1, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od4_10 :
    lm1HiCapGap_odBoxOk 4 ⟨10, 11, 1, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od4_11 :
    lm1HiCapGap_odBoxOk 4 ⟨11, 12, 1, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od4_12 :
    lm1HiCapGap_odBoxOk 4 ⟨12, 13, 1, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od4_13 :
    lm1HiCapGap_odBoxOk 4 ⟨13, 15, 1, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od4_14 :
    lm1HiCapGap_odBoxOk 4 ⟨15, 17, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od4_15 :
    lm1HiCapGap_odBoxOk 4 ⟨17, 19, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od4_16 :
    lm1HiCapGap_odBoxOk 4 ⟨19, 21, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od4_17 :
    lm1HiCapGap_odBoxOk 4 ⟨21, 23, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od4_18 :
    lm1HiCapGap_odBoxOk 4 ⟨23, 25, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od4_19 :
    lm1HiCapGap_odBoxOk 4 ⟨25, 29, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od4_20 :
    lm1HiCapGap_odBoxOk 4 ⟨29, 33, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od4_21 :
    lm1HiCapGap_odBoxOk 4 ⟨33, 37, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od4_22 :
    lm1HiCapGap_odBoxOk 4 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1HiCapGap_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1HiCapGap_pPos lm1HiCapGap_pNeg
      lm1HiCapGap_pPosCol lm1HiCapGap_pNegCol 32117 32120 69760 69792 64000 4
      40 1 5 1 lm1HiCapGap_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od4_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1HiCapGap_od5_0 :
    lm1HiCapGap_odBoxOk 5 ⟨24, 25, 4, 34, 5, 0, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od5_1 :
    lm1HiCapGap_odBoxOk 5 ⟨25, 26, 4, 34, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od5_2 :
    lm1HiCapGap_odBoxOk 5 ⟨52, 53, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od5_3 :
    lm1HiCapGap_odBoxOk 5 ⟨53, 54, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od5_4 :
    lm1HiCapGap_odBoxOk 5 ⟨54, 55, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od5_5 :
    lm1HiCapGap_odBoxOk 5 ⟨55, 56, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od5_6 :
    lm1HiCapGap_odBoxOk 5 ⟨28, 29, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od5_7 :
    lm1HiCapGap_odBoxOk 5 ⟨29, 30, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od5_8 :
    lm1HiCapGap_odBoxOk 5 ⟨30, 31, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od5_9 :
    lm1HiCapGap_odBoxOk 5 ⟨31, 33, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od5_10 :
    lm1HiCapGap_odBoxOk 5 ⟨33, 35, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od5_11 :
    lm1HiCapGap_odBoxOk 5 ⟨35, 37, 4, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od5_12 :
    lm1HiCapGap_odBoxOk 5 ⟨37, 41, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od5_13 :
    lm1HiCapGap_odBoxOk 5 ⟨41, 45, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od5_14 :
    lm1HiCapGap_odBoxOk 5 ⟨45, 49, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od5_15 :
    lm1HiCapGap_odBoxOk 5 ⟨49, 53, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od5_16 :
    lm1HiCapGap_odBoxOk 5 ⟨53, 61, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od5_17 :
    lm1HiCapGap_odBoxOk 5 ⟨61, 69, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od5_18 :
    lm1HiCapGap_odBoxOk 5 ⟨69, 77, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od5_19 :
    lm1HiCapGap_odBoxOk 5 ⟨77, 85, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od5_20 :
    lm1HiCapGap_odBoxOk 5 ⟨85, 93, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od5_21 :
    lm1HiCapGap_odBoxOk 5 ⟨93, 109, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od5_22 :
    lm1HiCapGap_odBoxOk 5 ⟨109, 125, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od5_23 :
    lm1HiCapGap_odBoxOk 5 ⟨125, 141, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od5_24 :
    lm1HiCapGap_odBoxOk 5 ⟨141, 157, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od5_25 :
    lm1HiCapGap_odBoxOk 5 ⟨157, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1HiCapGap_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1HiCapGap_pPos lm1HiCapGap_pNeg
      lm1HiCapGap_pPosCol lm1HiCapGap_pNegCol 32117 32120 69760 69792 64000 5
      40 1 6 1 lm1HiCapGap_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od5_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1HiCapGap_od6_0 :
    lm1HiCapGap_odBoxOk 6 ⟨28, 29, 4, 33, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od6_1 :
    lm1HiCapGap_odBoxOk 6 ⟨29, 31, 4, 33, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od6_2 :
    lm1HiCapGap_odBoxOk 6 ⟨31, 33, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od6_3 :
    lm1HiCapGap_odBoxOk 6 ⟨33, 35, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od6_4 :
    lm1HiCapGap_odBoxOk 6 ⟨35, 37, 4, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od6_5 :
    lm1HiCapGap_odBoxOk 6 ⟨37, 39, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od6_6 :
    lm1HiCapGap_odBoxOk 6 ⟨39, 43, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od6_7 :
    lm1HiCapGap_odBoxOk 6 ⟨43, 47, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od6_8 :
    lm1HiCapGap_odBoxOk 6 ⟨47, 51, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od6_9 :
    lm1HiCapGap_odBoxOk 6 ⟨51, 55, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od6_10 :
    lm1HiCapGap_odBoxOk 6 ⟨55, 59, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od6_11 :
    lm1HiCapGap_odBoxOk 6 ⟨59, 67, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od6_12 :
    lm1HiCapGap_odBoxOk 6 ⟨67, 75, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od6_13 :
    lm1HiCapGap_odBoxOk 6 ⟨75, 83, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od6_14 :
    lm1HiCapGap_odBoxOk 6 ⟨83, 91, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od6_15 :
    lm1HiCapGap_odBoxOk 6 ⟨91, 99, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od6_16 :
    lm1HiCapGap_odBoxOk 6 ⟨99, 115, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od6_17 :
    lm1HiCapGap_odBoxOk 6 ⟨115, 131, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od6_18 :
    lm1HiCapGap_odBoxOk 6 ⟨131, 147, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od6_19 :
    lm1HiCapGap_odBoxOk 6 ⟨147, 160, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1HiCapGap_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1HiCapGap_pPos lm1HiCapGap_pNeg
      lm1HiCapGap_pPosCol lm1HiCapGap_pNegCol 32117 32120 69760 69792 64000 6
      40 1 7 1 lm1HiCapGap_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od6_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1HiCapGap_od7_0 :
    lm1HiCapGap_odBoxOk 7 ⟨32, 33, 4, 32, 5, 0, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od7_1 :
    lm1HiCapGap_odBoxOk 7 ⟨33, 34, 4, 32, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od7_2 :
    lm1HiCapGap_odBoxOk 7 ⟨68, 69, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od7_3 :
    lm1HiCapGap_odBoxOk 7 ⟨69, 71, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od7_4 :
    lm1HiCapGap_odBoxOk 7 ⟨71, 73, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od7_5 :
    lm1HiCapGap_odBoxOk 7 ⟨73, 75, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od7_6 :
    lm1HiCapGap_odBoxOk 7 ⟨75, 77, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od7_7 :
    lm1HiCapGap_odBoxOk 7 ⟨77, 81, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od7_8 :
    lm1HiCapGap_odBoxOk 7 ⟨81, 85, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od7_9 :
    lm1HiCapGap_odBoxOk 7 ⟨85, 93, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od7_10 :
    lm1HiCapGap_odBoxOk 7 ⟨93, 101, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od7_11 :
    lm1HiCapGap_odBoxOk 7 ⟨101, 109, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od7_12 :
    lm1HiCapGap_odBoxOk 7 ⟨109, 125, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od7_13 :
    lm1HiCapGap_odBoxOk 7 ⟨125, 141, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od7_14 :
    lm1HiCapGap_odBoxOk 7 ⟨141, 157, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od7_15 :
    lm1HiCapGap_odBoxOk 7 ⟨157, 173, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od7_16 :
    lm1HiCapGap_odBoxOk 7 ⟨173, 189, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od7_17 :
    lm1HiCapGap_odBoxOk 7 ⟨189, 221, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od7_18 :
    lm1HiCapGap_odBoxOk 7 ⟨221, 253, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od7_19 :
    lm1HiCapGap_odBoxOk 7 ⟨253, 285, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od7_20 :
    lm1HiCapGap_odBoxOk 7 ⟨285, 317, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od7_21 :
    lm1HiCapGap_odBoxOk 7 ⟨317, 320, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1HiCapGap_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1HiCapGap_pPos lm1HiCapGap_pNeg
      lm1HiCapGap_pPosCol lm1HiCapGap_pNegCol 32117 32120 69760 69792 64000 7
      40 1 8 1 lm1HiCapGap_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od7_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1HiCapGap_od8_0 :
    lm1HiCapGap_odBoxOk 8 ⟨18, 19, 2, 31, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od8_1 :
    lm1HiCapGap_odBoxOk 8 ⟨38, 39, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od8_2 :
    lm1HiCapGap_odBoxOk 8 ⟨39, 41, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od8_3 :
    lm1HiCapGap_odBoxOk 8 ⟨41, 43, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od8_4 :
    lm1HiCapGap_odBoxOk 8 ⟨43, 45, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od8_5 :
    lm1HiCapGap_odBoxOk 8 ⟨45, 49, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od8_6 :
    lm1HiCapGap_odBoxOk 8 ⟨49, 53, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od8_7 :
    lm1HiCapGap_odBoxOk 8 ⟨53, 57, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od8_8 :
    lm1HiCapGap_odBoxOk 8 ⟨57, 61, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od8_9 :
    lm1HiCapGap_odBoxOk 8 ⟨61, 65, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od8_10 :
    lm1HiCapGap_odBoxOk 8 ⟨65, 73, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od8_11 :
    lm1HiCapGap_odBoxOk 8 ⟨73, 81, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od8_12 :
    lm1HiCapGap_odBoxOk 8 ⟨81, 89, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od8_13 :
    lm1HiCapGap_odBoxOk 8 ⟨89, 97, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od8_14 :
    lm1HiCapGap_odBoxOk 8 ⟨97, 105, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od8_15 :
    lm1HiCapGap_odBoxOk 8 ⟨105, 121, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od8_16 :
    lm1HiCapGap_odBoxOk 8 ⟨121, 137, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od8_17 :
    lm1HiCapGap_odBoxOk 8 ⟨137, 153, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od8_18 :
    lm1HiCapGap_odBoxOk 8 ⟨153, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1HiCapGap_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1HiCapGap_pPos lm1HiCapGap_pNeg
      lm1HiCapGap_pPosCol lm1HiCapGap_pNegCol 32117 32120 69760 69792 64000 8
      40 1 9 1 lm1HiCapGap_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od8_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1HiCapGap_od9_0 :
    lm1HiCapGap_odBoxOk 9 ⟨40, 41, 4, 30, 5, 0, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od9_1 :
    lm1HiCapGap_odBoxOk 9 ⟨41, 42, 4, 30, 5, 0, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od9_2 :
    lm1HiCapGap_odBoxOk 9 ⟨42, 43, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od9_3 :
    lm1HiCapGap_odBoxOk 9 ⟨43, 44, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od9_4 :
    lm1HiCapGap_odBoxOk 9 ⟨44, 45, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od9_5 :
    lm1HiCapGap_odBoxOk 9 ⟨45, 47, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od9_6 :
    lm1HiCapGap_odBoxOk 9 ⟨47, 49, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od9_7 :
    lm1HiCapGap_odBoxOk 9 ⟨49, 51, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od9_8 :
    lm1HiCapGap_odBoxOk 9 ⟨51, 55, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od9_9 :
    lm1HiCapGap_odBoxOk 9 ⟨55, 59, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od9_10 :
    lm1HiCapGap_odBoxOk 9 ⟨59, 63, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od9_11 :
    lm1HiCapGap_odBoxOk 9 ⟨63, 71, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od9_12 :
    lm1HiCapGap_odBoxOk 9 ⟨71, 79, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od9_13 :
    lm1HiCapGap_odBoxOk 9 ⟨79, 87, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od9_14 :
    lm1HiCapGap_odBoxOk 9 ⟨87, 95, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od9_15 :
    lm1HiCapGap_odBoxOk 9 ⟨95, 111, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od9_16 :
    lm1HiCapGap_odBoxOk 9 ⟨111, 127, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od9_17 :
    lm1HiCapGap_odBoxOk 9 ⟨127, 143, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od9_18 :
    lm1HiCapGap_odBoxOk 9 ⟨143, 159, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od9_19 :
    lm1HiCapGap_odBoxOk 9 ⟨159, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1HiCapGap_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1HiCapGap_pPos lm1HiCapGap_pNeg
      lm1HiCapGap_pPosCol lm1HiCapGap_pNegCol 32117 32120 69760 69792 64000 9
      40 1 10 1 lm1HiCapGap_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od9_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1HiCapGap_od10_0 :
    lm1HiCapGap_odBoxOk 10 ⟨22, 23, 2, 29, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od10_1 :
    lm1HiCapGap_odBoxOk 10 ⟨46, 47, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od10_2 :
    lm1HiCapGap_odBoxOk 10 ⟨47, 49, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od10_3 :
    lm1HiCapGap_odBoxOk 10 ⟨49, 51, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od10_4 :
    lm1HiCapGap_odBoxOk 10 ⟨51, 53, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od10_5 :
    lm1HiCapGap_odBoxOk 10 ⟨53, 57, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od10_6 :
    lm1HiCapGap_odBoxOk 10 ⟨57, 61, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od10_7 :
    lm1HiCapGap_odBoxOk 10 ⟨61, 65, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od10_8 :
    lm1HiCapGap_odBoxOk 10 ⟨65, 69, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od10_9 :
    lm1HiCapGap_odBoxOk 10 ⟨69, 77, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od10_10 :
    lm1HiCapGap_odBoxOk 10 ⟨77, 85, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od10_11 :
    lm1HiCapGap_odBoxOk 10 ⟨85, 93, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od10_12 :
    lm1HiCapGap_odBoxOk 10 ⟨93, 101, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od10_13 :
    lm1HiCapGap_odBoxOk 10 ⟨101, 109, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od10_14 :
    lm1HiCapGap_odBoxOk 10 ⟨109, 125, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od10_15 :
    lm1HiCapGap_odBoxOk 10 ⟨125, 141, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od10_16 :
    lm1HiCapGap_odBoxOk 10 ⟨141, 157, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od10_17 :
    lm1HiCapGap_odBoxOk 10 ⟨157, 160, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1HiCapGap_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1HiCapGap_pPos lm1HiCapGap_pNeg
      lm1HiCapGap_pPosCol lm1HiCapGap_pNegCol 32117 32120 69760 69792 64000 10
      40 1 11 1 lm1HiCapGap_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od10_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1HiCapGap_od11_0 :
    lm1HiCapGap_odBoxOk 11 ⟨48, 49, 4, 28, 5, 0, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od11_1 :
    lm1HiCapGap_odBoxOk 11 ⟨49, 51, 4, 28, 7, 0, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od11_2 :
    lm1HiCapGap_odBoxOk 11 ⟨51, 52, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od11_3 :
    lm1HiCapGap_odBoxOk 11 ⟨26, 27, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od11_4 :
    lm1HiCapGap_odBoxOk 11 ⟨27, 28, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od11_5 :
    lm1HiCapGap_odBoxOk 11 ⟨28, 29, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od11_6 :
    lm1HiCapGap_odBoxOk 11 ⟨29, 31, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od11_7 :
    lm1HiCapGap_odBoxOk 11 ⟨31, 33, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od11_8 :
    lm1HiCapGap_odBoxOk 11 ⟨33, 35, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od11_9 :
    lm1HiCapGap_odBoxOk 11 ⟨35, 39, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od11_10 :
    lm1HiCapGap_odBoxOk 11 ⟨39, 43, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od11_11 :
    lm1HiCapGap_odBoxOk 11 ⟨43, 47, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od11_12 :
    lm1HiCapGap_odBoxOk 11 ⟨47, 51, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od11_13 :
    lm1HiCapGap_odBoxOk 11 ⟨51, 59, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od11_14 :
    lm1HiCapGap_odBoxOk 11 ⟨59, 67, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od11_15 :
    lm1HiCapGap_odBoxOk 11 ⟨67, 75, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od11_16 :
    lm1HiCapGap_odBoxOk 11 ⟨75, 80, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1HiCapGap_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1HiCapGap_pPos lm1HiCapGap_pNeg
      lm1HiCapGap_pPosCol lm1HiCapGap_pNegCol 32117 32120 69760 69792 64000 11
      40 1 12 1 lm1HiCapGap_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od11_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1HiCapGap_od12_0 :
    lm1HiCapGap_odBoxOk 12 ⟨26, 27, 2, 27, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od12_1 :
    lm1HiCapGap_odBoxOk 12 ⟨54, 55, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od12_2 :
    lm1HiCapGap_odBoxOk 12 ⟨55, 57, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od12_3 :
    lm1HiCapGap_odBoxOk 12 ⟨57, 59, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od12_4 :
    lm1HiCapGap_odBoxOk 12 ⟨59, 63, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od12_5 :
    lm1HiCapGap_odBoxOk 12 ⟨63, 67, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od12_6 :
    lm1HiCapGap_odBoxOk 12 ⟨67, 71, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od12_7 :
    lm1HiCapGap_odBoxOk 12 ⟨71, 75, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od12_8 :
    lm1HiCapGap_odBoxOk 12 ⟨75, 83, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od12_9 :
    lm1HiCapGap_odBoxOk 12 ⟨83, 91, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od12_10 :
    lm1HiCapGap_odBoxOk 12 ⟨91, 99, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od12_11 :
    lm1HiCapGap_odBoxOk 12 ⟨99, 107, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od12_12 :
    lm1HiCapGap_odBoxOk 12 ⟨107, 115, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od12_13 :
    lm1HiCapGap_odBoxOk 12 ⟨115, 131, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od12_14 :
    lm1HiCapGap_odBoxOk 12 ⟨131, 147, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od12_15 :
    lm1HiCapGap_odBoxOk 12 ⟨147, 160, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1HiCapGap_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1HiCapGap_pPos lm1HiCapGap_pNeg
      lm1HiCapGap_pPosCol lm1HiCapGap_pNegCol 32117 32120 69760 69792 64000 12
      40 1 13 1 lm1HiCapGap_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od12_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1HiCapGap_od13_0 :
    lm1HiCapGap_odBoxOk 13 ⟨56, 57, 4, 26, 5, 0, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od13_1 :
    lm1HiCapGap_odBoxOk 13 ⟨57, 59, 4, 26, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od13_2 :
    lm1HiCapGap_odBoxOk 13 ⟨59, 60, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od13_3 :
    lm1HiCapGap_odBoxOk 13 ⟨30, 31, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od13_4 :
    lm1HiCapGap_odBoxOk 13 ⟨31, 32, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od13_5 :
    lm1HiCapGap_odBoxOk 13 ⟨32, 33, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od13_6 :
    lm1HiCapGap_odBoxOk 13 ⟨33, 35, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od13_7 :
    lm1HiCapGap_odBoxOk 13 ⟨35, 37, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od13_8 :
    lm1HiCapGap_odBoxOk 13 ⟨37, 39, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od13_9 :
    lm1HiCapGap_odBoxOk 13 ⟨39, 43, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od13_10 :
    lm1HiCapGap_odBoxOk 13 ⟨43, 47, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od13_11 :
    lm1HiCapGap_odBoxOk 13 ⟨47, 51, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od13_12 :
    lm1HiCapGap_odBoxOk 13 ⟨51, 55, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od13_13 :
    lm1HiCapGap_odBoxOk 13 ⟨55, 63, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od13_14 :
    lm1HiCapGap_odBoxOk 13 ⟨63, 71, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od13_15 :
    lm1HiCapGap_odBoxOk 13 ⟨71, 79, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od13_16 :
    lm1HiCapGap_odBoxOk 13 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1HiCapGap_od13_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1HiCapGap_pPos lm1HiCapGap_pNeg
      lm1HiCapGap_pPosCol lm1HiCapGap_pNegCol 32117 32120 69760 69792 64000 13
      40 1 14 1 lm1HiCapGap_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od13_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1HiCapGap_od14_0 :
    lm1HiCapGap_odBoxOk 14 ⟨30, 31, 2, 25, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od14_1 :
    lm1HiCapGap_odBoxOk 14 ⟨31, 32, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od14_2 :
    lm1HiCapGap_odBoxOk 14 ⟨32, 33, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od14_3 :
    lm1HiCapGap_odBoxOk 14 ⟨33, 35, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od14_4 :
    lm1HiCapGap_odBoxOk 14 ⟨35, 37, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od14_5 :
    lm1HiCapGap_odBoxOk 14 ⟨37, 39, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od14_6 :
    lm1HiCapGap_odBoxOk 14 ⟨39, 41, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od14_7 :
    lm1HiCapGap_odBoxOk 14 ⟨41, 45, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od14_8 :
    lm1HiCapGap_odBoxOk 14 ⟨45, 49, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od14_9 :
    lm1HiCapGap_odBoxOk 14 ⟨49, 53, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od14_10 :
    lm1HiCapGap_odBoxOk 14 ⟨53, 57, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od14_11 :
    lm1HiCapGap_odBoxOk 14 ⟨57, 61, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od14_12 :
    lm1HiCapGap_odBoxOk 14 ⟨61, 69, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od14_13 :
    lm1HiCapGap_odBoxOk 14 ⟨69, 77, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od14_14 :
    lm1HiCapGap_odBoxOk 14 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1HiCapGap_od14_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1HiCapGap_pPos lm1HiCapGap_pNeg
      lm1HiCapGap_pPosCol lm1HiCapGap_pNegCol 32117 32120 69760 69792 64000 14
      40 1 15 1 lm1HiCapGap_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od14_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1HiCapGap_od15_0 :
    lm1HiCapGap_odBoxOk 15 ⟨32, 33, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od15_1 :
    lm1HiCapGap_odBoxOk 15 ⟨66, 67, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od15_2 :
    lm1HiCapGap_odBoxOk 15 ⟨67, 69, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od15_3 :
    lm1HiCapGap_odBoxOk 15 ⟨69, 71, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od15_4 :
    lm1HiCapGap_odBoxOk 15 ⟨71, 73, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od15_5 :
    lm1HiCapGap_odBoxOk 15 ⟨73, 77, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od15_6 :
    lm1HiCapGap_odBoxOk 15 ⟨77, 81, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od15_7 :
    lm1HiCapGap_odBoxOk 15 ⟨81, 85, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od15_8 :
    lm1HiCapGap_odBoxOk 15 ⟨85, 93, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od15_9 :
    lm1HiCapGap_odBoxOk 15 ⟨93, 101, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od15_10 :
    lm1HiCapGap_odBoxOk 15 ⟨101, 109, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od15_11 :
    lm1HiCapGap_odBoxOk 15 ⟨109, 117, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od15_12 :
    lm1HiCapGap_odBoxOk 15 ⟨117, 133, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od15_13 :
    lm1HiCapGap_odBoxOk 15 ⟨133, 149, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od15_14 :
    lm1HiCapGap_odBoxOk 15 ⟨149, 160, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1HiCapGap_od15_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1HiCapGap_pPos lm1HiCapGap_pNeg
      lm1HiCapGap_pPosCol lm1HiCapGap_pNegCol 32117 32120 69760 69792 64000 15
      40 1 16 1 lm1HiCapGap_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od15_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1HiCapGap_od16_0 :
    lm1HiCapGap_odBoxOk 16 ⟨34, 35, 2, 23, 10, 0, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od16_1 :
    lm1HiCapGap_odBoxOk 16 ⟨35, 36, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od16_2 :
    lm1HiCapGap_odBoxOk 16 ⟨36, 37, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od16_3 :
    lm1HiCapGap_odBoxOk 16 ⟨37, 39, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od16_4 :
    lm1HiCapGap_odBoxOk 16 ⟨39, 41, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od16_5 :
    lm1HiCapGap_odBoxOk 16 ⟨41, 43, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od16_6 :
    lm1HiCapGap_odBoxOk 16 ⟨43, 45, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od16_7 :
    lm1HiCapGap_odBoxOk 16 ⟨45, 49, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od16_8 :
    lm1HiCapGap_odBoxOk 16 ⟨49, 53, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od16_9 :
    lm1HiCapGap_odBoxOk 16 ⟨53, 57, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od16_10 :
    lm1HiCapGap_odBoxOk 16 ⟨57, 61, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od16_11 :
    lm1HiCapGap_odBoxOk 16 ⟨61, 69, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od16_12 :
    lm1HiCapGap_odBoxOk 16 ⟨69, 77, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od16_13 :
    lm1HiCapGap_odBoxOk 16 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1HiCapGap_od16_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1HiCapGap_pPos lm1HiCapGap_pNeg
      lm1HiCapGap_pPosCol lm1HiCapGap_pNegCol 32117 32120 69760 69792 64000 16
      40 1 17 1 lm1HiCapGap_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od16_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1HiCapGap_od17_0 :
    lm1HiCapGap_odBoxOk 17 ⟨36, 37, 2, 22, 7, 0, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od17_1 :
    lm1HiCapGap_odBoxOk 17 ⟨74, 75, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od17_2 :
    lm1HiCapGap_odBoxOk 17 ⟨75, 77, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od17_3 :
    lm1HiCapGap_odBoxOk 17 ⟨77, 79, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od17_4 :
    lm1HiCapGap_odBoxOk 17 ⟨79, 81, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od17_5 :
    lm1HiCapGap_odBoxOk 17 ⟨81, 85, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od17_6 :
    lm1HiCapGap_odBoxOk 17 ⟨85, 89, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od17_7 :
    lm1HiCapGap_odBoxOk 17 ⟨89, 97, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od17_8 :
    lm1HiCapGap_odBoxOk 17 ⟨97, 105, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od17_9 :
    lm1HiCapGap_odBoxOk 17 ⟨105, 113, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od17_10 :
    lm1HiCapGap_odBoxOk 17 ⟨113, 121, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od17_11 :
    lm1HiCapGap_odBoxOk 17 ⟨121, 137, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od17_12 :
    lm1HiCapGap_odBoxOk 17 ⟨137, 153, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od17_13 :
    lm1HiCapGap_odBoxOk 17 ⟨153, 160, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1HiCapGap_od17_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1HiCapGap_pPos lm1HiCapGap_pNeg
      lm1HiCapGap_pPosCol lm1HiCapGap_pNegCol 32117 32120 69760 69792 64000 17
      40 1 18 1 lm1HiCapGap_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od17_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1HiCapGap_od18_0 :
    lm1HiCapGap_odBoxOk 18 ⟨38, 39, 2, 21, 8, 0, true⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od18_1 :
    lm1HiCapGap_odBoxOk 18 ⟨39, 40, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od18_2 :
    lm1HiCapGap_odBoxOk 18 ⟨40, 41, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od18_3 :
    lm1HiCapGap_odBoxOk 18 ⟨41, 43, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od18_4 :
    lm1HiCapGap_odBoxOk 18 ⟨43, 45, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od18_5 :
    lm1HiCapGap_odBoxOk 18 ⟨45, 47, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od18_6 :
    lm1HiCapGap_odBoxOk 18 ⟨47, 49, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od18_7 :
    lm1HiCapGap_odBoxOk 18 ⟨49, 53, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od18_8 :
    lm1HiCapGap_odBoxOk 18 ⟨53, 57, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od18_9 :
    lm1HiCapGap_odBoxOk 18 ⟨57, 61, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od18_10 :
    lm1HiCapGap_odBoxOk 18 ⟨61, 65, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od18_11 :
    lm1HiCapGap_odBoxOk 18 ⟨65, 73, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1HiCapGap_od18_12 :
    lm1HiCapGap_odBoxOk 18 ⟨73, 80, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1HiCapGap_od18_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1HiCapGap_pPos lm1HiCapGap_pNeg
      lm1HiCapGap_pPosCol lm1HiCapGap_pNegCol 32117 32120 69760 69792 64000 18
      40 1 19 1 lm1HiCapGap_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1HiCapGap_od18_12 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
