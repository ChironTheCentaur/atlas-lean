/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAT1baCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3LoAT1baEven

/-!
# Mixed Odd Continuum (Final) for `[0.5090, 0.5120] x [0.6625, 0.6813]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..10]` for `lm3LoAT1ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3LoAT1ba_od0_0 :
    lm3LoAT1ba_odBoxOk 0 ⟨12, 13, 4, 9, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od0_1 :
    lm3LoAT1ba_odBoxOk 0 ⟨13, 14, 4, 9, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od0_2 :
    lm3LoAT1ba_odBoxOk 0 ⟨7, 8, 2, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od0_3 :
    lm3LoAT1ba_odBoxOk 0 ⟨8, 9, 2, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od0_4 :
    lm3LoAT1ba_odBoxOk 0 ⟨18, 19, 4, 8, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od0_5 :
    lm3LoAT1ba_odBoxOk 0 ⟨19, 20, 4, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od0_6 :
    lm3LoAT1ba_odBoxOk 0 ⟨20, 21, 4, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od0_7 :
    lm3LoAT1ba_odBoxOk 0 ⟨21, 22, 4, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od0_8 :
    lm3LoAT1ba_odBoxOk 0 ⟨22, 23, 4, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od0_9 :
    lm3LoAT1ba_odBoxOk 0 ⟨23, 25, 4, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od0_10 :
    lm3LoAT1ba_odBoxOk 0 ⟨25, 27, 4, 6, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od0_11 :
    lm3LoAT1ba_odBoxOk 0 ⟨27, 29, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od0_12 :
    lm3LoAT1ba_odBoxOk 0 ⟨29, 31, 4, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od0_13 :
    lm3LoAT1ba_odBoxOk 0 ⟨31, 35, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od0_14 :
    lm3LoAT1ba_odBoxOk 0 ⟨35, 39, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od0_15 :
    lm3LoAT1ba_odBoxOk 0 ⟨39, 43, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od0_16 :
    lm3LoAT1ba_odBoxOk 0 ⟨43, 48, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1ba_pPos lm3LoAT1ba_pNeg
      lm3LoAT1ba_pPosCol lm3LoAT1ba_pNegCol 2036 2048 2650 2725 4000 0
      12 1 3 1 lm3LoAT1ba_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od0_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1ba_od1_0 :
    lm3LoAT1ba_odBoxOk 1 ⟨16, 17, 8, 10, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_1 :
    lm3LoAT1ba_odBoxOk 1 ⟨17, 18, 8, 10, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_2 :
    lm3LoAT1ba_odBoxOk 1 ⟨18, 19, 8, 10, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_3 :
    lm3LoAT1ba_odBoxOk 1 ⟨19, 20, 8, 10, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_4 :
    lm3LoAT1ba_odBoxOk 1 ⟨40, 41, 16, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_5 :
    lm3LoAT1ba_odBoxOk 1 ⟨41, 42, 16, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_6 :
    lm3LoAT1ba_odBoxOk 1 ⟨42, 43, 16, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_7 :
    lm3LoAT1ba_odBoxOk 1 ⟨43, 44, 16, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_8 :
    lm3LoAT1ba_odBoxOk 1 ⟨44, 45, 16, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_9 :
    lm3LoAT1ba_odBoxOk 1 ⟨45, 46, 16, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_10 :
    lm3LoAT1ba_odBoxOk 1 ⟨46, 47, 16, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_11 :
    lm3LoAT1ba_odBoxOk 1 ⟨47, 49, 16, 10, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_12 :
    lm3LoAT1ba_odBoxOk 1 ⟨49, 51, 16, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_13 :
    lm3LoAT1ba_odBoxOk 1 ⟨51, 53, 16, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_14 :
    lm3LoAT1ba_odBoxOk 1 ⟨53, 57, 16, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_15 :
    lm3LoAT1ba_odBoxOk 1 ⟨57, 61, 16, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_16 :
    lm3LoAT1ba_odBoxOk 1 ⟨61, 65, 16, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_17 :
    lm3LoAT1ba_odBoxOk 1 ⟨65, 69, 16, 8, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_18 :
    lm3LoAT1ba_odBoxOk 1 ⟨69, 77, 16, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_19 :
    lm3LoAT1ba_odBoxOk 1 ⟨77, 85, 16, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_20 :
    lm3LoAT1ba_odBoxOk 1 ⟨85, 93, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_21 :
    lm3LoAT1ba_odBoxOk 1 ⟨93, 101, 16, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_22 :
    lm3LoAT1ba_odBoxOk 1 ⟨101, 117, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_23 :
    lm3LoAT1ba_odBoxOk 1 ⟨117, 133, 16, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_24 :
    lm3LoAT1ba_odBoxOk 1 ⟨133, 149, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_25 :
    lm3LoAT1ba_odBoxOk 1 ⟨149, 181, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_26 :
    lm3LoAT1ba_odBoxOk 1 ⟨181, 192, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1ba_pPos lm3LoAT1ba_pNeg
      lm3LoAT1ba_pPosCol lm3LoAT1ba_pNegCol 2036 2048 2650 2725 4000 1
      12 1 2 1 lm3LoAT1ba_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od1_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1ba_od2_0 :
    lm3LoAT1ba_odBoxOk 2 ⟨96, 97, 32, 9, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od2_1 :
    lm3LoAT1ba_odBoxOk 2 ⟨194, 195, 64, 9, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od2_2 :
    lm3LoAT1ba_odBoxOk 2 ⟨195, 197, 64, 9, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od2_3 :
    lm3LoAT1ba_odBoxOk 2 ⟨197, 201, 64, 9, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od2_4 :
    lm3LoAT1ba_odBoxOk 2 ⟨201, 209, 64, 9, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od2_5 :
    lm3LoAT1ba_odBoxOk 2 ⟨209, 225, 64, 9, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od2_6 :
    lm3LoAT1ba_odBoxOk 2 ⟨225, 241, 64, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od2_7 :
    lm3LoAT1ba_odBoxOk 2 ⟨241, 257, 64, 9, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od2_8 :
    lm3LoAT1ba_odBoxOk 2 ⟨257, 289, 64, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od2_9 :
    lm3LoAT1ba_odBoxOk 2 ⟨289, 321, 64, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od2_10 :
    lm3LoAT1ba_odBoxOk 2 ⟨321, 353, 64, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od2_11 :
    lm3LoAT1ba_odBoxOk 2 ⟨353, 385, 64, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od2_12 :
    lm3LoAT1ba_odBoxOk 2 ⟨385, 417, 64, 6, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od2_13 :
    lm3LoAT1ba_odBoxOk 2 ⟨417, 449, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od2_14 :
    lm3LoAT1ba_odBoxOk 2 ⟨449, 481, 64, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od2_15 :
    lm3LoAT1ba_odBoxOk 2 ⟨481, 545, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od2_16 :
    lm3LoAT1ba_odBoxOk 2 ⟨545, 609, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od2_17 :
    lm3LoAT1ba_odBoxOk 2 ⟨609, 673, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od2_18 :
    lm3LoAT1ba_odBoxOk 2 ⟨673, 768, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1ba_pPos lm3LoAT1ba_pNeg
      lm3LoAT1ba_pPosCol lm3LoAT1ba_pNegCol 2036 2048 2650 2725 4000 2
      12 1 3 1 lm3LoAT1ba_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od2_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1ba_od3_0 :
    lm3LoAT1ba_odBoxOk 3 ⟨32, 33, 8, 8, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od3_1 :
    lm3LoAT1ba_odBoxOk 3 ⟨33, 34, 8, 8, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od3_2 :
    lm3LoAT1ba_odBoxOk 3 ⟨34, 35, 8, 8, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od3_3 :
    lm3LoAT1ba_odBoxOk 3 ⟨35, 37, 8, 8, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od3_4 :
    lm3LoAT1ba_odBoxOk 3 ⟨37, 39, 8, 8, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od3_5 :
    lm3LoAT1ba_odBoxOk 3 ⟨39, 43, 8, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od3_6 :
    lm3LoAT1ba_odBoxOk 3 ⟨43, 47, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od3_7 :
    lm3LoAT1ba_odBoxOk 3 ⟨47, 51, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od3_8 :
    lm3LoAT1ba_odBoxOk 3 ⟨51, 59, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od3_9 :
    lm3LoAT1ba_odBoxOk 3 ⟨59, 67, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od3_10 :
    lm3LoAT1ba_odBoxOk 3 ⟨67, 75, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od3_11 :
    lm3LoAT1ba_odBoxOk 3 ⟨75, 83, 8, 3, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od3_12 :
    lm3LoAT1ba_odBoxOk 3 ⟨83, 96, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1ba_pPos lm3LoAT1ba_pNeg
      lm3LoAT1ba_pPosCol lm3LoAT1ba_pNegCol 2036 2048 2650 2725 4000 3
      12 1 4 1 lm3LoAT1ba_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od3_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1ba_od4_0 :
    lm3LoAT1ba_odBoxOk 4 ⟨20, 21, 4, 7, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od4_1 :
    lm3LoAT1ba_odBoxOk 4 ⟨21, 22, 4, 7, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od4_2 :
    lm3LoAT1ba_odBoxOk 4 ⟨22, 23, 4, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od4_3 :
    lm3LoAT1ba_odBoxOk 4 ⟨23, 25, 4, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od4_4 :
    lm3LoAT1ba_odBoxOk 4 ⟨25, 27, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od4_5 :
    lm3LoAT1ba_odBoxOk 4 ⟨27, 29, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od4_6 :
    lm3LoAT1ba_odBoxOk 4 ⟨29, 33, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od4_7 :
    lm3LoAT1ba_odBoxOk 4 ⟨33, 37, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od4_8 :
    lm3LoAT1ba_odBoxOk 4 ⟨37, 41, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od4_9 :
    lm3LoAT1ba_odBoxOk 4 ⟨41, 48, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1ba_pPos lm3LoAT1ba_pNeg
      lm3LoAT1ba_pPosCol lm3LoAT1ba_pNegCol 2036 2048 2650 2725 4000 4
      12 1 5 1 lm3LoAT1ba_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od4_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1ba_od5_0 :
    lm3LoAT1ba_odBoxOk 5 ⟨12, 13, 2, 6, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od5_1 :
    lm3LoAT1ba_odBoxOk 5 ⟨13, 14, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od5_2 :
    lm3LoAT1ba_odBoxOk 5 ⟨14, 15, 2, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od5_3 :
    lm3LoAT1ba_odBoxOk 5 ⟨15, 17, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od5_4 :
    lm3LoAT1ba_odBoxOk 5 ⟨17, 19, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od5_5 :
    lm3LoAT1ba_odBoxOk 5 ⟨19, 21, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od5_6 :
    lm3LoAT1ba_odBoxOk 5 ⟨21, 24, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1ba_pPos lm3LoAT1ba_pNeg
      lm3LoAT1ba_pPosCol lm3LoAT1ba_pNegCol 2036 2048 2650 2725 4000 5
      12 1 6 1 lm3LoAT1ba_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od5_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1ba_od6_0 :
    lm3LoAT1ba_odBoxOk 6 ⟨14, 15, 2, 5, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od6_1 :
    lm3LoAT1ba_odBoxOk 6 ⟨15, 16, 2, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od6_2 :
    lm3LoAT1ba_odBoxOk 6 ⟨16, 17, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od6_3 :
    lm3LoAT1ba_odBoxOk 6 ⟨17, 19, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od6_4 :
    lm3LoAT1ba_odBoxOk 6 ⟨19, 21, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od6_5 :
    lm3LoAT1ba_odBoxOk 6 ⟨21, 24, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1ba_pPos lm3LoAT1ba_pNeg
      lm3LoAT1ba_pPosCol lm3LoAT1ba_pNegCol 2036 2048 2650 2725 4000 6
      12 1 7 1 lm3LoAT1ba_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od6_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1ba_od7_0 :
    lm3LoAT1ba_odBoxOk 7 ⟨16, 17, 2, 4, 3, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od7_1 :
    lm3LoAT1ba_odBoxOk 7 ⟨17, 18, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od7_2 :
    lm3LoAT1ba_odBoxOk 7 ⟨9, 10, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od7_3 :
    lm3LoAT1ba_odBoxOk 7 ⟨10, 11, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od7_4 :
    lm3LoAT1ba_odBoxOk 7 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1ba_pPos lm3LoAT1ba_pNeg
      lm3LoAT1ba_pPosCol lm3LoAT1ba_pNegCol 2036 2048 2650 2725 4000 7
      12 1 8 1 lm3LoAT1ba_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od7_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1ba_od8_0 :
    lm3LoAT1ba_odBoxOk 8 ⟨18, 19, 2, 3, 3, 3, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od8_1 :
    lm3LoAT1ba_odBoxOk 8 ⟨19, 20, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od8_2 :
    lm3LoAT1ba_odBoxOk 8 ⟨10, 11, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od8_3 :
    lm3LoAT1ba_odBoxOk 8 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1ba_pPos lm3LoAT1ba_pNeg
      lm3LoAT1ba_pPosCol lm3LoAT1ba_pNegCol 2036 2048 2650 2725 4000 8
      12 1 9 1 lm3LoAT1ba_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od8_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1ba_od9_0 :
    lm3LoAT1ba_odBoxOk 9 ⟨20, 21, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od9_1 :
    lm3LoAT1ba_odBoxOk 9 ⟨21, 22, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od9_2 :
    lm3LoAT1ba_odBoxOk 9 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1ba_pPos lm3LoAT1ba_pNeg
      lm3LoAT1ba_pPosCol lm3LoAT1ba_pNegCol 2036 2048 2650 2725 4000 9
      12 1 10 1 lm3LoAT1ba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od9_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1ba_od10_0 :
    lm3LoAT1ba_odBoxOk 10 ⟨22, 23, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od10_1 :
    lm3LoAT1ba_odBoxOk 10 ⟨23, 24, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3LoAT1ba_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3LoAT1ba_pPos lm3LoAT1ba_pNeg
      lm3LoAT1ba_pPosCol lm3LoAT1ba_pNegCol 2036 2048 2650 2725 4000 10
      12 1 11 1 lm3LoAT1ba_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3LoAT1ba_od10_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3LoAT1ba_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      lm3LoAT1ba_pPos lm3LoAT1ba_pNeg
      lm3LoAT1ba_pPosCol lm3LoAT1ba_pNegCol 2036 2048 2650 2725 4000
      12 1 lm3LoAT1ba_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm3LoAT1ba_od0_ok
  | 1 => exact lm3LoAT1ba_od1_ok
  | 2 => exact lm3LoAT1ba_od2_ok
  | 3 => exact lm3LoAT1ba_od3_ok
  | 4 => exact lm3LoAT1ba_od4_ok
  | 5 => exact lm3LoAT1ba_od5_ok
  | 6 => exact lm3LoAT1ba_od6_ok
  | 7 => exact lm3LoAT1ba_od7_ok
  | 8 => exact lm3LoAT1ba_od8_ok
  | 9 => exact lm3LoAT1ba_od9_ok
  | 10 => exact lm3LoAT1ba_od10_ok
  | _ + 11 => simp [lm3LoAT1ba_oddSpins] at hℓ

theorem lm3LoAT1ba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2036 : ℝ) / 4000 ≤ ds) (hs1 : ds ≤ (2048 : ℝ) / 4000)
    (he0 : (2650 : ℝ) / 4000 ≤ de) (he1 : de ≤ (2725 : ℝ) / 4000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  lm3LoAT1ba_excluded_of_cont lm3LoAT1ba_even_ok lm3LoAT1ba_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
