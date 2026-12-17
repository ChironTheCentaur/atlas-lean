/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13aaaCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5030, 0.5045] x [1.0450, 1.0562]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..6]` for `lm1Hi13aaa` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi13aaa_od0_0 :
    lm1Hi13aaa_odBoxOk 0 ⟨12, 13, 4, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od0_1 :
    lm1Hi13aaa_odBoxOk 0 ⟨13, 14, 4, 37, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od0_2 :
    lm1Hi13aaa_odBoxOk 0 ⟨14, 15, 4, 37, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od0_3 :
    lm1Hi13aaa_odBoxOk 0 ⟨15, 17, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od0_4 :
    lm1Hi13aaa_odBoxOk 0 ⟨17, 19, 4, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od0_5 :
    lm1Hi13aaa_odBoxOk 0 ⟨19, 21, 4, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od0_6 :
    lm1Hi13aaa_odBoxOk 0 ⟨21, 23, 4, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od0_7 :
    lm1Hi13aaa_odBoxOk 0 ⟨23, 25, 4, 35, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od0_8 :
    lm1Hi13aaa_odBoxOk 0 ⟨25, 29, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od0_9 :
    lm1Hi13aaa_odBoxOk 0 ⟨29, 33, 4, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od0_10 :
    lm1Hi13aaa_odBoxOk 0 ⟨33, 37, 4, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od0_11 :
    lm1Hi13aaa_odBoxOk 0 ⟨37, 41, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od0_12 :
    lm1Hi13aaa_odBoxOk 0 ⟨41, 45, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od0_13 :
    lm1Hi13aaa_odBoxOk 0 ⟨45, 49, 4, 29, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od0_14 :
    lm1Hi13aaa_odBoxOk 0 ⟨49, 57, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od0_15 :
    lm1Hi13aaa_odBoxOk 0 ⟨57, 65, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od0_16 :
    lm1Hi13aaa_odBoxOk 0 ⟨65, 73, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od0_17 :
    lm1Hi13aaa_odBoxOk 0 ⟨73, 81, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od0_18 :
    lm1Hi13aaa_odBoxOk 0 ⟨81, 89, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od0_19 :
    lm1Hi13aaa_odBoxOk 0 ⟨89, 97, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od0_20 :
    lm1Hi13aaa_odBoxOk 0 ⟨97, 113, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od0_21 :
    lm1Hi13aaa_odBoxOk 0 ⟨113, 129, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od0_22 :
    lm1Hi13aaa_odBoxOk 0 ⟨129, 145, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od0_23 :
    lm1Hi13aaa_odBoxOk 0 ⟨145, 160, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13aaa_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13aaa_pPos lm1Hi13aaa_pNeg
      lm1Hi13aaa_pPosCol lm1Hi13aaa_pNegCol 2012 2018 4180 4225 4000 0
      40 1 3 1 lm1Hi13aaa_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od0_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13aaa_od1_0 :
    lm1Hi13aaa_odBoxOk 1 ⟨16, 17, 8, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_1 :
    lm1Hi13aaa_odBoxOk 1 ⟨17, 18, 8, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_2 :
    lm1Hi13aaa_odBoxOk 1 ⟨18, 19, 8, 38, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_3 :
    lm1Hi13aaa_odBoxOk 1 ⟨19, 20, 8, 38, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_4 :
    lm1Hi13aaa_odBoxOk 1 ⟨20, 21, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_5 :
    lm1Hi13aaa_odBoxOk 1 ⟨21, 22, 8, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_6 :
    lm1Hi13aaa_odBoxOk 1 ⟨22, 23, 8, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_7 :
    lm1Hi13aaa_odBoxOk 1 ⟨23, 25, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_8 :
    lm1Hi13aaa_odBoxOk 1 ⟨25, 27, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_9 :
    lm1Hi13aaa_odBoxOk 1 ⟨27, 29, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_10 :
    lm1Hi13aaa_odBoxOk 1 ⟨29, 31, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_11 :
    lm1Hi13aaa_odBoxOk 1 ⟨31, 33, 8, 37, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_12 :
    lm1Hi13aaa_odBoxOk 1 ⟨33, 37, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_13 :
    lm1Hi13aaa_odBoxOk 1 ⟨37, 41, 8, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_14 :
    lm1Hi13aaa_odBoxOk 1 ⟨41, 45, 8, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_15 :
    lm1Hi13aaa_odBoxOk 1 ⟨45, 49, 8, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_16 :
    lm1Hi13aaa_odBoxOk 1 ⟨49, 57, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_17 :
    lm1Hi13aaa_odBoxOk 1 ⟨57, 65, 8, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_18 :
    lm1Hi13aaa_odBoxOk 1 ⟨65, 73, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_19 :
    lm1Hi13aaa_odBoxOk 1 ⟨73, 81, 8, 31, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_20 :
    lm1Hi13aaa_odBoxOk 1 ⟨81, 89, 8, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_21 :
    lm1Hi13aaa_odBoxOk 1 ⟨89, 105, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_22 :
    lm1Hi13aaa_odBoxOk 1 ⟨105, 121, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_23 :
    lm1Hi13aaa_odBoxOk 1 ⟨121, 137, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_24 :
    lm1Hi13aaa_odBoxOk 1 ⟨137, 153, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_25 :
    lm1Hi13aaa_odBoxOk 1 ⟨153, 169, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_26 :
    lm1Hi13aaa_odBoxOk 1 ⟨169, 201, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_27 :
    lm1Hi13aaa_odBoxOk 1 ⟨201, 233, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_28 :
    lm1Hi13aaa_odBoxOk 1 ⟨233, 265, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_29 :
    lm1Hi13aaa_odBoxOk 1 ⟨265, 297, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od1_30 :
    lm1Hi13aaa_odBoxOk 1 ⟨297, 320, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13aaa_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13aaa_pPos lm1Hi13aaa_pNeg
      lm1Hi13aaa_pPosCol lm1Hi13aaa_pNegCol 2012 2018 4180 4225 4000 1
      40 1 2 1 lm1Hi13aaa_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od1_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13aaa_od2_0 :
    lm1Hi13aaa_odBoxOk 2 ⟨24, 25, 8, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_1 :
    lm1Hi13aaa_odBoxOk 2 ⟨50, 51, 16, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_2 :
    lm1Hi13aaa_odBoxOk 2 ⟨51, 52, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_3 :
    lm1Hi13aaa_odBoxOk 2 ⟨52, 53, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_4 :
    lm1Hi13aaa_odBoxOk 2 ⟨53, 54, 16, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_5 :
    lm1Hi13aaa_odBoxOk 2 ⟨27, 28, 8, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_6 :
    lm1Hi13aaa_odBoxOk 2 ⟨28, 29, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_7 :
    lm1Hi13aaa_odBoxOk 2 ⟨29, 30, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_8 :
    lm1Hi13aaa_odBoxOk 2 ⟨15, 16, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_9 :
    lm1Hi13aaa_odBoxOk 2 ⟨16, 17, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_10 :
    lm1Hi13aaa_odBoxOk 2 ⟨17, 18, 4, 36, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_11 :
    lm1Hi13aaa_odBoxOk 2 ⟨9, 10, 2, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_12 :
    lm1Hi13aaa_odBoxOk 2 ⟨10, 11, 2, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_13 :
    lm1Hi13aaa_odBoxOk 2 ⟨11, 12, 2, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_14 :
    lm1Hi13aaa_odBoxOk 2 ⟨12, 13, 2, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_15 :
    lm1Hi13aaa_odBoxOk 2 ⟨13, 14, 2, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_16 :
    lm1Hi13aaa_odBoxOk 2 ⟨7, 8, 1, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_17 :
    lm1Hi13aaa_odBoxOk 2 ⟨8, 9, 1, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_18 :
    lm1Hi13aaa_odBoxOk 2 ⟨9, 10, 1, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_19 :
    lm1Hi13aaa_odBoxOk 2 ⟨10, 11, 1, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_20 :
    lm1Hi13aaa_odBoxOk 2 ⟨11, 12, 1, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_21 :
    lm1Hi13aaa_odBoxOk 2 ⟨12, 14, 1, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_22 :
    lm1Hi13aaa_odBoxOk 2 ⟨14, 16, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_23 :
    lm1Hi13aaa_odBoxOk 2 ⟨16, 18, 1, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_24 :
    lm1Hi13aaa_odBoxOk 2 ⟨18, 20, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_25 :
    lm1Hi13aaa_odBoxOk 2 ⟨20, 22, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_26 :
    lm1Hi13aaa_odBoxOk 2 ⟨22, 24, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_27 :
    lm1Hi13aaa_odBoxOk 2 ⟨24, 28, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_28 :
    lm1Hi13aaa_odBoxOk 2 ⟨28, 32, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_29 :
    lm1Hi13aaa_odBoxOk 2 ⟨32, 36, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od2_30 :
    lm1Hi13aaa_odBoxOk 2 ⟨36, 40, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13aaa_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13aaa_pPos lm1Hi13aaa_pNeg
      lm1Hi13aaa_pPosCol lm1Hi13aaa_pNegCol 2012 2018 4180 4225 4000 2
      40 1 3 1 lm1Hi13aaa_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od2_30 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13aaa_od3_0 :
    lm1Hi13aaa_odBoxOk 3 ⟨16, 17, 4, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od3_1 :
    lm1Hi13aaa_odBoxOk 3 ⟨17, 18, 4, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od3_2 :
    lm1Hi13aaa_odBoxOk 3 ⟨36, 37, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od3_3 :
    lm1Hi13aaa_odBoxOk 3 ⟨37, 38, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od3_4 :
    lm1Hi13aaa_odBoxOk 3 ⟨38, 39, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od3_5 :
    lm1Hi13aaa_odBoxOk 3 ⟨39, 41, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od3_6 :
    lm1Hi13aaa_odBoxOk 3 ⟨41, 43, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od3_7 :
    lm1Hi13aaa_odBoxOk 3 ⟨43, 45, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od3_8 :
    lm1Hi13aaa_odBoxOk 3 ⟨45, 49, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od3_9 :
    lm1Hi13aaa_odBoxOk 3 ⟨49, 53, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od3_10 :
    lm1Hi13aaa_odBoxOk 3 ⟨53, 57, 8, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od3_11 :
    lm1Hi13aaa_odBoxOk 3 ⟨57, 61, 8, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od3_12 :
    lm1Hi13aaa_odBoxOk 3 ⟨61, 69, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od3_13 :
    lm1Hi13aaa_odBoxOk 3 ⟨69, 77, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od3_14 :
    lm1Hi13aaa_odBoxOk 3 ⟨77, 85, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od3_15 :
    lm1Hi13aaa_odBoxOk 3 ⟨85, 93, 8, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od3_16 :
    lm1Hi13aaa_odBoxOk 3 ⟨93, 109, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od3_17 :
    lm1Hi13aaa_odBoxOk 3 ⟨109, 125, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od3_18 :
    lm1Hi13aaa_odBoxOk 3 ⟨125, 141, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od3_19 :
    lm1Hi13aaa_odBoxOk 3 ⟨141, 157, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od3_20 :
    lm1Hi13aaa_odBoxOk 3 ⟨157, 173, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od3_21 :
    lm1Hi13aaa_odBoxOk 3 ⟨173, 205, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od3_22 :
    lm1Hi13aaa_odBoxOk 3 ⟨205, 237, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od3_23 :
    lm1Hi13aaa_odBoxOk 3 ⟨237, 269, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od3_24 :
    lm1Hi13aaa_odBoxOk 3 ⟨269, 301, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od3_25 :
    lm1Hi13aaa_odBoxOk 3 ⟨301, 320, 8, 3, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13aaa_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13aaa_pPos lm1Hi13aaa_pNeg
      lm1Hi13aaa_pPosCol lm1Hi13aaa_pNegCol 2012 2018 4180 4225 4000 3
      40 1 4 1 lm1Hi13aaa_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od3_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13aaa_od4_0 :
    lm1Hi13aaa_odBoxOk 4 ⟨20, 21, 4, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od4_1 :
    lm1Hi13aaa_odBoxOk 4 ⟨21, 22, 4, 35, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od4_2 :
    lm1Hi13aaa_odBoxOk 4 ⟨22, 23, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od4_3 :
    lm1Hi13aaa_odBoxOk 4 ⟨23, 24, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od4_4 :
    lm1Hi13aaa_odBoxOk 4 ⟨12, 13, 2, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od4_5 :
    lm1Hi13aaa_odBoxOk 4 ⟨13, 14, 2, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od4_6 :
    lm1Hi13aaa_odBoxOk 4 ⟨14, 15, 2, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od4_7 :
    lm1Hi13aaa_odBoxOk 4 ⟨15, 16, 2, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od4_8 :
    lm1Hi13aaa_odBoxOk 4 ⟨8, 9, 1, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od4_9 :
    lm1Hi13aaa_odBoxOk 4 ⟨9, 10, 1, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od4_10 :
    lm1Hi13aaa_odBoxOk 4 ⟨10, 11, 1, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od4_11 :
    lm1Hi13aaa_odBoxOk 4 ⟨11, 12, 1, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od4_12 :
    lm1Hi13aaa_odBoxOk 4 ⟨12, 13, 1, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od4_13 :
    lm1Hi13aaa_odBoxOk 4 ⟨13, 15, 1, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od4_14 :
    lm1Hi13aaa_odBoxOk 4 ⟨15, 17, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od4_15 :
    lm1Hi13aaa_odBoxOk 4 ⟨17, 19, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od4_16 :
    lm1Hi13aaa_odBoxOk 4 ⟨19, 21, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od4_17 :
    lm1Hi13aaa_odBoxOk 4 ⟨21, 23, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od4_18 :
    lm1Hi13aaa_odBoxOk 4 ⟨23, 25, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od4_19 :
    lm1Hi13aaa_odBoxOk 4 ⟨25, 29, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od4_20 :
    lm1Hi13aaa_odBoxOk 4 ⟨29, 33, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od4_21 :
    lm1Hi13aaa_odBoxOk 4 ⟨33, 37, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od4_22 :
    lm1Hi13aaa_odBoxOk 4 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13aaa_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13aaa_pPos lm1Hi13aaa_pNeg
      lm1Hi13aaa_pPosCol lm1Hi13aaa_pNegCol 2012 2018 4180 4225 4000 4
      40 1 5 1 lm1Hi13aaa_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od4_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13aaa_od5_0 :
    lm1Hi13aaa_odBoxOk 5 ⟨24, 25, 4, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od5_1 :
    lm1Hi13aaa_odBoxOk 5 ⟨25, 26, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od5_2 :
    lm1Hi13aaa_odBoxOk 5 ⟨52, 53, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od5_3 :
    lm1Hi13aaa_odBoxOk 5 ⟨53, 54, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od5_4 :
    lm1Hi13aaa_odBoxOk 5 ⟨54, 55, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od5_5 :
    lm1Hi13aaa_odBoxOk 5 ⟨55, 56, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od5_6 :
    lm1Hi13aaa_odBoxOk 5 ⟨28, 29, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od5_7 :
    lm1Hi13aaa_odBoxOk 5 ⟨29, 30, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od5_8 :
    lm1Hi13aaa_odBoxOk 5 ⟨15, 16, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od5_9 :
    lm1Hi13aaa_odBoxOk 5 ⟨16, 17, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od5_10 :
    lm1Hi13aaa_odBoxOk 5 ⟨17, 18, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od5_11 :
    lm1Hi13aaa_odBoxOk 5 ⟨9, 10, 1, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od5_12 :
    lm1Hi13aaa_odBoxOk 5 ⟨10, 11, 1, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od5_13 :
    lm1Hi13aaa_odBoxOk 5 ⟨11, 12, 1, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od5_14 :
    lm1Hi13aaa_odBoxOk 5 ⟨12, 13, 1, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od5_15 :
    lm1Hi13aaa_odBoxOk 5 ⟨13, 15, 1, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od5_16 :
    lm1Hi13aaa_odBoxOk 5 ⟨15, 17, 1, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od5_17 :
    lm1Hi13aaa_odBoxOk 5 ⟨17, 19, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od5_18 :
    lm1Hi13aaa_odBoxOk 5 ⟨19, 21, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od5_19 :
    lm1Hi13aaa_odBoxOk 5 ⟨21, 23, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od5_20 :
    lm1Hi13aaa_odBoxOk 5 ⟨23, 27, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od5_21 :
    lm1Hi13aaa_odBoxOk 5 ⟨27, 31, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od5_22 :
    lm1Hi13aaa_odBoxOk 5 ⟨31, 35, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od5_23 :
    lm1Hi13aaa_odBoxOk 5 ⟨35, 39, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od5_24 :
    lm1Hi13aaa_odBoxOk 5 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13aaa_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13aaa_pPos lm1Hi13aaa_pNeg
      lm1Hi13aaa_pPosCol lm1Hi13aaa_pNegCol 2012 2018 4180 4225 4000 5
      40 1 6 1 lm1Hi13aaa_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od5_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13aaa_od6_0 :
    lm1Hi13aaa_odBoxOk 6 ⟨14, 15, 2, 33, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od6_1 :
    lm1Hi13aaa_odBoxOk 6 ⟨30, 31, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od6_2 :
    lm1Hi13aaa_odBoxOk 6 ⟨31, 33, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od6_3 :
    lm1Hi13aaa_odBoxOk 6 ⟨33, 35, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od6_4 :
    lm1Hi13aaa_odBoxOk 6 ⟨35, 37, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od6_5 :
    lm1Hi13aaa_odBoxOk 6 ⟨37, 39, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od6_6 :
    lm1Hi13aaa_odBoxOk 6 ⟨39, 43, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od6_7 :
    lm1Hi13aaa_odBoxOk 6 ⟨43, 47, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od6_8 :
    lm1Hi13aaa_odBoxOk 6 ⟨47, 51, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od6_9 :
    lm1Hi13aaa_odBoxOk 6 ⟨51, 55, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od6_10 :
    lm1Hi13aaa_odBoxOk 6 ⟨55, 59, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od6_11 :
    lm1Hi13aaa_odBoxOk 6 ⟨59, 67, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od6_12 :
    lm1Hi13aaa_odBoxOk 6 ⟨67, 75, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od6_13 :
    lm1Hi13aaa_odBoxOk 6 ⟨75, 83, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od6_14 :
    lm1Hi13aaa_odBoxOk 6 ⟨83, 91, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od6_15 :
    lm1Hi13aaa_odBoxOk 6 ⟨91, 99, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od6_16 :
    lm1Hi13aaa_odBoxOk 6 ⟨99, 115, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od6_17 :
    lm1Hi13aaa_odBoxOk 6 ⟨115, 131, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od6_18 :
    lm1Hi13aaa_odBoxOk 6 ⟨131, 147, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13aaa_od6_19 :
    lm1Hi13aaa_odBoxOk 6 ⟨147, 160, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi13aaa_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13aaa_pPos lm1Hi13aaa_pNeg
      lm1Hi13aaa_pPosCol lm1Hi13aaa_pNegCol 2012 2018 4180 4225 4000 6
      40 1 7 1 lm1Hi13aaa_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13aaa_od6_19 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
