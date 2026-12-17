/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12aCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5145, 0.5170] x [1.0000, 1.0250]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..8]` for `lm6HiA12a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiA12a_od0_0 :
    lm6HiA12a_odBoxOk 0 ⟨24, 25, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od0_1 :
    lm6HiA12a_odBoxOk 0 ⟨25, 27, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od0_2 :
    lm6HiA12a_odBoxOk 0 ⟨27, 29, 8, 33, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od0_3 :
    lm6HiA12a_odBoxOk 0 ⟨29, 33, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od0_4 :
    lm6HiA12a_odBoxOk 0 ⟨33, 37, 8, 32, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od0_5 :
    lm6HiA12a_odBoxOk 0 ⟨37, 41, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od0_6 :
    lm6HiA12a_odBoxOk 0 ⟨41, 45, 8, 31, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od0_7 :
    lm6HiA12a_odBoxOk 0 ⟨45, 49, 8, 31, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od0_8 :
    lm6HiA12a_odBoxOk 0 ⟨49, 57, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od0_9 :
    lm6HiA12a_odBoxOk 0 ⟨57, 65, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od0_10 :
    lm6HiA12a_odBoxOk 0 ⟨65, 73, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od0_11 :
    lm6HiA12a_odBoxOk 0 ⟨73, 81, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od0_12 :
    lm6HiA12a_odBoxOk 0 ⟨81, 89, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od0_13 :
    lm6HiA12a_odBoxOk 0 ⟨89, 97, 8, 25, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od0_14 :
    lm6HiA12a_odBoxOk 0 ⟨97, 113, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od0_15 :
    lm6HiA12a_odBoxOk 0 ⟨113, 129, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od0_16 :
    lm6HiA12a_odBoxOk 0 ⟨129, 145, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od0_17 :
    lm6HiA12a_odBoxOk 0 ⟨145, 161, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od0_18 :
    lm6HiA12a_odBoxOk 0 ⟨161, 177, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od0_19 :
    lm6HiA12a_odBoxOk 0 ⟨177, 193, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od0_20 :
    lm6HiA12a_odBoxOk 0 ⟨193, 225, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od0_21 :
    lm6HiA12a_odBoxOk 0 ⟨225, 257, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od0_22 :
    lm6HiA12a_odBoxOk 0 ⟨257, 288, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12a_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12a_pPos lm6HiA12a_pNeg
      lm6HiA12a_pPosCol lm6HiA12a_pNegCol 1029 1034 2000 2050 2000 0
      36 1 3 1 lm6HiA12a_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od0_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12a_od1_0 :
    lm6HiA12a_odBoxOk 1 ⟨32, 33, 16, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_1 :
    lm6HiA12a_odBoxOk 1 ⟨33, 35, 16, 34, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_2 :
    lm6HiA12a_odBoxOk 1 ⟨35, 37, 16, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_3 :
    lm6HiA12a_odBoxOk 1 ⟨37, 39, 16, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_4 :
    lm6HiA12a_odBoxOk 1 ⟨39, 41, 16, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_5 :
    lm6HiA12a_odBoxOk 1 ⟨41, 43, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_6 :
    lm6HiA12a_odBoxOk 1 ⟨43, 45, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_7 :
    lm6HiA12a_odBoxOk 1 ⟨45, 47, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_8 :
    lm6HiA12a_odBoxOk 1 ⟨47, 49, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_9 :
    lm6HiA12a_odBoxOk 1 ⟨49, 53, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_10 :
    lm6HiA12a_odBoxOk 1 ⟨53, 57, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_11 :
    lm6HiA12a_odBoxOk 1 ⟨57, 61, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_12 :
    lm6HiA12a_odBoxOk 1 ⟨61, 65, 16, 33, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_13 :
    lm6HiA12a_odBoxOk 1 ⟨65, 73, 16, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_14 :
    lm6HiA12a_odBoxOk 1 ⟨73, 81, 16, 32, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_15 :
    lm6HiA12a_odBoxOk 1 ⟨81, 89, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_16 :
    lm6HiA12a_odBoxOk 1 ⟨89, 97, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_17 :
    lm6HiA12a_odBoxOk 1 ⟨97, 105, 16, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_18 :
    lm6HiA12a_odBoxOk 1 ⟨105, 121, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_19 :
    lm6HiA12a_odBoxOk 1 ⟨121, 137, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_20 :
    lm6HiA12a_odBoxOk 1 ⟨137, 153, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_21 :
    lm6HiA12a_odBoxOk 1 ⟨153, 169, 16, 27, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_22 :
    lm6HiA12a_odBoxOk 1 ⟨169, 185, 16, 26, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_23 :
    lm6HiA12a_odBoxOk 1 ⟨185, 217, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_24 :
    lm6HiA12a_odBoxOk 1 ⟨217, 249, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_25 :
    lm6HiA12a_odBoxOk 1 ⟨249, 281, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_26 :
    lm6HiA12a_odBoxOk 1 ⟨281, 313, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_27 :
    lm6HiA12a_odBoxOk 1 ⟨313, 345, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_28 :
    lm6HiA12a_odBoxOk 1 ⟨345, 409, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_29 :
    lm6HiA12a_odBoxOk 1 ⟨409, 473, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_30 :
    lm6HiA12a_odBoxOk 1 ⟨473, 537, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od1_31 :
    lm6HiA12a_odBoxOk 1 ⟨537, 576, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12a_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12a_pPos lm6HiA12a_pNeg
      lm6HiA12a_pPosCol lm6HiA12a_pNegCol 1029 1034 2000 2050 2000 1
      36 1 2 1 lm6HiA12a_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od1_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12a_od2_0 :
    lm6HiA12a_odBoxOk 2 ⟨24, 25, 8, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_1 :
    lm6HiA12a_odBoxOk 2 ⟨50, 51, 16, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_2 :
    lm6HiA12a_odBoxOk 2 ⟨51, 53, 16, 33, 11, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_3 :
    lm6HiA12a_odBoxOk 2 ⟨53, 55, 16, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_4 :
    lm6HiA12a_odBoxOk 2 ⟨55, 59, 16, 33, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_5 :
    lm6HiA12a_odBoxOk 2 ⟨59, 63, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_6 :
    lm6HiA12a_odBoxOk 2 ⟨63, 67, 16, 33, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_7 :
    lm6HiA12a_odBoxOk 2 ⟨67, 75, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_8 :
    lm6HiA12a_odBoxOk 2 ⟨75, 83, 16, 32, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_9 :
    lm6HiA12a_odBoxOk 2 ⟨83, 91, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_10 :
    lm6HiA12a_odBoxOk 2 ⟨91, 99, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_11 :
    lm6HiA12a_odBoxOk 2 ⟨99, 107, 16, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_12 :
    lm6HiA12a_odBoxOk 2 ⟨107, 123, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_13 :
    lm6HiA12a_odBoxOk 2 ⟨123, 139, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_14 :
    lm6HiA12a_odBoxOk 2 ⟨139, 155, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_15 :
    lm6HiA12a_odBoxOk 2 ⟨155, 171, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_16 :
    lm6HiA12a_odBoxOk 2 ⟨171, 187, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_17 :
    lm6HiA12a_odBoxOk 2 ⟨187, 219, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_18 :
    lm6HiA12a_odBoxOk 2 ⟨219, 251, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_19 :
    lm6HiA12a_odBoxOk 2 ⟨251, 283, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_20 :
    lm6HiA12a_odBoxOk 2 ⟨283, 315, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_21 :
    lm6HiA12a_odBoxOk 2 ⟨315, 347, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_22 :
    lm6HiA12a_odBoxOk 2 ⟨347, 379, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_23 :
    lm6HiA12a_odBoxOk 2 ⟨379, 443, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_24 :
    lm6HiA12a_odBoxOk 2 ⟨443, 507, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_25 :
    lm6HiA12a_odBoxOk 2 ⟨507, 571, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od2_26 :
    lm6HiA12a_odBoxOk 2 ⟨571, 576, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12a_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12a_pPos lm6HiA12a_pNeg
      lm6HiA12a_pPosCol lm6HiA12a_pNegCol 1029 1034 2000 2050 2000 2
      36 1 3 1 lm6HiA12a_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od2_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12a_od3_0 :
    lm6HiA12a_odBoxOk 3 ⟨16, 17, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od3_1 :
    lm6HiA12a_odBoxOk 3 ⟨17, 18, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od3_2 :
    lm6HiA12a_odBoxOk 3 ⟨36, 37, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od3_3 :
    lm6HiA12a_odBoxOk 3 ⟨37, 38, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od3_4 :
    lm6HiA12a_odBoxOk 3 ⟨19, 20, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od3_5 :
    lm6HiA12a_odBoxOk 3 ⟨20, 21, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od3_6 :
    lm6HiA12a_odBoxOk 3 ⟨21, 22, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od3_7 :
    lm6HiA12a_odBoxOk 3 ⟨11, 12, 2, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od3_8 :
    lm6HiA12a_odBoxOk 3 ⟨12, 13, 2, 30, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od3_9 :
    lm6HiA12a_odBoxOk 3 ⟨13, 14, 2, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od3_10 :
    lm6HiA12a_odBoxOk 3 ⟨14, 15, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od3_11 :
    lm6HiA12a_odBoxOk 3 ⟨15, 17, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od3_12 :
    lm6HiA12a_odBoxOk 3 ⟨17, 19, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od3_13 :
    lm6HiA12a_odBoxOk 3 ⟨19, 21, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od3_14 :
    lm6HiA12a_odBoxOk 3 ⟨21, 23, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od3_15 :
    lm6HiA12a_odBoxOk 3 ⟨23, 27, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od3_16 :
    lm6HiA12a_odBoxOk 3 ⟨27, 31, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od3_17 :
    lm6HiA12a_odBoxOk 3 ⟨31, 35, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od3_18 :
    lm6HiA12a_odBoxOk 3 ⟨35, 39, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od3_19 :
    lm6HiA12a_odBoxOk 3 ⟨39, 43, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od3_20 :
    lm6HiA12a_odBoxOk 3 ⟨43, 47, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od3_21 :
    lm6HiA12a_odBoxOk 3 ⟨47, 55, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od3_22 :
    lm6HiA12a_odBoxOk 3 ⟨55, 63, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od3_23 :
    lm6HiA12a_odBoxOk 3 ⟨63, 71, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od3_24 :
    lm6HiA12a_odBoxOk 3 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12a_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12a_pPos lm6HiA12a_pNeg
      lm6HiA12a_pPosCol lm6HiA12a_pNegCol 1029 1034 2000 2050 2000 3
      36 1 4 1 lm6HiA12a_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od3_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12a_od4_0 :
    lm6HiA12a_odBoxOk 4 ⟨10, 11, 2, 31, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od4_1 :
    lm6HiA12a_odBoxOk 4 ⟨22, 23, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od4_2 :
    lm6HiA12a_odBoxOk 4 ⟨23, 25, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od4_3 :
    lm6HiA12a_odBoxOk 4 ⟨25, 27, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od4_4 :
    lm6HiA12a_odBoxOk 4 ⟨27, 29, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od4_5 :
    lm6HiA12a_odBoxOk 4 ⟨29, 33, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od4_6 :
    lm6HiA12a_odBoxOk 4 ⟨33, 37, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od4_7 :
    lm6HiA12a_odBoxOk 4 ⟨37, 41, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od4_8 :
    lm6HiA12a_odBoxOk 4 ⟨41, 45, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od4_9 :
    lm6HiA12a_odBoxOk 4 ⟨45, 49, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od4_10 :
    lm6HiA12a_odBoxOk 4 ⟨49, 53, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od4_11 :
    lm6HiA12a_odBoxOk 4 ⟨53, 61, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od4_12 :
    lm6HiA12a_odBoxOk 4 ⟨61, 69, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od4_13 :
    lm6HiA12a_odBoxOk 4 ⟨69, 77, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od4_14 :
    lm6HiA12a_odBoxOk 4 ⟨77, 85, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od4_15 :
    lm6HiA12a_odBoxOk 4 ⟨85, 93, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od4_16 :
    lm6HiA12a_odBoxOk 4 ⟨93, 101, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od4_17 :
    lm6HiA12a_odBoxOk 4 ⟨101, 117, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od4_18 :
    lm6HiA12a_odBoxOk 4 ⟨117, 133, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od4_19 :
    lm6HiA12a_odBoxOk 4 ⟨133, 144, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12a_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12a_pPos lm6HiA12a_pNeg
      lm6HiA12a_pPosCol lm6HiA12a_pNegCol 1029 1034 2000 2050 2000 4
      36 1 5 1 lm6HiA12a_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od4_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12a_od5_0 :
    lm6HiA12a_odBoxOk 5 ⟨24, 25, 4, 30, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od5_1 :
    lm6HiA12a_odBoxOk 5 ⟨25, 26, 4, 30, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od5_2 :
    lm6HiA12a_odBoxOk 5 ⟨26, 27, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od5_3 :
    lm6HiA12a_odBoxOk 5 ⟨27, 28, 4, 30, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od5_4 :
    lm6HiA12a_odBoxOk 5 ⟨14, 15, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od5_5 :
    lm6HiA12a_odBoxOk 5 ⟨15, 16, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od5_6 :
    lm6HiA12a_odBoxOk 5 ⟨16, 17, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od5_7 :
    lm6HiA12a_odBoxOk 5 ⟨17, 19, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od5_8 :
    lm6HiA12a_odBoxOk 5 ⟨19, 21, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od5_9 :
    lm6HiA12a_odBoxOk 5 ⟨21, 23, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od5_10 :
    lm6HiA12a_odBoxOk 5 ⟨23, 25, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od5_11 :
    lm6HiA12a_odBoxOk 5 ⟨25, 29, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od5_12 :
    lm6HiA12a_odBoxOk 5 ⟨29, 33, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od5_13 :
    lm6HiA12a_odBoxOk 5 ⟨33, 37, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od5_14 :
    lm6HiA12a_odBoxOk 5 ⟨37, 41, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od5_15 :
    lm6HiA12a_odBoxOk 5 ⟨41, 45, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od5_16 :
    lm6HiA12a_odBoxOk 5 ⟨45, 53, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od5_17 :
    lm6HiA12a_odBoxOk 5 ⟨53, 61, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od5_18 :
    lm6HiA12a_odBoxOk 5 ⟨61, 69, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od5_19 :
    lm6HiA12a_odBoxOk 5 ⟨69, 72, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12a_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12a_pPos lm6HiA12a_pNeg
      lm6HiA12a_pPosCol lm6HiA12a_pNegCol 1029 1034 2000 2050 2000 5
      36 1 6 1 lm6HiA12a_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od5_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12a_od6_0 :
    lm6HiA12a_odBoxOk 6 ⟨14, 15, 2, 29, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od6_1 :
    lm6HiA12a_odBoxOk 6 ⟨15, 16, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od6_2 :
    lm6HiA12a_odBoxOk 6 ⟨16, 17, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od6_3 :
    lm6HiA12a_odBoxOk 6 ⟨17, 18, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od6_4 :
    lm6HiA12a_odBoxOk 6 ⟨9, 10, 1, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od6_5 :
    lm6HiA12a_odBoxOk 6 ⟨10, 11, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od6_6 :
    lm6HiA12a_odBoxOk 6 ⟨11, 12, 1, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od6_7 :
    lm6HiA12a_odBoxOk 6 ⟨12, 13, 1, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od6_8 :
    lm6HiA12a_odBoxOk 6 ⟨13, 14, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od6_9 :
    lm6HiA12a_odBoxOk 6 ⟨14, 16, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od6_10 :
    lm6HiA12a_odBoxOk 6 ⟨16, 18, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od6_11 :
    lm6HiA12a_odBoxOk 6 ⟨18, 20, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od6_12 :
    lm6HiA12a_odBoxOk 6 ⟨20, 22, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od6_13 :
    lm6HiA12a_odBoxOk 6 ⟨22, 24, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od6_14 :
    lm6HiA12a_odBoxOk 6 ⟨24, 28, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od6_15 :
    lm6HiA12a_odBoxOk 6 ⟨28, 32, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od6_16 :
    lm6HiA12a_odBoxOk 6 ⟨32, 36, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12a_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12a_pPos lm6HiA12a_pNeg
      lm6HiA12a_pPosCol lm6HiA12a_pNegCol 1029 1034 2000 2050 2000 6
      36 1 7 1 lm6HiA12a_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od6_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12a_od7_0 :
    lm6HiA12a_odBoxOk 7 ⟨32, 33, 4, 28, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od7_1 :
    lm6HiA12a_odBoxOk 7 ⟨33, 35, 4, 28, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od7_2 :
    lm6HiA12a_odBoxOk 7 ⟨35, 37, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od7_3 :
    lm6HiA12a_odBoxOk 7 ⟨37, 39, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od7_4 :
    lm6HiA12a_odBoxOk 7 ⟨39, 41, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od7_5 :
    lm6HiA12a_odBoxOk 7 ⟨41, 45, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od7_6 :
    lm6HiA12a_odBoxOk 7 ⟨45, 49, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od7_7 :
    lm6HiA12a_odBoxOk 7 ⟨49, 53, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od7_8 :
    lm6HiA12a_odBoxOk 7 ⟨53, 57, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od7_9 :
    lm6HiA12a_odBoxOk 7 ⟨57, 65, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od7_10 :
    lm6HiA12a_odBoxOk 7 ⟨65, 73, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od7_11 :
    lm6HiA12a_odBoxOk 7 ⟨73, 81, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od7_12 :
    lm6HiA12a_odBoxOk 7 ⟨81, 89, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od7_13 :
    lm6HiA12a_odBoxOk 7 ⟨89, 97, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od7_14 :
    lm6HiA12a_odBoxOk 7 ⟨97, 113, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od7_15 :
    lm6HiA12a_odBoxOk 7 ⟨113, 129, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od7_16 :
    lm6HiA12a_odBoxOk 7 ⟨129, 144, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12a_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12a_pPos lm6HiA12a_pNeg
      lm6HiA12a_pPosCol lm6HiA12a_pNegCol 1029 1034 2000 2050 2000 7
      36 1 8 1 lm6HiA12a_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od7_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12a_od8_0 :
    lm6HiA12a_odBoxOk 8 ⟨18, 19, 2, 27, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od8_1 :
    lm6HiA12a_odBoxOk 8 ⟨19, 20, 2, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od8_2 :
    lm6HiA12a_odBoxOk 8 ⟨20, 21, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od8_3 :
    lm6HiA12a_odBoxOk 8 ⟨21, 23, 2, 26, 12, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od8_4 :
    lm6HiA12a_odBoxOk 8 ⟨23, 25, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od8_5 :
    lm6HiA12a_odBoxOk 8 ⟨25, 27, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od8_6 :
    lm6HiA12a_odBoxOk 8 ⟨27, 29, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od8_7 :
    lm6HiA12a_odBoxOk 8 ⟨29, 31, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od8_8 :
    lm6HiA12a_odBoxOk 8 ⟨31, 35, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od8_9 :
    lm6HiA12a_odBoxOk 8 ⟨35, 39, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od8_10 :
    lm6HiA12a_odBoxOk 8 ⟨39, 43, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od8_11 :
    lm6HiA12a_odBoxOk 8 ⟨43, 47, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od8_12 :
    lm6HiA12a_odBoxOk 8 ⟨47, 51, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od8_13 :
    lm6HiA12a_odBoxOk 8 ⟨51, 59, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od8_14 :
    lm6HiA12a_odBoxOk 8 ⟨59, 67, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12a_od8_15 :
    lm6HiA12a_odBoxOk 8 ⟨67, 72, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm6HiA12a_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12a_pPos lm6HiA12a_pNeg
      lm6HiA12a_pPosCol lm6HiA12a_pNegCol 1029 1034 2000 2050 2000 8
      36 1 9 1 lm6HiA12a_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12a_od8_15 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
