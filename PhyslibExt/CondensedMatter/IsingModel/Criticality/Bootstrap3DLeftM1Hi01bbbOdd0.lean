/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi01bbbCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5000, 0.5030] x [0.99375, 1.0000]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..11]` for `lm1Hi01bbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi01bbb_od0_0 :
    lm1Hi01bbb_odBoxOk 0 ⟨12, 13, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od0_1 :
    lm1Hi01bbb_odBoxOk 0 ⟨13, 14, 4, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od0_2 :
    lm1Hi01bbb_odBoxOk 0 ⟨7, 8, 2, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od0_3 :
    lm1Hi01bbb_odBoxOk 0 ⟨8, 9, 2, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od0_4 :
    lm1Hi01bbb_odBoxOk 0 ⟨9, 10, 2, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od0_5 :
    lm1Hi01bbb_odBoxOk 0 ⟨10, 11, 2, 31, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od0_6 :
    lm1Hi01bbb_odBoxOk 0 ⟨11, 12, 2, 31, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od0_7 :
    lm1Hi01bbb_odBoxOk 0 ⟨6, 7, 1, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od0_8 :
    lm1Hi01bbb_odBoxOk 0 ⟨7, 8, 1, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od0_9 :
    lm1Hi01bbb_odBoxOk 0 ⟨8, 9, 1, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od0_10 :
    lm1Hi01bbb_odBoxOk 0 ⟨9, 10, 1, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od0_11 :
    lm1Hi01bbb_odBoxOk 0 ⟨10, 11, 1, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od0_12 :
    lm1Hi01bbb_odBoxOk 0 ⟨11, 12, 1, 25, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od0_13 :
    lm1Hi01bbb_odBoxOk 0 ⟨12, 14, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od0_14 :
    lm1Hi01bbb_odBoxOk 0 ⟨14, 16, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od0_15 :
    lm1Hi01bbb_odBoxOk 0 ⟨16, 18, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od0_16 :
    lm1Hi01bbb_odBoxOk 0 ⟨18, 20, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od0_17 :
    lm1Hi01bbb_odBoxOk 0 ⟨20, 22, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od0_18 :
    lm1Hi01bbb_odBoxOk 0 ⟨22, 24, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od0_19 :
    lm1Hi01bbb_odBoxOk 0 ⟨24, 28, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od0_20 :
    lm1Hi01bbb_odBoxOk 0 ⟨28, 32, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od0_21 :
    lm1Hi01bbb_odBoxOk 0 ⟨32, 36, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 0
      36 1 3 1 lm1Hi01bbb_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od0_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01bbb_od1_0 :
    lm1Hi01bbb_odBoxOk 1 ⟨16, 17, 8, 34, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_1 :
    lm1Hi01bbb_odBoxOk 1 ⟨17, 18, 8, 34, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_2 :
    lm1Hi01bbb_odBoxOk 1 ⟨9, 10, 4, 34, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_3 :
    lm1Hi01bbb_odBoxOk 1 ⟨20, 21, 8, 34, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_4 :
    lm1Hi01bbb_odBoxOk 1 ⟨21, 23, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_5 :
    lm1Hi01bbb_odBoxOk 1 ⟨23, 25, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_6 :
    lm1Hi01bbb_odBoxOk 1 ⟨25, 27, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_7 :
    lm1Hi01bbb_odBoxOk 1 ⟨27, 29, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_8 :
    lm1Hi01bbb_odBoxOk 1 ⟨29, 31, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_9 :
    lm1Hi01bbb_odBoxOk 1 ⟨31, 35, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_10 :
    lm1Hi01bbb_odBoxOk 1 ⟨35, 39, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_11 :
    lm1Hi01bbb_odBoxOk 1 ⟨39, 43, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_12 :
    lm1Hi01bbb_odBoxOk 1 ⟨43, 47, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_13 :
    lm1Hi01bbb_odBoxOk 1 ⟨47, 51, 8, 31, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_14 :
    lm1Hi01bbb_odBoxOk 1 ⟨51, 59, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_15 :
    lm1Hi01bbb_odBoxOk 1 ⟨59, 67, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_16 :
    lm1Hi01bbb_odBoxOk 1 ⟨67, 75, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_17 :
    lm1Hi01bbb_odBoxOk 1 ⟨75, 83, 8, 27, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_18 :
    lm1Hi01bbb_odBoxOk 1 ⟨83, 91, 8, 26, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_19 :
    lm1Hi01bbb_odBoxOk 1 ⟨91, 107, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_20 :
    lm1Hi01bbb_odBoxOk 1 ⟨107, 123, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_21 :
    lm1Hi01bbb_odBoxOk 1 ⟨123, 139, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_22 :
    lm1Hi01bbb_odBoxOk 1 ⟨139, 155, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_23 :
    lm1Hi01bbb_odBoxOk 1 ⟨155, 171, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_24 :
    lm1Hi01bbb_odBoxOk 1 ⟨171, 203, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_25 :
    lm1Hi01bbb_odBoxOk 1 ⟨203, 235, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_26 :
    lm1Hi01bbb_odBoxOk 1 ⟨235, 267, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od1_27 :
    lm1Hi01bbb_odBoxOk 1 ⟨267, 288, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 1
      36 1 2 1 lm1Hi01bbb_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od1_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01bbb_od2_0 :
    lm1Hi01bbb_odBoxOk 2 ⟨24, 25, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_1 :
    lm1Hi01bbb_odBoxOk 2 ⟨25, 26, 8, 33, 9, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_2 :
    lm1Hi01bbb_odBoxOk 2 ⟨26, 27, 8, 33, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_3 :
    lm1Hi01bbb_odBoxOk 2 ⟨27, 28, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_4 :
    lm1Hi01bbb_odBoxOk 2 ⟨28, 29, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_5 :
    lm1Hi01bbb_odBoxOk 2 ⟨29, 31, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_6 :
    lm1Hi01bbb_odBoxOk 2 ⟨31, 33, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_7 :
    lm1Hi01bbb_odBoxOk 2 ⟨33, 35, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_8 :
    lm1Hi01bbb_odBoxOk 2 ⟨35, 39, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_9 :
    lm1Hi01bbb_odBoxOk 2 ⟨39, 43, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_10 :
    lm1Hi01bbb_odBoxOk 2 ⟨43, 47, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_11 :
    lm1Hi01bbb_odBoxOk 2 ⟨47, 51, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_12 :
    lm1Hi01bbb_odBoxOk 2 ⟨51, 55, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_13 :
    lm1Hi01bbb_odBoxOk 2 ⟨55, 63, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_14 :
    lm1Hi01bbb_odBoxOk 2 ⟨63, 71, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_15 :
    lm1Hi01bbb_odBoxOk 2 ⟨71, 79, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_16 :
    lm1Hi01bbb_odBoxOk 2 ⟨79, 87, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_17 :
    lm1Hi01bbb_odBoxOk 2 ⟨87, 95, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_18 :
    lm1Hi01bbb_odBoxOk 2 ⟨95, 103, 8, 25, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_19 :
    lm1Hi01bbb_odBoxOk 2 ⟨103, 119, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_20 :
    lm1Hi01bbb_odBoxOk 2 ⟨119, 135, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_21 :
    lm1Hi01bbb_odBoxOk 2 ⟨135, 151, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_22 :
    lm1Hi01bbb_odBoxOk 2 ⟨151, 167, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_23 :
    lm1Hi01bbb_odBoxOk 2 ⟨167, 183, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_24 :
    lm1Hi01bbb_odBoxOk 2 ⟨183, 199, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_25 :
    lm1Hi01bbb_odBoxOk 2 ⟨199, 231, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_26 :
    lm1Hi01bbb_odBoxOk 2 ⟨231, 263, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od2_27 :
    lm1Hi01bbb_odBoxOk 2 ⟨263, 288, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 2
      36 1 3 1 lm1Hi01bbb_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od2_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01bbb_od3_0 :
    lm1Hi01bbb_odBoxOk 3 ⟨16, 17, 4, 32, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od3_1 :
    lm1Hi01bbb_odBoxOk 3 ⟨17, 18, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od3_2 :
    lm1Hi01bbb_odBoxOk 3 ⟨36, 37, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od3_3 :
    lm1Hi01bbb_odBoxOk 3 ⟨37, 38, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od3_4 :
    lm1Hi01bbb_odBoxOk 3 ⟨19, 20, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od3_5 :
    lm1Hi01bbb_odBoxOk 3 ⟨20, 21, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od3_6 :
    lm1Hi01bbb_odBoxOk 3 ⟨21, 22, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od3_7 :
    lm1Hi01bbb_odBoxOk 3 ⟨22, 23, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od3_8 :
    lm1Hi01bbb_odBoxOk 3 ⟨23, 25, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od3_9 :
    lm1Hi01bbb_odBoxOk 3 ⟨25, 27, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od3_10 :
    lm1Hi01bbb_odBoxOk 3 ⟨27, 29, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od3_11 :
    lm1Hi01bbb_odBoxOk 3 ⟨29, 33, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od3_12 :
    lm1Hi01bbb_odBoxOk 3 ⟨33, 37, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od3_13 :
    lm1Hi01bbb_odBoxOk 3 ⟨37, 41, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od3_14 :
    lm1Hi01bbb_odBoxOk 3 ⟨41, 45, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od3_15 :
    lm1Hi01bbb_odBoxOk 3 ⟨45, 53, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od3_16 :
    lm1Hi01bbb_odBoxOk 3 ⟨53, 61, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od3_17 :
    lm1Hi01bbb_odBoxOk 3 ⟨61, 69, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od3_18 :
    lm1Hi01bbb_odBoxOk 3 ⟨69, 77, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od3_19 :
    lm1Hi01bbb_odBoxOk 3 ⟨77, 85, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od3_20 :
    lm1Hi01bbb_odBoxOk 3 ⟨85, 101, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od3_21 :
    lm1Hi01bbb_odBoxOk 3 ⟨101, 117, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od3_22 :
    lm1Hi01bbb_odBoxOk 3 ⟨117, 133, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od3_23 :
    lm1Hi01bbb_odBoxOk 3 ⟨133, 144, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 3
      36 1 4 1 lm1Hi01bbb_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od3_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01bbb_od4_0 :
    lm1Hi01bbb_odBoxOk 4 ⟨20, 21, 4, 31, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od4_1 :
    lm1Hi01bbb_odBoxOk 4 ⟨21, 22, 4, 31, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od4_2 :
    lm1Hi01bbb_odBoxOk 4 ⟨22, 23, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od4_3 :
    lm1Hi01bbb_odBoxOk 4 ⟨23, 24, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od4_4 :
    lm1Hi01bbb_odBoxOk 4 ⟨12, 13, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od4_5 :
    lm1Hi01bbb_odBoxOk 4 ⟨13, 14, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od4_6 :
    lm1Hi01bbb_odBoxOk 4 ⟨14, 15, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od4_7 :
    lm1Hi01bbb_odBoxOk 4 ⟨15, 16, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od4_8 :
    lm1Hi01bbb_odBoxOk 4 ⟨8, 9, 1, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od4_9 :
    lm1Hi01bbb_odBoxOk 4 ⟨9, 10, 1, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od4_10 :
    lm1Hi01bbb_odBoxOk 4 ⟨10, 11, 1, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od4_11 :
    lm1Hi01bbb_odBoxOk 4 ⟨11, 12, 1, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od4_12 :
    lm1Hi01bbb_odBoxOk 4 ⟨12, 13, 1, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od4_13 :
    lm1Hi01bbb_odBoxOk 4 ⟨13, 15, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od4_14 :
    lm1Hi01bbb_odBoxOk 4 ⟨15, 17, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od4_15 :
    lm1Hi01bbb_odBoxOk 4 ⟨17, 19, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od4_16 :
    lm1Hi01bbb_odBoxOk 4 ⟨19, 21, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od4_17 :
    lm1Hi01bbb_odBoxOk 4 ⟨21, 23, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od4_18 :
    lm1Hi01bbb_odBoxOk 4 ⟨23, 25, 1, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od4_19 :
    lm1Hi01bbb_odBoxOk 4 ⟨25, 29, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od4_20 :
    lm1Hi01bbb_odBoxOk 4 ⟨29, 33, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od4_21 :
    lm1Hi01bbb_odBoxOk 4 ⟨33, 36, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 4
      36 1 5 1 lm1Hi01bbb_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od4_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01bbb_od5_0 :
    lm1Hi01bbb_odBoxOk 5 ⟨24, 25, 4, 30, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od5_1 :
    lm1Hi01bbb_odBoxOk 5 ⟨25, 26, 4, 30, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od5_2 :
    lm1Hi01bbb_odBoxOk 5 ⟨52, 53, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od5_3 :
    lm1Hi01bbb_odBoxOk 5 ⟨53, 54, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od5_4 :
    lm1Hi01bbb_odBoxOk 5 ⟨54, 55, 8, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od5_5 :
    lm1Hi01bbb_odBoxOk 5 ⟨55, 57, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od5_6 :
    lm1Hi01bbb_odBoxOk 5 ⟨57, 59, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od5_7 :
    lm1Hi01bbb_odBoxOk 5 ⟨59, 61, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od5_8 :
    lm1Hi01bbb_odBoxOk 5 ⟨61, 65, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od5_9 :
    lm1Hi01bbb_odBoxOk 5 ⟨65, 69, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od5_10 :
    lm1Hi01bbb_odBoxOk 5 ⟨69, 73, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od5_11 :
    lm1Hi01bbb_odBoxOk 5 ⟨73, 81, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od5_12 :
    lm1Hi01bbb_odBoxOk 5 ⟨81, 89, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od5_13 :
    lm1Hi01bbb_odBoxOk 5 ⟨89, 97, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od5_14 :
    lm1Hi01bbb_odBoxOk 5 ⟨97, 105, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od5_15 :
    lm1Hi01bbb_odBoxOk 5 ⟨105, 121, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od5_16 :
    lm1Hi01bbb_odBoxOk 5 ⟨121, 137, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od5_17 :
    lm1Hi01bbb_odBoxOk 5 ⟨137, 153, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od5_18 :
    lm1Hi01bbb_odBoxOk 5 ⟨153, 169, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od5_19 :
    lm1Hi01bbb_odBoxOk 5 ⟨169, 185, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od5_20 :
    lm1Hi01bbb_odBoxOk 5 ⟨185, 217, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od5_21 :
    lm1Hi01bbb_odBoxOk 5 ⟨217, 249, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od5_22 :
    lm1Hi01bbb_odBoxOk 5 ⟨249, 281, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od5_23 :
    lm1Hi01bbb_odBoxOk 5 ⟨281, 288, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 5
      36 1 6 1 lm1Hi01bbb_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od5_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01bbb_od6_0 :
    lm1Hi01bbb_odBoxOk 6 ⟨14, 15, 2, 29, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od6_1 :
    lm1Hi01bbb_odBoxOk 6 ⟨30, 31, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od6_2 :
    lm1Hi01bbb_odBoxOk 6 ⟨31, 33, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od6_3 :
    lm1Hi01bbb_odBoxOk 6 ⟨33, 35, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od6_4 :
    lm1Hi01bbb_odBoxOk 6 ⟨35, 37, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od6_5 :
    lm1Hi01bbb_odBoxOk 6 ⟨37, 39, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od6_6 :
    lm1Hi01bbb_odBoxOk 6 ⟨39, 43, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od6_7 :
    lm1Hi01bbb_odBoxOk 6 ⟨43, 47, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od6_8 :
    lm1Hi01bbb_odBoxOk 6 ⟨47, 51, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od6_9 :
    lm1Hi01bbb_odBoxOk 6 ⟨51, 55, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od6_10 :
    lm1Hi01bbb_odBoxOk 6 ⟨55, 59, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od6_11 :
    lm1Hi01bbb_odBoxOk 6 ⟨59, 67, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od6_12 :
    lm1Hi01bbb_odBoxOk 6 ⟨67, 75, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od6_13 :
    lm1Hi01bbb_odBoxOk 6 ⟨75, 83, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od6_14 :
    lm1Hi01bbb_odBoxOk 6 ⟨83, 91, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od6_15 :
    lm1Hi01bbb_odBoxOk 6 ⟨91, 99, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od6_16 :
    lm1Hi01bbb_odBoxOk 6 ⟨99, 115, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od6_17 :
    lm1Hi01bbb_odBoxOk 6 ⟨115, 131, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od6_18 :
    lm1Hi01bbb_odBoxOk 6 ⟨131, 144, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 6
      36 1 7 1 lm1Hi01bbb_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od6_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01bbb_od7_0 :
    lm1Hi01bbb_odBoxOk 7 ⟨32, 33, 4, 28, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od7_1 :
    lm1Hi01bbb_odBoxOk 7 ⟨33, 34, 4, 28, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od7_2 :
    lm1Hi01bbb_odBoxOk 7 ⟨68, 69, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od7_3 :
    lm1Hi01bbb_odBoxOk 7 ⟨69, 71, 8, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od7_4 :
    lm1Hi01bbb_odBoxOk 7 ⟨71, 73, 8, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od7_5 :
    lm1Hi01bbb_odBoxOk 7 ⟨73, 75, 8, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od7_6 :
    lm1Hi01bbb_odBoxOk 7 ⟨75, 79, 8, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od7_7 :
    lm1Hi01bbb_odBoxOk 7 ⟨79, 83, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od7_8 :
    lm1Hi01bbb_odBoxOk 7 ⟨83, 87, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od7_9 :
    lm1Hi01bbb_odBoxOk 7 ⟨87, 95, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od7_10 :
    lm1Hi01bbb_odBoxOk 7 ⟨95, 103, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od7_11 :
    lm1Hi01bbb_odBoxOk 7 ⟨103, 111, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od7_12 :
    lm1Hi01bbb_odBoxOk 7 ⟨111, 127, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od7_13 :
    lm1Hi01bbb_odBoxOk 7 ⟨127, 143, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od7_14 :
    lm1Hi01bbb_odBoxOk 7 ⟨143, 159, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od7_15 :
    lm1Hi01bbb_odBoxOk 7 ⟨159, 175, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od7_16 :
    lm1Hi01bbb_odBoxOk 7 ⟨175, 191, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od7_17 :
    lm1Hi01bbb_odBoxOk 7 ⟨191, 223, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od7_18 :
    lm1Hi01bbb_odBoxOk 7 ⟨223, 255, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od7_19 :
    lm1Hi01bbb_odBoxOk 7 ⟨255, 287, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od7_20 :
    lm1Hi01bbb_odBoxOk 7 ⟨287, 288, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 7
      36 1 8 1 lm1Hi01bbb_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od7_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01bbb_od8_0 :
    lm1Hi01bbb_odBoxOk 8 ⟨18, 19, 2, 27, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od8_1 :
    lm1Hi01bbb_odBoxOk 8 ⟨38, 39, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od8_2 :
    lm1Hi01bbb_odBoxOk 8 ⟨39, 41, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od8_3 :
    lm1Hi01bbb_odBoxOk 8 ⟨41, 43, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od8_4 :
    lm1Hi01bbb_odBoxOk 8 ⟨43, 45, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od8_5 :
    lm1Hi01bbb_odBoxOk 8 ⟨45, 49, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od8_6 :
    lm1Hi01bbb_odBoxOk 8 ⟨49, 53, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od8_7 :
    lm1Hi01bbb_odBoxOk 8 ⟨53, 57, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od8_8 :
    lm1Hi01bbb_odBoxOk 8 ⟨57, 61, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od8_9 :
    lm1Hi01bbb_odBoxOk 8 ⟨61, 65, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od8_10 :
    lm1Hi01bbb_odBoxOk 8 ⟨65, 73, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od8_11 :
    lm1Hi01bbb_odBoxOk 8 ⟨73, 81, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od8_12 :
    lm1Hi01bbb_odBoxOk 8 ⟨81, 89, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od8_13 :
    lm1Hi01bbb_odBoxOk 8 ⟨89, 97, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od8_14 :
    lm1Hi01bbb_odBoxOk 8 ⟨97, 105, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od8_15 :
    lm1Hi01bbb_odBoxOk 8 ⟨105, 121, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od8_16 :
    lm1Hi01bbb_odBoxOk 8 ⟨121, 137, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od8_17 :
    lm1Hi01bbb_odBoxOk 8 ⟨137, 144, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 8
      36 1 9 1 lm1Hi01bbb_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od8_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01bbb_od9_0 :
    lm1Hi01bbb_odBoxOk 9 ⟨40, 41, 4, 26, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od9_1 :
    lm1Hi01bbb_odBoxOk 9 ⟨41, 42, 4, 26, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od9_2 :
    lm1Hi01bbb_odBoxOk 9 ⟨42, 43, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od9_3 :
    lm1Hi01bbb_odBoxOk 9 ⟨43, 44, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od9_4 :
    lm1Hi01bbb_odBoxOk 9 ⟨44, 45, 4, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od9_5 :
    lm1Hi01bbb_odBoxOk 9 ⟨45, 47, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od9_6 :
    lm1Hi01bbb_odBoxOk 9 ⟨47, 49, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od9_7 :
    lm1Hi01bbb_odBoxOk 9 ⟨49, 53, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od9_8 :
    lm1Hi01bbb_odBoxOk 9 ⟨53, 57, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od9_9 :
    lm1Hi01bbb_odBoxOk 9 ⟨57, 61, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od9_10 :
    lm1Hi01bbb_odBoxOk 9 ⟨61, 69, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od9_11 :
    lm1Hi01bbb_odBoxOk 9 ⟨69, 77, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od9_12 :
    lm1Hi01bbb_odBoxOk 9 ⟨77, 85, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od9_13 :
    lm1Hi01bbb_odBoxOk 9 ⟨85, 93, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od9_14 :
    lm1Hi01bbb_odBoxOk 9 ⟨93, 101, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od9_15 :
    lm1Hi01bbb_odBoxOk 9 ⟨101, 117, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od9_16 :
    lm1Hi01bbb_odBoxOk 9 ⟨117, 133, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od9_17 :
    lm1Hi01bbb_odBoxOk 9 ⟨133, 144, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 9
      36 1 10 1 lm1Hi01bbb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od9_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01bbb_od10_0 :
    lm1Hi01bbb_odBoxOk 10 ⟨22, 23, 2, 25, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od10_1 :
    lm1Hi01bbb_odBoxOk 10 ⟨46, 47, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od10_2 :
    lm1Hi01bbb_odBoxOk 10 ⟨47, 49, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od10_3 :
    lm1Hi01bbb_odBoxOk 10 ⟨49, 51, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od10_4 :
    lm1Hi01bbb_odBoxOk 10 ⟨51, 55, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od10_5 :
    lm1Hi01bbb_odBoxOk 10 ⟨55, 59, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od10_6 :
    lm1Hi01bbb_odBoxOk 10 ⟨59, 63, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od10_7 :
    lm1Hi01bbb_odBoxOk 10 ⟨63, 67, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od10_8 :
    lm1Hi01bbb_odBoxOk 10 ⟨67, 71, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od10_9 :
    lm1Hi01bbb_odBoxOk 10 ⟨71, 79, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od10_10 :
    lm1Hi01bbb_odBoxOk 10 ⟨79, 87, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od10_11 :
    lm1Hi01bbb_odBoxOk 10 ⟨87, 95, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od10_12 :
    lm1Hi01bbb_odBoxOk 10 ⟨95, 103, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od10_13 :
    lm1Hi01bbb_odBoxOk 10 ⟨103, 111, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od10_14 :
    lm1Hi01bbb_odBoxOk 10 ⟨111, 127, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od10_15 :
    lm1Hi01bbb_odBoxOk 10 ⟨127, 143, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od10_16 :
    lm1Hi01bbb_odBoxOk 10 ⟨143, 144, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 10
      36 1 11 1 lm1Hi01bbb_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od10_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi01bbb_od11_0 :
    lm1Hi01bbb_odBoxOk 11 ⟨48, 49, 4, 24, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od11_1 :
    lm1Hi01bbb_odBoxOk 11 ⟨49, 50, 4, 24, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od11_2 :
    lm1Hi01bbb_odBoxOk 11 ⟨50, 51, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od11_3 :
    lm1Hi01bbb_odBoxOk 11 ⟨51, 52, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od11_4 :
    lm1Hi01bbb_odBoxOk 11 ⟨26, 27, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od11_5 :
    lm1Hi01bbb_odBoxOk 11 ⟨27, 28, 2, 23, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od11_6 :
    lm1Hi01bbb_odBoxOk 11 ⟨28, 29, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od11_7 :
    lm1Hi01bbb_odBoxOk 11 ⟨29, 31, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od11_8 :
    lm1Hi01bbb_odBoxOk 11 ⟨31, 33, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od11_9 :
    lm1Hi01bbb_odBoxOk 11 ⟨33, 35, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od11_10 :
    lm1Hi01bbb_odBoxOk 11 ⟨35, 39, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od11_11 :
    lm1Hi01bbb_odBoxOk 11 ⟨39, 43, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od11_12 :
    lm1Hi01bbb_odBoxOk 11 ⟨43, 47, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od11_13 :
    lm1Hi01bbb_odBoxOk 11 ⟨47, 51, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od11_14 :
    lm1Hi01bbb_odBoxOk 11 ⟨51, 59, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od11_15 :
    lm1Hi01bbb_odBoxOk 11 ⟨59, 67, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi01bbb_od11_16 :
    lm1Hi01bbb_odBoxOk 11 ⟨67, 72, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm1Hi01bbb_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi01bbb_pPos lm1Hi01bbb_pNeg
      lm1Hi01bbb_pPosCol lm1Hi01bbb_pNegCol 2000 2012 3975 4000 4000 11
      36 1 12 1 lm1Hi01bbb_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi01bbb_od11_16 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
