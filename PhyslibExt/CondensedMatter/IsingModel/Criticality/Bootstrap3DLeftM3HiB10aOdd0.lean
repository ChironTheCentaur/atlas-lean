/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB10aCore

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5090, 0.5120] x [1.0250, 1.0562]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..4]` for `lm3HiB10a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB10a_od0_0 :
    lm3HiB10a_odBoxOk 0 ⟨24, 25, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od0_1 :
    lm3HiB10a_odBoxOk 0 ⟨25, 27, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od0_2 :
    lm3HiB10a_odBoxOk 0 ⟨27, 29, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od0_3 :
    lm3HiB10a_odBoxOk 0 ⟨29, 31, 8, 29, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od0_4 :
    lm3HiB10a_odBoxOk 0 ⟨31, 35, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od0_5 :
    lm3HiB10a_odBoxOk 0 ⟨35, 39, 8, 28, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od0_6 :
    lm3HiB10a_odBoxOk 0 ⟨39, 43, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od0_7 :
    lm3HiB10a_odBoxOk 0 ⟨43, 47, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od0_8 :
    lm3HiB10a_odBoxOk 0 ⟨47, 55, 8, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od0_9 :
    lm3HiB10a_odBoxOk 0 ⟨55, 63, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od0_10 :
    lm3HiB10a_odBoxOk 0 ⟨63, 71, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od0_11 :
    lm3HiB10a_odBoxOk 0 ⟨71, 79, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od0_12 :
    lm3HiB10a_odBoxOk 0 ⟨79, 87, 8, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od0_13 :
    lm3HiB10a_odBoxOk 0 ⟨87, 103, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od0_14 :
    lm3HiB10a_odBoxOk 0 ⟨103, 119, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od0_15 :
    lm3HiB10a_odBoxOk 0 ⟨119, 135, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od0_16 :
    lm3HiB10a_odBoxOk 0 ⟨135, 151, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od0_17 :
    lm3HiB10a_odBoxOk 0 ⟨151, 167, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od0_18 :
    lm3HiB10a_odBoxOk 0 ⟨167, 183, 8, 12, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od0_19 :
    lm3HiB10a_odBoxOk 0 ⟨183, 215, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od0_20 :
    lm3HiB10a_odBoxOk 0 ⟨215, 247, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od0_21 :
    lm3HiB10a_odBoxOk 0 ⟨247, 256, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB10a_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB10a_pPos lm3HiB10a_pNeg
      lm3HiB10a_pPosCol lm3HiB10a_pNegCol 2036 2048 4100 4225 4000 0
      32 1 3 1 lm3HiB10a_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od0_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB10a_od1_0 :
    lm3HiB10a_odBoxOk 1 ⟨16, 17, 8, 30, 7, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_1 :
    lm3HiB10a_odBoxOk 1 ⟨17, 18, 8, 30, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_2 :
    lm3HiB10a_odBoxOk 1 ⟨9, 10, 4, 30, 8, 4, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_3 :
    lm3HiB10a_odBoxOk 1 ⟨20, 21, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_4 :
    lm3HiB10a_odBoxOk 1 ⟨21, 22, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_5 :
    lm3HiB10a_odBoxOk 1 ⟨11, 12, 4, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_6 :
    lm3HiB10a_odBoxOk 1 ⟨12, 13, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_7 :
    lm3HiB10a_odBoxOk 1 ⟨13, 14, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_8 :
    lm3HiB10a_odBoxOk 1 ⟨14, 15, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_9 :
    lm3HiB10a_odBoxOk 1 ⟨15, 16, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_10 :
    lm3HiB10a_odBoxOk 1 ⟨16, 17, 4, 28, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_11 :
    lm3HiB10a_odBoxOk 1 ⟨17, 19, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_12 :
    lm3HiB10a_odBoxOk 1 ⟨19, 21, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_13 :
    lm3HiB10a_odBoxOk 1 ⟨21, 23, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_14 :
    lm3HiB10a_odBoxOk 1 ⟨23, 25, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_15 :
    lm3HiB10a_odBoxOk 1 ⟨25, 27, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_16 :
    lm3HiB10a_odBoxOk 1 ⟨27, 31, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_17 :
    lm3HiB10a_odBoxOk 1 ⟨31, 35, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_18 :
    lm3HiB10a_odBoxOk 1 ⟨35, 39, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_19 :
    lm3HiB10a_odBoxOk 1 ⟨39, 43, 4, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_20 :
    lm3HiB10a_odBoxOk 1 ⟨43, 47, 4, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_21 :
    lm3HiB10a_odBoxOk 1 ⟨47, 55, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_22 :
    lm3HiB10a_odBoxOk 1 ⟨55, 63, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_23 :
    lm3HiB10a_odBoxOk 1 ⟨63, 71, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_24 :
    lm3HiB10a_odBoxOk 1 ⟨71, 79, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_25 :
    lm3HiB10a_odBoxOk 1 ⟨79, 87, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_26 :
    lm3HiB10a_odBoxOk 1 ⟨87, 103, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_27 :
    lm3HiB10a_odBoxOk 1 ⟨103, 119, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od1_28 :
    lm3HiB10a_odBoxOk 1 ⟨119, 128, 4, 3, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB10a_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB10a_pPos lm3HiB10a_pNeg
      lm3HiB10a_pPosCol lm3HiB10a_pNegCol 2036 2048 4100 4225 4000 1
      32 1 2 1 lm3HiB10a_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od1_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB10a_od2_0 :
    lm3HiB10a_odBoxOk 2 ⟨24, 25, 8, 29, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od2_1 :
    lm3HiB10a_odBoxOk 2 ⟨25, 26, 8, 29, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od2_2 :
    lm3HiB10a_odBoxOk 2 ⟨26, 27, 8, 29, 11, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od2_3 :
    lm3HiB10a_odBoxOk 2 ⟨27, 28, 8, 29, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od2_4 :
    lm3HiB10a_odBoxOk 2 ⟨28, 29, 8, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od2_5 :
    lm3HiB10a_odBoxOk 2 ⟨29, 30, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od2_6 :
    lm3HiB10a_odBoxOk 2 ⟨15, 16, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od2_7 :
    lm3HiB10a_odBoxOk 2 ⟨16, 17, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od2_8 :
    lm3HiB10a_odBoxOk 2 ⟨17, 18, 4, 28, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od2_9 :
    lm3HiB10a_odBoxOk 2 ⟨9, 10, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od2_10 :
    lm3HiB10a_odBoxOk 2 ⟨10, 11, 2, 27, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od2_11 :
    lm3HiB10a_odBoxOk 2 ⟨11, 12, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od2_12 :
    lm3HiB10a_odBoxOk 2 ⟨12, 13, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od2_13 :
    lm3HiB10a_odBoxOk 2 ⟨13, 15, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od2_14 :
    lm3HiB10a_odBoxOk 2 ⟨15, 17, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od2_15 :
    lm3HiB10a_odBoxOk 2 ⟨17, 19, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od2_16 :
    lm3HiB10a_odBoxOk 2 ⟨19, 21, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od2_17 :
    lm3HiB10a_odBoxOk 2 ⟨21, 23, 2, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od2_18 :
    lm3HiB10a_odBoxOk 2 ⟨23, 27, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od2_19 :
    lm3HiB10a_odBoxOk 2 ⟨27, 31, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od2_20 :
    lm3HiB10a_odBoxOk 2 ⟨31, 35, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od2_21 :
    lm3HiB10a_odBoxOk 2 ⟨35, 39, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od2_22 :
    lm3HiB10a_odBoxOk 2 ⟨39, 43, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od2_23 :
    lm3HiB10a_odBoxOk 2 ⟨43, 51, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od2_24 :
    lm3HiB10a_odBoxOk 2 ⟨51, 59, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od2_25 :
    lm3HiB10a_odBoxOk 2 ⟨59, 64, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB10a_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB10a_pPos lm3HiB10a_pNeg
      lm3HiB10a_pPosCol lm3HiB10a_pNegCol 2036 2048 4100 4225 4000 2
      32 1 3 1 lm3HiB10a_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od2_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB10a_od3_0 :
    lm3HiB10a_odBoxOk 3 ⟨16, 17, 4, 28, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_1 :
    lm3HiB10a_odBoxOk 3 ⟨34, 35, 8, 28, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_2 :
    lm3HiB10a_odBoxOk 3 ⟨35, 36, 8, 28, 7, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_3 :
    lm3HiB10a_odBoxOk 3 ⟨72, 73, 16, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_4 :
    lm3HiB10a_odBoxOk 3 ⟨73, 74, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_5 :
    lm3HiB10a_odBoxOk 3 ⟨74, 75, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_6 :
    lm3HiB10a_odBoxOk 3 ⟨75, 76, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_7 :
    lm3HiB10a_odBoxOk 3 ⟨76, 77, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_8 :
    lm3HiB10a_odBoxOk 3 ⟨77, 79, 16, 28, 9, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_9 :
    lm3HiB10a_odBoxOk 3 ⟨79, 81, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_10 :
    lm3HiB10a_odBoxOk 3 ⟨81, 83, 16, 27, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_11 :
    lm3HiB10a_odBoxOk 3 ⟨83, 87, 16, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_12 :
    lm3HiB10a_odBoxOk 3 ⟨87, 91, 16, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_13 :
    lm3HiB10a_odBoxOk 3 ⟨91, 95, 16, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_14 :
    lm3HiB10a_odBoxOk 3 ⟨95, 103, 16, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_15 :
    lm3HiB10a_odBoxOk 3 ⟨103, 111, 16, 26, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_16 :
    lm3HiB10a_odBoxOk 3 ⟨111, 119, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_17 :
    lm3HiB10a_odBoxOk 3 ⟨119, 135, 16, 25, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_18 :
    lm3HiB10a_odBoxOk 3 ⟨135, 151, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_19 :
    lm3HiB10a_odBoxOk 3 ⟨151, 167, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_20 :
    lm3HiB10a_odBoxOk 3 ⟨167, 183, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_21 :
    lm3HiB10a_odBoxOk 3 ⟨183, 215, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_22 :
    lm3HiB10a_odBoxOk 3 ⟨215, 247, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_23 :
    lm3HiB10a_odBoxOk 3 ⟨247, 279, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_24 :
    lm3HiB10a_odBoxOk 3 ⟨279, 311, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_25 :
    lm3HiB10a_odBoxOk 3 ⟨311, 343, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_26 :
    lm3HiB10a_odBoxOk 3 ⟨343, 407, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_27 :
    lm3HiB10a_odBoxOk 3 ⟨407, 471, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od3_28 :
    lm3HiB10a_odBoxOk 3 ⟨471, 512, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB10a_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB10a_pPos lm3HiB10a_pNeg
      lm3HiB10a_pPosCol lm3HiB10a_pNegCol 2036 2048 4100 4225 4000 3
      32 1 4 1 lm3HiB10a_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od3_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB10a_od4_0 :
    lm3HiB10a_odBoxOk 4 ⟨20, 21, 4, 27, 8, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od4_1 :
    lm3HiB10a_odBoxOk 4 ⟨21, 22, 4, 27, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od4_2 :
    lm3HiB10a_odBoxOk 4 ⟨22, 23, 4, 27, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od4_3 :
    lm3HiB10a_odBoxOk 4 ⟨23, 24, 4, 27, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od4_4 :
    lm3HiB10a_odBoxOk 4 ⟨12, 13, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od4_5 :
    lm3HiB10a_odBoxOk 4 ⟨13, 14, 2, 26, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od4_6 :
    lm3HiB10a_odBoxOk 4 ⟨14, 15, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od4_7 :
    lm3HiB10a_odBoxOk 4 ⟨15, 16, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od4_8 :
    lm3HiB10a_odBoxOk 4 ⟨8, 9, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od4_9 :
    lm3HiB10a_odBoxOk 4 ⟨9, 10, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od4_10 :
    lm3HiB10a_odBoxOk 4 ⟨10, 11, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od4_11 :
    lm3HiB10a_odBoxOk 4 ⟨11, 12, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od4_12 :
    lm3HiB10a_odBoxOk 4 ⟨12, 14, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od4_13 :
    lm3HiB10a_odBoxOk 4 ⟨14, 16, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od4_14 :
    lm3HiB10a_odBoxOk 4 ⟨16, 18, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od4_15 :
    lm3HiB10a_odBoxOk 4 ⟨18, 20, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od4_16 :
    lm3HiB10a_odBoxOk 4 ⟨20, 22, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od4_17 :
    lm3HiB10a_odBoxOk 4 ⟨22, 26, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od4_18 :
    lm3HiB10a_odBoxOk 4 ⟨26, 30, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB10a_od4_19 :
    lm3HiB10a_odBoxOk 4 ⟨30, 32, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem lm3HiB10a_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB10a_pPos lm3HiB10a_pNeg
      lm3HiB10a_pPosCol lm3HiB10a_pNegCol 2036 2048 4100 4225 4000 4
      32 1 5 1 lm3HiB10a_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB10a_od4_19 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
