/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb0Core

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5170, 0.5184] x [1.125000, 1.162500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..4]` for `botB2bb0` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2bb0_od0_0 :
    botB2bb0_odBoxOk 0 ⟨24, 25, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od0_1 :
    botB2bb0_odBoxOk 0 ⟨25, 27, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od0_2 :
    botB2bb0_odBoxOk 0 ⟨27, 29, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od0_3 :
    botB2bb0_odBoxOk 0 ⟨29, 31, 8, 33, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od0_4 :
    botB2bb0_odBoxOk 0 ⟨31, 35, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od0_5 :
    botB2bb0_odBoxOk 0 ⟨35, 39, 8, 32, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od0_6 :
    botB2bb0_odBoxOk 0 ⟨39, 43, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od0_7 :
    botB2bb0_odBoxOk 0 ⟨43, 47, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od0_8 :
    botB2bb0_odBoxOk 0 ⟨47, 55, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od0_9 :
    botB2bb0_odBoxOk 0 ⟨55, 63, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od0_10 :
    botB2bb0_odBoxOk 0 ⟨63, 71, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od0_11 :
    botB2bb0_odBoxOk 0 ⟨71, 79, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od0_12 :
    botB2bb0_odBoxOk 0 ⟨79, 87, 8, 27, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od0_13 :
    botB2bb0_odBoxOk 0 ⟨87, 103, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od0_14 :
    botB2bb0_odBoxOk 0 ⟨103, 119, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od0_15 :
    botB2bb0_odBoxOk 0 ⟨119, 135, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od0_16 :
    botB2bb0_odBoxOk 0 ⟨135, 151, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od0_17 :
    botB2bb0_odBoxOk 0 ⟨151, 167, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od0_18 :
    botB2bb0_odBoxOk 0 ⟨167, 183, 8, 16, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od0_19 :
    botB2bb0_odBoxOk 0 ⟨183, 215, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od0_20 :
    botB2bb0_odBoxOk 0 ⟨215, 247, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od0_21 :
    botB2bb0_odBoxOk 0 ⟨247, 279, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od0_22 :
    botB2bb0_odBoxOk 0 ⟨279, 288, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb0_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_pPos botB2bb0_pNeg
      botB2bb0_pPosCol botB2bb0_pNegCol 5170 5184 11250 11625 10000 0
      36 1 3 1 botB2bb0_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od0_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb0_od1_0 :
    botB2bb0_odBoxOk 1 ⟨16, 17, 8, 34, 9, 4, true⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_1 :
    botB2bb0_odBoxOk 1 ⟨17, 18, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_2 :
    botB2bb0_odBoxOk 1 ⟨18, 19, 8, 34, 6, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_3 :
    botB2bb0_odBoxOk 1 ⟨19, 21, 8, 34, 9, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_4 :
    botB2bb0_odBoxOk 1 ⟨21, 22, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_5 :
    botB2bb0_odBoxOk 1 ⟨11, 12, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_6 :
    botB2bb0_odBoxOk 1 ⟨12, 13, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_7 :
    botB2bb0_odBoxOk 1 ⟨13, 14, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_8 :
    botB2bb0_odBoxOk 1 ⟨14, 15, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_9 :
    botB2bb0_odBoxOk 1 ⟨15, 16, 4, 33, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_10 :
    botB2bb0_odBoxOk 1 ⟨16, 17, 4, 32, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_11 :
    botB2bb0_odBoxOk 1 ⟨17, 19, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_12 :
    botB2bb0_odBoxOk 1 ⟨19, 21, 4, 32, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_13 :
    botB2bb0_odBoxOk 1 ⟨21, 23, 4, 31, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_14 :
    botB2bb0_odBoxOk 1 ⟨23, 25, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_15 :
    botB2bb0_odBoxOk 1 ⟨25, 29, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_16 :
    botB2bb0_odBoxOk 1 ⟨29, 33, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_17 :
    botB2bb0_odBoxOk 1 ⟨33, 37, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_18 :
    botB2bb0_odBoxOk 1 ⟨37, 41, 4, 27, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_19 :
    botB2bb0_odBoxOk 1 ⟨41, 45, 4, 26, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_20 :
    botB2bb0_odBoxOk 1 ⟨45, 53, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_21 :
    botB2bb0_odBoxOk 1 ⟨53, 61, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_22 :
    botB2bb0_odBoxOk 1 ⟨61, 69, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_23 :
    botB2bb0_odBoxOk 1 ⟨69, 77, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_24 :
    botB2bb0_odBoxOk 1 ⟨77, 85, 4, 17, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_25 :
    botB2bb0_odBoxOk 1 ⟨85, 101, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_26 :
    botB2bb0_odBoxOk 1 ⟨101, 117, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_27 :
    botB2bb0_odBoxOk 1 ⟨117, 133, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od1_28 :
    botB2bb0_odBoxOk 1 ⟨133, 144, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb0_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_pPos botB2bb0_pNeg
      botB2bb0_pPosCol botB2bb0_pNegCol 5170 5184 11250 11625 10000 1
      36 1 2 1 botB2bb0_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od1_28 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb0_od2_0 :
    botB2bb0_odBoxOk 2 ⟨24, 25, 8, 33, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_1 :
    botB2bb0_odBoxOk 2 ⟨25, 26, 8, 33, 8, 4, true⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_2 :
    botB2bb0_odBoxOk 2 ⟨52, 53, 16, 33, 10, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_3 :
    botB2bb0_odBoxOk 2 ⟨53, 54, 16, 33, 10, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_4 :
    botB2bb0_odBoxOk 2 ⟨27, 28, 8, 33, 10, 4, true⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_5 :
    botB2bb0_odBoxOk 2 ⟨28, 29, 8, 33, 10, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_6 :
    botB2bb0_odBoxOk 2 ⟨29, 30, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_7 :
    botB2bb0_odBoxOk 2 ⟨15, 16, 4, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_8 :
    botB2bb0_odBoxOk 2 ⟨16, 17, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_9 :
    botB2bb0_odBoxOk 2 ⟨17, 18, 4, 32, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_10 :
    botB2bb0_odBoxOk 2 ⟨9, 10, 2, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_11 :
    botB2bb0_odBoxOk 2 ⟨10, 11, 2, 31, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_12 :
    botB2bb0_odBoxOk 2 ⟨11, 12, 2, 31, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_13 :
    botB2bb0_odBoxOk 2 ⟨12, 13, 2, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_14 :
    botB2bb0_odBoxOk 2 ⟨13, 15, 2, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_15 :
    botB2bb0_odBoxOk 2 ⟨15, 17, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_16 :
    botB2bb0_odBoxOk 2 ⟨17, 19, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_17 :
    botB2bb0_odBoxOk 2 ⟨19, 21, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_18 :
    botB2bb0_odBoxOk 2 ⟨21, 23, 2, 26, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_19 :
    botB2bb0_odBoxOk 2 ⟨23, 27, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_20 :
    botB2bb0_odBoxOk 2 ⟨27, 31, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_21 :
    botB2bb0_odBoxOk 2 ⟨31, 35, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_22 :
    botB2bb0_odBoxOk 2 ⟨35, 39, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_23 :
    botB2bb0_odBoxOk 2 ⟨39, 43, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_24 :
    botB2bb0_odBoxOk 2 ⟨43, 51, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_25 :
    botB2bb0_odBoxOk 2 ⟨51, 59, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_26 :
    botB2bb0_odBoxOk 2 ⟨59, 67, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od2_27 :
    botB2bb0_odBoxOk 2 ⟨67, 72, 2, 3, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb0_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_pPos botB2bb0_pNeg
      botB2bb0_pPosCol botB2bb0_pNegCol 5170 5184 11250 11625 10000 2
      36 1 3 1 botB2bb0_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od2_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb0_od3_0 :
    botB2bb0_odBoxOk 3 ⟨16, 17, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb0_od3_1 :
    botB2bb0_odBoxOk 3 ⟨17, 18, 4, 32, 8, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb0_od3_2 :
    botB2bb0_odBoxOk 3 ⟨36, 37, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od3_3 :
    botB2bb0_odBoxOk 3 ⟨37, 38, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od3_4 :
    botB2bb0_odBoxOk 3 ⟨38, 39, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od3_5 :
    botB2bb0_odBoxOk 3 ⟨39, 40, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od3_6 :
    botB2bb0_odBoxOk 3 ⟨40, 41, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od3_7 :
    botB2bb0_odBoxOk 3 ⟨41, 43, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od3_8 :
    botB2bb0_odBoxOk 3 ⟨43, 45, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od3_9 :
    botB2bb0_odBoxOk 3 ⟨45, 47, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od3_10 :
    botB2bb0_odBoxOk 3 ⟨47, 51, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od3_11 :
    botB2bb0_odBoxOk 3 ⟨51, 55, 8, 30, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od3_12 :
    botB2bb0_odBoxOk 3 ⟨55, 59, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od3_13 :
    botB2bb0_odBoxOk 3 ⟨59, 67, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od3_14 :
    botB2bb0_odBoxOk 3 ⟨67, 75, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od3_15 :
    botB2bb0_odBoxOk 3 ⟨75, 83, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od3_16 :
    botB2bb0_odBoxOk 3 ⟨83, 91, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od3_17 :
    botB2bb0_odBoxOk 3 ⟨91, 107, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od3_18 :
    botB2bb0_odBoxOk 3 ⟨107, 123, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od3_19 :
    botB2bb0_odBoxOk 3 ⟨123, 139, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od3_20 :
    botB2bb0_odBoxOk 3 ⟨139, 155, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od3_21 :
    botB2bb0_odBoxOk 3 ⟨155, 171, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od3_22 :
    botB2bb0_odBoxOk 3 ⟨171, 203, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od3_23 :
    botB2bb0_odBoxOk 3 ⟨203, 235, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od3_24 :
    botB2bb0_odBoxOk 3 ⟨235, 267, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od3_25 :
    botB2bb0_odBoxOk 3 ⟨267, 288, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb0_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_pPos botB2bb0_pNeg
      botB2bb0_pPosCol botB2bb0_pNegCol 5170 5184 11250 11625 10000 3
      36 1 4 1 botB2bb0_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od3_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb0_od4_0 :
    botB2bb0_odBoxOk 4 ⟨20, 21, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb0_od4_1 :
    botB2bb0_odBoxOk 4 ⟨21, 22, 4, 31, 5, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb0_od4_2 :
    botB2bb0_odBoxOk 4 ⟨22, 23, 4, 31, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od4_3 :
    botB2bb0_odBoxOk 4 ⟨23, 24, 4, 31, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od4_4 :
    botB2bb0_odBoxOk 4 ⟨12, 13, 2, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od4_5 :
    botB2bb0_odBoxOk 4 ⟨13, 14, 2, 30, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od4_6 :
    botB2bb0_odBoxOk 4 ⟨14, 15, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od4_7 :
    botB2bb0_odBoxOk 4 ⟨15, 16, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od4_8 :
    botB2bb0_odBoxOk 4 ⟨8, 9, 1, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od4_9 :
    botB2bb0_odBoxOk 4 ⟨9, 10, 1, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od4_10 :
    botB2bb0_odBoxOk 4 ⟨10, 11, 1, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od4_11 :
    botB2bb0_odBoxOk 4 ⟨11, 12, 1, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od4_12 :
    botB2bb0_odBoxOk 4 ⟨12, 14, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od4_13 :
    botB2bb0_odBoxOk 4 ⟨14, 16, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od4_14 :
    botB2bb0_odBoxOk 4 ⟨16, 18, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od4_15 :
    botB2bb0_odBoxOk 4 ⟨18, 20, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od4_16 :
    botB2bb0_odBoxOk 4 ⟨20, 22, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od4_17 :
    botB2bb0_odBoxOk 4 ⟨22, 26, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od4_18 :
    botB2bb0_odBoxOk 4 ⟨26, 30, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od4_19 :
    botB2bb0_odBoxOk 4 ⟨30, 34, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb0_od4_20 :
    botB2bb0_odBoxOk 4 ⟨34, 36, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2bb0_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb0_pPos botB2bb0_pNeg
      botB2bb0_pPosCol botB2bb0_pNegCol 5170 5184 11250 11625 10000 4
      36 1 5 1 botB2bb0_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb0_od4_20 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
