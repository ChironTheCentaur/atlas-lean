/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1b1Core

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5170, 0.5184] x [0.7500, 0.8000]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..3]` for `botB1b1` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB1b1_od0_0 :
    botB1b1_odBoxOk 0 ⟨24, 25, 8, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od0_1 :
    botB1b1_odBoxOk 0 ⟨25, 26, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od0_2 :
    botB1b1_odBoxOk 0 ⟨13, 14, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od0_3 :
    botB1b1_odBoxOk 0 ⟨14, 15, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od0_4 :
    botB1b1_odBoxOk 0 ⟨15, 16, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od0_5 :
    botB1b1_odBoxOk 0 ⟨16, 17, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od0_6 :
    botB1b1_odBoxOk 0 ⟨17, 18, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od0_7 :
    botB1b1_odBoxOk 0 ⟨18, 19, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od0_8 :
    botB1b1_odBoxOk 0 ⟨19, 20, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od0_9 :
    botB1b1_odBoxOk 0 ⟨20, 21, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od0_10 :
    botB1b1_odBoxOk 0 ⟨21, 22, 4, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od0_11 :
    botB1b1_odBoxOk 0 ⟨22, 23, 4, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od0_12 :
    botB1b1_odBoxOk 0 ⟨23, 25, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od0_13 :
    botB1b1_odBoxOk 0 ⟨25, 27, 4, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od0_14 :
    botB1b1_odBoxOk 0 ⟨27, 29, 4, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od0_15 :
    botB1b1_odBoxOk 0 ⟨29, 31, 4, 13, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od0_16 :
    botB1b1_odBoxOk 0 ⟨31, 35, 4, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od0_17 :
    botB1b1_odBoxOk 0 ⟨35, 39, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od0_18 :
    botB1b1_odBoxOk 0 ⟨39, 43, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od0_19 :
    botB1b1_odBoxOk 0 ⟨43, 47, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od0_20 :
    botB1b1_odBoxOk 0 ⟨47, 55, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od0_21 :
    botB1b1_odBoxOk 0 ⟨55, 63, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od0_22 :
    botB1b1_odBoxOk 0 ⟨63, 71, 4, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od0_23 :
    botB1b1_odBoxOk 0 ⟨71, 80, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB1b1_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b1_pPos botB1b1_pNeg
      botB1b1_pPosCol botB1b1_pNegCol 2585 2592 3750 4000 5000 0
      20 1 3 1 botB1b1_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od0_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1b1_od1_0 :
    botB1b1_odBoxOk 1 ⟨16, 17, 8, 18, 10, 4, true⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_1 :
    botB1b1_odBoxOk 1 ⟨17, 18, 8, 18, 10, 4, true⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_2 :
    botB1b1_odBoxOk 1 ⟨18, 19, 8, 18, 9, 4, true⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_3 :
    botB1b1_odBoxOk 1 ⟨19, 20, 8, 18, 9, 4, true⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_4 :
    botB1b1_odBoxOk 1 ⟨40, 41, 16, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_5 :
    botB1b1_odBoxOk 1 ⟨41, 42, 16, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_6 :
    botB1b1_odBoxOk 1 ⟨21, 22, 8, 18, 10, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_7 :
    botB1b1_odBoxOk 1 ⟨22, 23, 8, 18, 9, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_8 :
    botB1b1_odBoxOk 1 ⟨23, 24, 8, 18, 9, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_9 :
    botB1b1_odBoxOk 1 ⟨24, 25, 8, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_10 :
    botB1b1_odBoxOk 1 ⟨25, 26, 8, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_11 :
    botB1b1_odBoxOk 1 ⟨26, 27, 8, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_12 :
    botB1b1_odBoxOk 1 ⟨27, 28, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_13 :
    botB1b1_odBoxOk 1 ⟨28, 29, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_14 :
    botB1b1_odBoxOk 1 ⟨29, 30, 8, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_15 :
    botB1b1_odBoxOk 1 ⟨15, 16, 4, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_16 :
    botB1b1_odBoxOk 1 ⟨16, 17, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_17 :
    botB1b1_odBoxOk 1 ⟨17, 18, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_18 :
    botB1b1_odBoxOk 1 ⟨18, 19, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_19 :
    botB1b1_odBoxOk 1 ⟨19, 20, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_20 :
    botB1b1_odBoxOk 1 ⟨10, 11, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_21 :
    botB1b1_odBoxOk 1 ⟨11, 12, 2, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_22 :
    botB1b1_odBoxOk 1 ⟨12, 13, 2, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_23 :
    botB1b1_odBoxOk 1 ⟨13, 14, 2, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_24 :
    botB1b1_odBoxOk 1 ⟨7, 8, 1, 13, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_25 :
    botB1b1_odBoxOk 1 ⟨8, 9, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_26 :
    botB1b1_odBoxOk 1 ⟨9, 10, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_27 :
    botB1b1_odBoxOk 1 ⟨10, 11, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_28 :
    botB1b1_odBoxOk 1 ⟨11, 12, 1, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_29 :
    botB1b1_odBoxOk 1 ⟨12, 14, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_30 :
    botB1b1_odBoxOk 1 ⟨14, 16, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_31 :
    botB1b1_odBoxOk 1 ⟨16, 18, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od1_32 :
    botB1b1_odBoxOk 1 ⟨18, 20, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB1b1_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b1_pPos botB1b1_pNeg
      botB1b1_pPosCol botB1b1_pNegCol 2585 2592 3750 4000 5000 1
      20 1 2 1 botB1b1_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od1_32 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1b1_od2_0 :
    botB1b1_odBoxOk 2 ⟨48, 49, 16, 17, 11, 1, true⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_1 :
    botB1b1_odBoxOk 2 ⟨49, 50, 16, 17, 8, 4, true⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_2 :
    botB1b1_odBoxOk 2 ⟨50, 51, 16, 17, 10, 1, true⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_3 :
    botB1b1_odBoxOk 2 ⟨51, 53, 16, 17, 8, 4, true⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_4 :
    botB1b1_odBoxOk 2 ⟨53, 55, 16, 17, 8, 1, true⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_5 :
    botB1b1_odBoxOk 2 ⟨55, 57, 16, 17, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_6 :
    botB1b1_odBoxOk 2 ⟨57, 59, 16, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_7 :
    botB1b1_odBoxOk 2 ⟨59, 61, 16, 17, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_8 :
    botB1b1_odBoxOk 2 ⟨61, 65, 16, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_9 :
    botB1b1_odBoxOk 2 ⟨65, 69, 16, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_10 :
    botB1b1_odBoxOk 2 ⟨69, 73, 16, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_11 :
    botB1b1_odBoxOk 2 ⟨73, 77, 16, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_12 :
    botB1b1_odBoxOk 2 ⟨77, 81, 16, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_13 :
    botB1b1_odBoxOk 2 ⟨81, 85, 16, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_14 :
    botB1b1_odBoxOk 2 ⟨85, 89, 16, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_15 :
    botB1b1_odBoxOk 2 ⟨89, 93, 16, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_16 :
    botB1b1_odBoxOk 2 ⟨93, 101, 16, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_17 :
    botB1b1_odBoxOk 2 ⟨101, 109, 16, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_18 :
    botB1b1_odBoxOk 2 ⟨109, 117, 16, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_19 :
    botB1b1_odBoxOk 2 ⟨117, 125, 16, 13, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_20 :
    botB1b1_odBoxOk 2 ⟨125, 141, 16, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_21 :
    botB1b1_odBoxOk 2 ⟨141, 157, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_22 :
    botB1b1_odBoxOk 2 ⟨157, 173, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_23 :
    botB1b1_odBoxOk 2 ⟨173, 189, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_24 :
    botB1b1_odBoxOk 2 ⟨189, 221, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_25 :
    botB1b1_odBoxOk 2 ⟨221, 253, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_26 :
    botB1b1_odBoxOk 2 ⟨253, 285, 16, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od2_27 :
    botB1b1_odBoxOk 2 ⟨285, 320, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB1b1_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b1_pPos botB1b1_pNeg
      botB1b1_pPosCol botB1b1_pNegCol 2585 2592 3750 4000 5000 2
      20 1 3 1 botB1b1_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od2_27 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB1b1_od3_0 :
    botB1b1_odBoxOk 3 ⟨32, 33, 8, 16, 8, 4, true⟩ = true := by
  decide +kernel
private theorem botB1b1_od3_1 :
    botB1b1_odBoxOk 3 ⟨33, 34, 8, 16, 8, 4, true⟩ = true := by
  decide +kernel
private theorem botB1b1_od3_2 :
    botB1b1_odBoxOk 3 ⟨34, 35, 8, 16, 9, 1, true⟩ = true := by
  decide +kernel
private theorem botB1b1_od3_3 :
    botB1b1_odBoxOk 3 ⟨35, 36, 8, 16, 8, 1, true⟩ = true := by
  decide +kernel
private theorem botB1b1_od3_4 :
    botB1b1_odBoxOk 3 ⟨36, 37, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od3_5 :
    botB1b1_odBoxOk 3 ⟨37, 39, 8, 16, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od3_6 :
    botB1b1_odBoxOk 3 ⟨39, 41, 8, 16, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od3_7 :
    botB1b1_odBoxOk 3 ⟨41, 43, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od3_8 :
    botB1b1_odBoxOk 3 ⟨43, 45, 8, 15, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od3_9 :
    botB1b1_odBoxOk 3 ⟨45, 49, 8, 15, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od3_10 :
    botB1b1_odBoxOk 3 ⟨49, 53, 8, 14, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od3_11 :
    botB1b1_odBoxOk 3 ⟨53, 57, 8, 14, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od3_12 :
    botB1b1_odBoxOk 3 ⟨57, 61, 8, 13, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od3_13 :
    botB1b1_odBoxOk 3 ⟨61, 69, 8, 13, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od3_14 :
    botB1b1_odBoxOk 3 ⟨69, 77, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od3_15 :
    botB1b1_odBoxOk 3 ⟨77, 85, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od3_16 :
    botB1b1_odBoxOk 3 ⟨85, 93, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od3_17 :
    botB1b1_odBoxOk 3 ⟨93, 109, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od3_18 :
    botB1b1_odBoxOk 3 ⟨109, 125, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od3_19 :
    botB1b1_odBoxOk 3 ⟨125, 141, 8, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB1b1_od3_20 :
    botB1b1_odBoxOk 3 ⟨141, 160, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB1b1_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I botB1b1_pPos botB1b1_pNeg
      botB1b1_pPosCol botB1b1_pNegCol 2585 2592 3750 4000 5000 3
      20 1 4 1 botB1b1_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB1b1_od3_20 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
