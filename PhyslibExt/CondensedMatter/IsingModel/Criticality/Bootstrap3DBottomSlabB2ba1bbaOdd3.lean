/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbaCore

/-!
# Mixed Odd Continuum Chunk 3 for `[0.5170, 0.5184] x [1.115625, 1.120313]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..21]` for `botB2ba1bba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2ba1bba_od4_0 :
    botB2ba1bba_odBoxOk 4 ⟨20, 21, 4, 39, 8, 4, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od4_1 :
    botB2ba1bba_odBoxOk 4 ⟨21, 22, 4, 39, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od4_2 :
    botB2ba1bba_odBoxOk 4 ⟨22, 23, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od4_3 :
    botB2ba1bba_odBoxOk 4 ⟨23, 24, 4, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od4_4 :
    botB2ba1bba_odBoxOk 4 ⟨12, 13, 2, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od4_5 :
    botB2ba1bba_odBoxOk 4 ⟨13, 14, 2, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od4_6 :
    botB2ba1bba_odBoxOk 4 ⟨14, 15, 2, 37, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od4_7 :
    botB2ba1bba_odBoxOk 4 ⟨15, 16, 2, 37, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od4_8 :
    botB2ba1bba_odBoxOk 4 ⟨8, 9, 1, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od4_9 :
    botB2ba1bba_odBoxOk 4 ⟨9, 10, 1, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od4_10 :
    botB2ba1bba_odBoxOk 4 ⟨10, 11, 1, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od4_11 :
    botB2ba1bba_odBoxOk 4 ⟨11, 12, 1, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od4_12 :
    botB2ba1bba_odBoxOk 4 ⟨12, 13, 1, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od4_13 :
    botB2ba1bba_odBoxOk 4 ⟨13, 15, 1, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od4_14 :
    botB2ba1bba_odBoxOk 4 ⟨15, 17, 1, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od4_15 :
    botB2ba1bba_odBoxOk 4 ⟨17, 19, 1, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od4_16 :
    botB2ba1bba_odBoxOk 4 ⟨19, 21, 1, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od4_17 :
    botB2ba1bba_odBoxOk 4 ⟨21, 23, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od4_18 :
    botB2ba1bba_odBoxOk 4 ⟨23, 25, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od4_19 :
    botB2ba1bba_odBoxOk 4 ⟨25, 29, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od4_20 :
    botB2ba1bba_odBoxOk 4 ⟨29, 33, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od4_21 :
    botB2ba1bba_odBoxOk 4 ⟨33, 37, 1, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od4_22 :
    botB2ba1bba_odBoxOk 4 ⟨37, 41, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od4_23 :
    botB2ba1bba_odBoxOk 4 ⟨41, 44, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bba_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 4
      44 1 5 1 botB2ba1bba_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od4_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od5_0 :
    botB2ba1bba_odBoxOk 5 ⟨24, 25, 4, 38, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od5_1 :
    botB2ba1bba_odBoxOk 5 ⟨25, 26, 4, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od5_2 :
    botB2ba1bba_odBoxOk 5 ⟨52, 53, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od5_3 :
    botB2ba1bba_odBoxOk 5 ⟨53, 54, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od5_4 :
    botB2ba1bba_odBoxOk 5 ⟨54, 55, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od5_5 :
    botB2ba1bba_odBoxOk 5 ⟨55, 56, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od5_6 :
    botB2ba1bba_odBoxOk 5 ⟨28, 29, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od5_7 :
    botB2ba1bba_odBoxOk 5 ⟨29, 30, 4, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od5_8 :
    botB2ba1bba_odBoxOk 5 ⟨15, 16, 2, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od5_9 :
    botB2ba1bba_odBoxOk 5 ⟨16, 17, 2, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od5_10 :
    botB2ba1bba_odBoxOk 5 ⟨17, 18, 2, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od5_11 :
    botB2ba1bba_odBoxOk 5 ⟨9, 10, 1, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od5_12 :
    botB2ba1bba_odBoxOk 5 ⟨10, 11, 1, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od5_13 :
    botB2ba1bba_odBoxOk 5 ⟨11, 12, 1, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od5_14 :
    botB2ba1bba_odBoxOk 5 ⟨12, 13, 1, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od5_15 :
    botB2ba1bba_odBoxOk 5 ⟨13, 15, 1, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od5_16 :
    botB2ba1bba_odBoxOk 5 ⟨15, 17, 1, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od5_17 :
    botB2ba1bba_odBoxOk 5 ⟨17, 19, 1, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od5_18 :
    botB2ba1bba_odBoxOk 5 ⟨19, 21, 1, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od5_19 :
    botB2ba1bba_odBoxOk 5 ⟨21, 23, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od5_20 :
    botB2ba1bba_odBoxOk 5 ⟨23, 27, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od5_21 :
    botB2ba1bba_odBoxOk 5 ⟨27, 31, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od5_22 :
    botB2ba1bba_odBoxOk 5 ⟨31, 35, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od5_23 :
    botB2ba1bba_odBoxOk 5 ⟨35, 39, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od5_24 :
    botB2ba1bba_odBoxOk 5 ⟨39, 43, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od5_25 :
    botB2ba1bba_odBoxOk 5 ⟨43, 44, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bba_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 5
      44 1 6 1 botB2ba1bba_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od5_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od6_0 :
    botB2ba1bba_odBoxOk 6 ⟨28, 29, 4, 37, 5, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od6_1 :
    botB2ba1bba_odBoxOk 6 ⟨29, 31, 4, 37, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od6_2 :
    botB2ba1bba_odBoxOk 6 ⟨31, 33, 4, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od6_3 :
    botB2ba1bba_odBoxOk 6 ⟨33, 35, 4, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od6_4 :
    botB2ba1bba_odBoxOk 6 ⟨35, 37, 4, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od6_5 :
    botB2ba1bba_odBoxOk 6 ⟨37, 41, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od6_6 :
    botB2ba1bba_odBoxOk 6 ⟨41, 45, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od6_7 :
    botB2ba1bba_odBoxOk 6 ⟨45, 49, 4, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od6_8 :
    botB2ba1bba_odBoxOk 6 ⟨49, 53, 4, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od6_9 :
    botB2ba1bba_odBoxOk 6 ⟨53, 57, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od6_10 :
    botB2ba1bba_odBoxOk 6 ⟨57, 65, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od6_11 :
    botB2ba1bba_odBoxOk 6 ⟨65, 73, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od6_12 :
    botB2ba1bba_odBoxOk 6 ⟨73, 81, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od6_13 :
    botB2ba1bba_odBoxOk 6 ⟨81, 89, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od6_14 :
    botB2ba1bba_odBoxOk 6 ⟨89, 97, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od6_15 :
    botB2ba1bba_odBoxOk 6 ⟨97, 113, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od6_16 :
    botB2ba1bba_odBoxOk 6 ⟨113, 129, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od6_17 :
    botB2ba1bba_odBoxOk 6 ⟨129, 145, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od6_18 :
    botB2ba1bba_odBoxOk 6 ⟨145, 161, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od6_19 :
    botB2ba1bba_odBoxOk 6 ⟨161, 176, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bba_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 6
      44 1 7 1 botB2ba1bba_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od6_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od7_0 :
    botB2ba1bba_odBoxOk 7 ⟨32, 33, 4, 36, 5, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od7_1 :
    botB2ba1bba_odBoxOk 7 ⟨33, 34, 4, 36, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od7_2 :
    botB2ba1bba_odBoxOk 7 ⟨34, 35, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od7_3 :
    botB2ba1bba_odBoxOk 7 ⟨35, 36, 4, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od7_4 :
    botB2ba1bba_odBoxOk 7 ⟨36, 37, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od7_5 :
    botB2ba1bba_odBoxOk 7 ⟨37, 39, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od7_6 :
    botB2ba1bba_odBoxOk 7 ⟨39, 41, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od7_7 :
    botB2ba1bba_odBoxOk 7 ⟨41, 43, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od7_8 :
    botB2ba1bba_odBoxOk 7 ⟨43, 47, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od7_9 :
    botB2ba1bba_odBoxOk 7 ⟨47, 51, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od7_10 :
    botB2ba1bba_odBoxOk 7 ⟨51, 55, 4, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od7_11 :
    botB2ba1bba_odBoxOk 7 ⟨55, 63, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od7_12 :
    botB2ba1bba_odBoxOk 7 ⟨63, 71, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od7_13 :
    botB2ba1bba_odBoxOk 7 ⟨71, 79, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od7_14 :
    botB2ba1bba_odBoxOk 7 ⟨79, 87, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od7_15 :
    botB2ba1bba_odBoxOk 7 ⟨87, 95, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od7_16 :
    botB2ba1bba_odBoxOk 7 ⟨95, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od7_17 :
    botB2ba1bba_odBoxOk 7 ⟨111, 127, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od7_18 :
    botB2ba1bba_odBoxOk 7 ⟨127, 143, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od7_19 :
    botB2ba1bba_odBoxOk 7 ⟨143, 159, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od7_20 :
    botB2ba1bba_odBoxOk 7 ⟨159, 175, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od7_21 :
    botB2ba1bba_odBoxOk 7 ⟨175, 176, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bba_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 7
      44 1 8 1 botB2ba1bba_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od7_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od8_0 :
    botB2ba1bba_odBoxOk 8 ⟨18, 19, 2, 35, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od8_1 :
    botB2ba1bba_odBoxOk 8 ⟨38, 39, 4, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od8_2 :
    botB2ba1bba_odBoxOk 8 ⟨39, 41, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od8_3 :
    botB2ba1bba_odBoxOk 8 ⟨41, 43, 4, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od8_4 :
    botB2ba1bba_odBoxOk 8 ⟨43, 47, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od8_5 :
    botB2ba1bba_odBoxOk 8 ⟨47, 51, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od8_6 :
    botB2ba1bba_odBoxOk 8 ⟨51, 55, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od8_7 :
    botB2ba1bba_odBoxOk 8 ⟨55, 59, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od8_8 :
    botB2ba1bba_odBoxOk 8 ⟨59, 63, 4, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od8_9 :
    botB2ba1bba_odBoxOk 8 ⟨63, 71, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od8_10 :
    botB2ba1bba_odBoxOk 8 ⟨71, 79, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od8_11 :
    botB2ba1bba_odBoxOk 8 ⟨79, 87, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od8_12 :
    botB2ba1bba_odBoxOk 8 ⟨87, 95, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od8_13 :
    botB2ba1bba_odBoxOk 8 ⟨95, 103, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od8_14 :
    botB2ba1bba_odBoxOk 8 ⟨103, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od8_15 :
    botB2ba1bba_odBoxOk 8 ⟨119, 135, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od8_16 :
    botB2ba1bba_odBoxOk 8 ⟨135, 151, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od8_17 :
    botB2ba1bba_odBoxOk 8 ⟨151, 167, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od8_18 :
    botB2ba1bba_odBoxOk 8 ⟨167, 176, 4, 3, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bba_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 8
      44 1 9 1 botB2ba1bba_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od8_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od9_0 :
    botB2ba1bba_odBoxOk 9 ⟨40, 41, 4, 34, 5, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od9_1 :
    botB2ba1bba_odBoxOk 9 ⟨41, 43, 4, 34, 8, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od9_2 :
    botB2ba1bba_odBoxOk 9 ⟨43, 44, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od9_3 :
    botB2ba1bba_odBoxOk 9 ⟨22, 23, 2, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od9_4 :
    botB2ba1bba_odBoxOk 9 ⟨23, 24, 2, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od9_5 :
    botB2ba1bba_odBoxOk 9 ⟨24, 25, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od9_6 :
    botB2ba1bba_odBoxOk 9 ⟨25, 27, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od9_7 :
    botB2ba1bba_odBoxOk 9 ⟨27, 29, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od9_8 :
    botB2ba1bba_odBoxOk 9 ⟨29, 31, 2, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od9_9 :
    botB2ba1bba_odBoxOk 9 ⟨31, 35, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od9_10 :
    botB2ba1bba_odBoxOk 9 ⟨35, 39, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od9_11 :
    botB2ba1bba_odBoxOk 9 ⟨39, 43, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od9_12 :
    botB2ba1bba_odBoxOk 9 ⟨43, 47, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od9_13 :
    botB2ba1bba_odBoxOk 9 ⟨47, 51, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od9_14 :
    botB2ba1bba_odBoxOk 9 ⟨51, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od9_15 :
    botB2ba1bba_odBoxOk 9 ⟨59, 67, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od9_16 :
    botB2ba1bba_odBoxOk 9 ⟨67, 75, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od9_17 :
    botB2ba1bba_odBoxOk 9 ⟨75, 83, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od9_18 :
    botB2ba1bba_odBoxOk 9 ⟨83, 88, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bba_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 9
      44 1 10 1 botB2ba1bba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od9_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od10_0 :
    botB2ba1bba_odBoxOk 10 ⟨22, 23, 2, 33, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od10_1 :
    botB2ba1bba_odBoxOk 10 ⟨23, 24, 2, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od10_2 :
    botB2ba1bba_odBoxOk 10 ⟨24, 25, 2, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od10_3 :
    botB2ba1bba_odBoxOk 10 ⟨25, 27, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od10_4 :
    botB2ba1bba_odBoxOk 10 ⟨27, 29, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od10_5 :
    botB2ba1bba_odBoxOk 10 ⟨29, 31, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od10_6 :
    botB2ba1bba_odBoxOk 10 ⟨31, 33, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od10_7 :
    botB2ba1bba_odBoxOk 10 ⟨33, 37, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od10_8 :
    botB2ba1bba_odBoxOk 10 ⟨37, 41, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od10_9 :
    botB2ba1bba_odBoxOk 10 ⟨41, 45, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od10_10 :
    botB2ba1bba_odBoxOk 10 ⟨45, 49, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od10_11 :
    botB2ba1bba_odBoxOk 10 ⟨49, 53, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od10_12 :
    botB2ba1bba_odBoxOk 10 ⟨53, 61, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od10_13 :
    botB2ba1bba_odBoxOk 10 ⟨61, 69, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od10_14 :
    botB2ba1bba_odBoxOk 10 ⟨69, 77, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od10_15 :
    botB2ba1bba_odBoxOk 10 ⟨77, 85, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od10_16 :
    botB2ba1bba_odBoxOk 10 ⟨85, 88, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bba_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 10
      44 1 11 1 botB2ba1bba_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od10_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od11_0 :
    botB2ba1bba_odBoxOk 11 ⟨24, 25, 2, 32, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od11_1 :
    botB2ba1bba_odBoxOk 11 ⟨50, 51, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od11_2 :
    botB2ba1bba_odBoxOk 11 ⟨51, 53, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od11_3 :
    botB2ba1bba_odBoxOk 11 ⟨53, 55, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od11_4 :
    botB2ba1bba_odBoxOk 11 ⟨55, 57, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od11_5 :
    botB2ba1bba_odBoxOk 11 ⟨57, 61, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od11_6 :
    botB2ba1bba_odBoxOk 11 ⟨61, 65, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od11_7 :
    botB2ba1bba_odBoxOk 11 ⟨65, 69, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od11_8 :
    botB2ba1bba_odBoxOk 11 ⟨69, 77, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od11_9 :
    botB2ba1bba_odBoxOk 11 ⟨77, 85, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od11_10 :
    botB2ba1bba_odBoxOk 11 ⟨85, 93, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od11_11 :
    botB2ba1bba_odBoxOk 11 ⟨93, 101, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od11_12 :
    botB2ba1bba_odBoxOk 11 ⟨101, 117, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od11_13 :
    botB2ba1bba_odBoxOk 11 ⟨117, 133, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od11_14 :
    botB2ba1bba_odBoxOk 11 ⟨133, 149, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od11_15 :
    botB2ba1bba_odBoxOk 11 ⟨149, 165, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od11_16 :
    botB2ba1bba_odBoxOk 11 ⟨165, 176, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bba_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 11
      44 1 12 1 botB2ba1bba_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od11_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od12_0 :
    botB2ba1bba_odBoxOk 12 ⟨26, 27, 2, 31, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od12_1 :
    botB2ba1bba_odBoxOk 12 ⟨27, 28, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od12_2 :
    botB2ba1bba_odBoxOk 12 ⟨28, 29, 2, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od12_3 :
    botB2ba1bba_odBoxOk 12 ⟨29, 31, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od12_4 :
    botB2ba1bba_odBoxOk 12 ⟨31, 33, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od12_5 :
    botB2ba1bba_odBoxOk 12 ⟨33, 35, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od12_6 :
    botB2ba1bba_odBoxOk 12 ⟨35, 37, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od12_7 :
    botB2ba1bba_odBoxOk 12 ⟨37, 41, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od12_8 :
    botB2ba1bba_odBoxOk 12 ⟨41, 45, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od12_9 :
    botB2ba1bba_odBoxOk 12 ⟨45, 49, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od12_10 :
    botB2ba1bba_odBoxOk 12 ⟨49, 53, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od12_11 :
    botB2ba1bba_odBoxOk 12 ⟨53, 57, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od12_12 :
    botB2ba1bba_odBoxOk 12 ⟨57, 65, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od12_13 :
    botB2ba1bba_odBoxOk 12 ⟨65, 73, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od12_14 :
    botB2ba1bba_odBoxOk 12 ⟨73, 81, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od12_15 :
    botB2ba1bba_odBoxOk 12 ⟨81, 88, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bba_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 12
      44 1 13 1 botB2ba1bba_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od12_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od12_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od12_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od12_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od12_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od12_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od12_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od12_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od12_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od12_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od12_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od13_0 :
    botB2ba1bba_odBoxOk 13 ⟨28, 29, 2, 30, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od13_1 :
    botB2ba1bba_odBoxOk 13 ⟨58, 59, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od13_2 :
    botB2ba1bba_odBoxOk 13 ⟨59, 61, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od13_3 :
    botB2ba1bba_odBoxOk 13 ⟨61, 63, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od13_4 :
    botB2ba1bba_odBoxOk 13 ⟨63, 65, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od13_5 :
    botB2ba1bba_odBoxOk 13 ⟨65, 69, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od13_6 :
    botB2ba1bba_odBoxOk 13 ⟨69, 73, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od13_7 :
    botB2ba1bba_odBoxOk 13 ⟨73, 77, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od13_8 :
    botB2ba1bba_odBoxOk 13 ⟨77, 85, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od13_9 :
    botB2ba1bba_odBoxOk 13 ⟨85, 93, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od13_10 :
    botB2ba1bba_odBoxOk 13 ⟨93, 101, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od13_11 :
    botB2ba1bba_odBoxOk 13 ⟨101, 109, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od13_12 :
    botB2ba1bba_odBoxOk 13 ⟨109, 125, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od13_13 :
    botB2ba1bba_odBoxOk 13 ⟨125, 141, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od13_14 :
    botB2ba1bba_odBoxOk 13 ⟨141, 157, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od13_15 :
    botB2ba1bba_odBoxOk 13 ⟨157, 173, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od13_16 :
    botB2ba1bba_odBoxOk 13 ⟨173, 176, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bba_od13_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 13
      44 1 14 1 botB2ba1bba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od13_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od14_0 :
    botB2ba1bba_odBoxOk 14 ⟨30, 31, 2, 29, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od14_1 :
    botB2ba1bba_odBoxOk 14 ⟨31, 32, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od14_2 :
    botB2ba1bba_odBoxOk 14 ⟨32, 33, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od14_3 :
    botB2ba1bba_odBoxOk 14 ⟨33, 35, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od14_4 :
    botB2ba1bba_odBoxOk 14 ⟨35, 37, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od14_5 :
    botB2ba1bba_odBoxOk 14 ⟨37, 39, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od14_6 :
    botB2ba1bba_odBoxOk 14 ⟨39, 41, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od14_7 :
    botB2ba1bba_odBoxOk 14 ⟨41, 45, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od14_8 :
    botB2ba1bba_odBoxOk 14 ⟨45, 49, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od14_9 :
    botB2ba1bba_odBoxOk 14 ⟨49, 53, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od14_10 :
    botB2ba1bba_odBoxOk 14 ⟨53, 57, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od14_11 :
    botB2ba1bba_odBoxOk 14 ⟨57, 65, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od14_12 :
    botB2ba1bba_odBoxOk 14 ⟨65, 73, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od14_13 :
    botB2ba1bba_odBoxOk 14 ⟨73, 81, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od14_14 :
    botB2ba1bba_odBoxOk 14 ⟨81, 88, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bba_od14_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 14
      44 1 15 1 botB2ba1bba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od14_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od15_0 :
    botB2ba1bba_odBoxOk 15 ⟨32, 33, 2, 28, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od15_1 :
    botB2ba1bba_odBoxOk 15 ⟨66, 67, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od15_2 :
    botB2ba1bba_odBoxOk 15 ⟨67, 69, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od15_3 :
    botB2ba1bba_odBoxOk 15 ⟨69, 71, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od15_4 :
    botB2ba1bba_odBoxOk 15 ⟨71, 75, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od15_5 :
    botB2ba1bba_odBoxOk 15 ⟨75, 79, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od15_6 :
    botB2ba1bba_odBoxOk 15 ⟨79, 83, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od15_7 :
    botB2ba1bba_odBoxOk 15 ⟨83, 91, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od15_8 :
    botB2ba1bba_odBoxOk 15 ⟨91, 99, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od15_9 :
    botB2ba1bba_odBoxOk 15 ⟨99, 107, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od15_10 :
    botB2ba1bba_odBoxOk 15 ⟨107, 115, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od15_11 :
    botB2ba1bba_odBoxOk 15 ⟨115, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od15_12 :
    botB2ba1bba_odBoxOk 15 ⟨131, 147, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od15_13 :
    botB2ba1bba_odBoxOk 15 ⟨147, 163, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od15_14 :
    botB2ba1bba_odBoxOk 15 ⟨163, 176, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bba_od15_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 15
      44 1 16 1 botB2ba1bba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od15_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od16_0 :
    botB2ba1bba_odBoxOk 16 ⟨34, 35, 2, 27, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od16_1 :
    botB2ba1bba_odBoxOk 16 ⟨35, 36, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od16_2 :
    botB2ba1bba_odBoxOk 16 ⟨36, 37, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od16_3 :
    botB2ba1bba_odBoxOk 16 ⟨37, 39, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od16_4 :
    botB2ba1bba_odBoxOk 16 ⟨39, 41, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od16_5 :
    botB2ba1bba_odBoxOk 16 ⟨41, 43, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od16_6 :
    botB2ba1bba_odBoxOk 16 ⟨43, 47, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od16_7 :
    botB2ba1bba_odBoxOk 16 ⟨47, 51, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od16_8 :
    botB2ba1bba_odBoxOk 16 ⟨51, 55, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od16_9 :
    botB2ba1bba_odBoxOk 16 ⟨55, 59, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od16_10 :
    botB2ba1bba_odBoxOk 16 ⟨59, 63, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od16_11 :
    botB2ba1bba_odBoxOk 16 ⟨63, 71, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od16_12 :
    botB2ba1bba_odBoxOk 16 ⟨71, 79, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od16_13 :
    botB2ba1bba_odBoxOk 16 ⟨79, 87, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od16_14 :
    botB2ba1bba_odBoxOk 16 ⟨87, 88, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bba_od16_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 16
      44 1 17 1 botB2ba1bba_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od16_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od17_0 :
    botB2ba1bba_odBoxOk 17 ⟨36, 37, 2, 26, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od17_1 :
    botB2ba1bba_odBoxOk 17 ⟨74, 75, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od17_2 :
    botB2ba1bba_odBoxOk 17 ⟨75, 77, 4, 26, 9, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od17_3 :
    botB2ba1bba_odBoxOk 17 ⟨77, 79, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od17_4 :
    botB2ba1bba_odBoxOk 17 ⟨79, 83, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od17_5 :
    botB2ba1bba_odBoxOk 17 ⟨83, 87, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od17_6 :
    botB2ba1bba_odBoxOk 17 ⟨87, 91, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od17_7 :
    botB2ba1bba_odBoxOk 17 ⟨91, 99, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od17_8 :
    botB2ba1bba_odBoxOk 17 ⟨99, 107, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od17_9 :
    botB2ba1bba_odBoxOk 17 ⟨107, 115, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od17_10 :
    botB2ba1bba_odBoxOk 17 ⟨115, 123, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od17_11 :
    botB2ba1bba_odBoxOk 17 ⟨123, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od17_12 :
    botB2ba1bba_odBoxOk 17 ⟨139, 155, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od17_13 :
    botB2ba1bba_odBoxOk 17 ⟨155, 171, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od17_14 :
    botB2ba1bba_odBoxOk 17 ⟨171, 176, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bba_od17_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 17
      44 1 18 1 botB2ba1bba_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od17_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od18_0 :
    botB2ba1bba_odBoxOk 18 ⟨38, 39, 2, 25, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od18_1 :
    botB2ba1bba_odBoxOk 18 ⟨39, 40, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od18_2 :
    botB2ba1bba_odBoxOk 18 ⟨20, 21, 1, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od18_3 :
    botB2ba1bba_odBoxOk 18 ⟨21, 22, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od18_4 :
    botB2ba1bba_odBoxOk 18 ⟨22, 23, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od18_5 :
    botB2ba1bba_odBoxOk 18 ⟨23, 24, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od18_6 :
    botB2ba1bba_odBoxOk 18 ⟨24, 26, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od18_7 :
    botB2ba1bba_odBoxOk 18 ⟨26, 28, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od18_8 :
    botB2ba1bba_odBoxOk 18 ⟨28, 30, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od18_9 :
    botB2ba1bba_odBoxOk 18 ⟨30, 32, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od18_10 :
    botB2ba1bba_odBoxOk 18 ⟨32, 36, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od18_11 :
    botB2ba1bba_odBoxOk 18 ⟨36, 40, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od18_12 :
    botB2ba1bba_odBoxOk 18 ⟨40, 44, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bba_od18_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 18
      44 1 19 1 botB2ba1bba_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od18_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od19_0 :
    botB2ba1bba_odBoxOk 19 ⟨40, 41, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od19_1 :
    botB2ba1bba_odBoxOk 19 ⟨82, 83, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od19_2 :
    botB2ba1bba_odBoxOk 19 ⟨83, 85, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od19_3 :
    botB2ba1bba_odBoxOk 19 ⟨85, 87, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od19_4 :
    botB2ba1bba_odBoxOk 19 ⟨87, 91, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od19_5 :
    botB2ba1bba_odBoxOk 19 ⟨91, 95, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od19_6 :
    botB2ba1bba_odBoxOk 19 ⟨95, 99, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od19_7 :
    botB2ba1bba_odBoxOk 19 ⟨99, 107, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od19_8 :
    botB2ba1bba_odBoxOk 19 ⟨107, 115, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od19_9 :
    botB2ba1bba_odBoxOk 19 ⟨115, 123, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od19_10 :
    botB2ba1bba_odBoxOk 19 ⟨123, 131, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od19_11 :
    botB2ba1bba_odBoxOk 19 ⟨131, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od19_12 :
    botB2ba1bba_odBoxOk 19 ⟨147, 163, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od19_13 :
    botB2ba1bba_odBoxOk 19 ⟨163, 176, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bba_od19_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 19
      44 1 20 1 botB2ba1bba_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od19_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od20_0 :
    botB2ba1bba_odBoxOk 20 ⟨42, 43, 2, 23, 6, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od20_1 :
    botB2ba1bba_odBoxOk 20 ⟨43, 44, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od20_2 :
    botB2ba1bba_odBoxOk 20 ⟨22, 23, 1, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od20_3 :
    botB2ba1bba_odBoxOk 20 ⟨23, 24, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od20_4 :
    botB2ba1bba_odBoxOk 20 ⟨24, 25, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od20_5 :
    botB2ba1bba_odBoxOk 20 ⟨25, 27, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od20_6 :
    botB2ba1bba_odBoxOk 20 ⟨27, 29, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od20_7 :
    botB2ba1bba_odBoxOk 20 ⟨29, 31, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od20_8 :
    botB2ba1bba_odBoxOk 20 ⟨31, 33, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od20_9 :
    botB2ba1bba_odBoxOk 20 ⟨33, 37, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od20_10 :
    botB2ba1bba_odBoxOk 20 ⟨37, 41, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od20_11 :
    botB2ba1bba_odBoxOk 20 ⟨41, 44, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bba_od20_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 20
      44 1 21 1 botB2ba1bba_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od20_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bba_od21_0 :
    botB2ba1bba_odBoxOk 21 ⟨44, 45, 2, 22, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od21_1 :
    botB2ba1bba_odBoxOk 21 ⟨90, 91, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od21_2 :
    botB2ba1bba_odBoxOk 21 ⟨91, 93, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od21_3 :
    botB2ba1bba_odBoxOk 21 ⟨93, 95, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od21_4 :
    botB2ba1bba_odBoxOk 21 ⟨95, 99, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od21_5 :
    botB2ba1bba_odBoxOk 21 ⟨99, 103, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od21_6 :
    botB2ba1bba_odBoxOk 21 ⟨103, 107, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od21_7 :
    botB2ba1bba_odBoxOk 21 ⟨107, 115, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od21_8 :
    botB2ba1bba_odBoxOk 21 ⟨115, 123, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od21_9 :
    botB2ba1bba_odBoxOk 21 ⟨123, 131, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od21_10 :
    botB2ba1bba_odBoxOk 21 ⟨131, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od21_11 :
    botB2ba1bba_odBoxOk 21 ⟨147, 163, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bba_od21_12 :
    botB2ba1bba_odBoxOk 21 ⟨163, 176, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem botB2ba1bba_od21_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bba_pPos botB2ba1bba_pNeg
      botB2ba1bba_pPosCol botB2ba1bba_pNegCol 41360 41472 89250 89625 80000 21
      44 1 22 1 botB2ba1bba_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bba_od21_12 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
