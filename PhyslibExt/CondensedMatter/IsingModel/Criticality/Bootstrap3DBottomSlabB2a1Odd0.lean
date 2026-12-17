/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2a1Core

/-!
# Mixed Odd Continuum Chunk 0 for `[0.5170, 0.5184] x [0.9500, 1.0000]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..7]` for `botB2a1` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2a1_od0_0 :
    botB2a1_odBoxOk 0 ⟨24, 25, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od0_1 :
    botB2a1_odBoxOk 0 ⟨25, 27, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od0_2 :
    botB2a1_odBoxOk 0 ⟨27, 29, 8, 35, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od0_3 :
    botB2a1_odBoxOk 0 ⟨29, 33, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od0_4 :
    botB2a1_odBoxOk 0 ⟨33, 37, 8, 34, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od0_5 :
    botB2a1_odBoxOk 0 ⟨37, 41, 8, 34, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od0_6 :
    botB2a1_odBoxOk 0 ⟨41, 45, 8, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od0_7 :
    botB2a1_odBoxOk 0 ⟨45, 49, 8, 33, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od0_8 :
    botB2a1_odBoxOk 0 ⟨49, 57, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od0_9 :
    botB2a1_odBoxOk 0 ⟨57, 65, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od0_10 :
    botB2a1_odBoxOk 0 ⟨65, 73, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od0_11 :
    botB2a1_odBoxOk 0 ⟨73, 81, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od0_12 :
    botB2a1_odBoxOk 0 ⟨81, 89, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od0_13 :
    botB2a1_odBoxOk 0 ⟨89, 97, 8, 27, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od0_14 :
    botB2a1_odBoxOk 0 ⟨97, 113, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od0_15 :
    botB2a1_odBoxOk 0 ⟨113, 129, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od0_16 :
    botB2a1_odBoxOk 0 ⟨129, 145, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od0_17 :
    botB2a1_odBoxOk 0 ⟨145, 161, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od0_18 :
    botB2a1_odBoxOk 0 ⟨161, 177, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od0_19 :
    botB2a1_odBoxOk 0 ⟨177, 193, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od0_20 :
    botB2a1_odBoxOk 0 ⟨193, 225, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od0_21 :
    botB2a1_odBoxOk 0 ⟨225, 257, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od0_22 :
    botB2a1_odBoxOk 0 ⟨257, 289, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od0_23 :
    botB2a1_odBoxOk 0 ⟨289, 304, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2a1_od0_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a1_pPos botB2a1_pNeg
      botB2a1_pPosCol botB2a1_pNegCol 2585 2592 4750 5000 5000 0
      38 1 3 1 botB2a1_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od0_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a1_od1_0 :
    botB2a1_odBoxOk 1 ⟨16, 17, 8, 36, 9, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_1 :
    botB2a1_odBoxOk 1 ⟨17, 18, 8, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_2 :
    botB2a1_odBoxOk 1 ⟨18, 19, 8, 36, 8, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_3 :
    botB2a1_odBoxOk 1 ⟨19, 20, 8, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_4 :
    botB2a1_odBoxOk 1 ⟨20, 21, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_5 :
    botB2a1_odBoxOk 1 ⟨21, 22, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_6 :
    botB2a1_odBoxOk 1 ⟨22, 23, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_7 :
    botB2a1_odBoxOk 1 ⟨23, 24, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_8 :
    botB2a1_odBoxOk 1 ⟨12, 13, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_9 :
    botB2a1_odBoxOk 1 ⟨13, 14, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_10 :
    botB2a1_odBoxOk 1 ⟨14, 15, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_11 :
    botB2a1_odBoxOk 1 ⟨15, 16, 4, 35, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_12 :
    botB2a1_odBoxOk 1 ⟨8, 9, 2, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_13 :
    botB2a1_odBoxOk 1 ⟨9, 10, 2, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_14 :
    botB2a1_odBoxOk 1 ⟨10, 11, 2, 33, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_15 :
    botB2a1_odBoxOk 1 ⟨11, 12, 2, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_16 :
    botB2a1_odBoxOk 1 ⟨12, 13, 2, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_17 :
    botB2a1_odBoxOk 1 ⟨13, 15, 2, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_18 :
    botB2a1_odBoxOk 1 ⟨15, 17, 2, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_19 :
    botB2a1_odBoxOk 1 ⟨17, 19, 2, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_20 :
    botB2a1_odBoxOk 1 ⟨19, 21, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_21 :
    botB2a1_odBoxOk 1 ⟨21, 23, 2, 28, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_22 :
    botB2a1_odBoxOk 1 ⟨23, 27, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_23 :
    botB2a1_odBoxOk 1 ⟨27, 31, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_24 :
    botB2a1_odBoxOk 1 ⟨31, 35, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_25 :
    botB2a1_odBoxOk 1 ⟨35, 39, 2, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_26 :
    botB2a1_odBoxOk 1 ⟨39, 43, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_27 :
    botB2a1_odBoxOk 1 ⟨43, 51, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_28 :
    botB2a1_odBoxOk 1 ⟨51, 59, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_29 :
    botB2a1_odBoxOk 1 ⟨59, 67, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_30 :
    botB2a1_odBoxOk 1 ⟨67, 75, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od1_31 :
    botB2a1_odBoxOk 1 ⟨75, 76, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem botB2a1_od1_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a1_pPos botB2a1_pNeg
      botB2a1_pPosCol botB2a1_pNegCol 2585 2592 4750 5000 5000 1
      38 1 2 1 botB2a1_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od1_31 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a1_od2_0 :
    botB2a1_odBoxOk 2 ⟨24, 25, 8, 35, 10, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_1 :
    botB2a1_odBoxOk 2 ⟨50, 51, 16, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_2 :
    botB2a1_odBoxOk 2 ⟨51, 53, 16, 35, 8, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_3 :
    botB2a1_odBoxOk 2 ⟨53, 55, 16, 35, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_4 :
    botB2a1_odBoxOk 2 ⟨55, 59, 16, 35, 8, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_5 :
    botB2a1_odBoxOk 2 ⟨59, 63, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_6 :
    botB2a1_odBoxOk 2 ⟨63, 67, 16, 35, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_7 :
    botB2a1_odBoxOk 2 ⟨67, 75, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_8 :
    botB2a1_odBoxOk 2 ⟨75, 83, 16, 34, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_9 :
    botB2a1_odBoxOk 2 ⟨83, 91, 16, 33, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_10 :
    botB2a1_odBoxOk 2 ⟨91, 99, 16, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_11 :
    botB2a1_odBoxOk 2 ⟨99, 107, 16, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_12 :
    botB2a1_odBoxOk 2 ⟨107, 123, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_13 :
    botB2a1_odBoxOk 2 ⟨123, 139, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_14 :
    botB2a1_odBoxOk 2 ⟨139, 155, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_15 :
    botB2a1_odBoxOk 2 ⟨155, 171, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_16 :
    botB2a1_odBoxOk 2 ⟨171, 187, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_17 :
    botB2a1_odBoxOk 2 ⟨187, 219, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_18 :
    botB2a1_odBoxOk 2 ⟨219, 251, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_19 :
    botB2a1_odBoxOk 2 ⟨251, 283, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_20 :
    botB2a1_odBoxOk 2 ⟨283, 315, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_21 :
    botB2a1_odBoxOk 2 ⟨315, 347, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_22 :
    botB2a1_odBoxOk 2 ⟨347, 379, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_23 :
    botB2a1_odBoxOk 2 ⟨379, 443, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_24 :
    botB2a1_odBoxOk 2 ⟨443, 507, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_25 :
    botB2a1_odBoxOk 2 ⟨507, 571, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od2_26 :
    botB2a1_odBoxOk 2 ⟨571, 608, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2a1_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a1_pPos botB2a1_pNeg
      botB2a1_pPosCol botB2a1_pNegCol 2585 2592 4750 5000 5000 2
      38 1 3 1 botB2a1_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od2_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a1_od3_0 :
    botB2a1_odBoxOk 3 ⟨16, 17, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od3_1 :
    botB2a1_odBoxOk 3 ⟨17, 18, 4, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od3_2 :
    botB2a1_odBoxOk 3 ⟨36, 37, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od3_3 :
    botB2a1_odBoxOk 3 ⟨37, 39, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od3_4 :
    botB2a1_odBoxOk 3 ⟨39, 41, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od3_5 :
    botB2a1_odBoxOk 3 ⟨41, 43, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od3_6 :
    botB2a1_odBoxOk 3 ⟨43, 47, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od3_7 :
    botB2a1_odBoxOk 3 ⟨47, 51, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od3_8 :
    botB2a1_odBoxOk 3 ⟨51, 55, 8, 32, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od3_9 :
    botB2a1_odBoxOk 3 ⟨55, 59, 8, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od3_10 :
    botB2a1_odBoxOk 3 ⟨59, 67, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od3_11 :
    botB2a1_odBoxOk 3 ⟨67, 75, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od3_12 :
    botB2a1_odBoxOk 3 ⟨75, 83, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od3_13 :
    botB2a1_odBoxOk 3 ⟨83, 91, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od3_14 :
    botB2a1_odBoxOk 3 ⟨91, 107, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od3_15 :
    botB2a1_odBoxOk 3 ⟨107, 123, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od3_16 :
    botB2a1_odBoxOk 3 ⟨123, 139, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od3_17 :
    botB2a1_odBoxOk 3 ⟨139, 155, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od3_18 :
    botB2a1_odBoxOk 3 ⟨155, 171, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od3_19 :
    botB2a1_odBoxOk 3 ⟨171, 187, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od3_20 :
    botB2a1_odBoxOk 3 ⟨187, 219, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od3_21 :
    botB2a1_odBoxOk 3 ⟨219, 251, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od3_22 :
    botB2a1_odBoxOk 3 ⟨251, 283, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od3_23 :
    botB2a1_odBoxOk 3 ⟨283, 304, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2a1_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a1_pPos botB2a1_pNeg
      botB2a1_pPosCol botB2a1_pNegCol 2585 2592 4750 5000 5000 3
      38 1 4 1 botB2a1_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od3_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a1_od4_0 :
    botB2a1_odBoxOk 4 ⟨10, 11, 2, 33, 8, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od4_1 :
    botB2a1_odBoxOk 4 ⟨22, 23, 4, 33, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od4_2 :
    botB2a1_odBoxOk 4 ⟨23, 25, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od4_3 :
    botB2a1_odBoxOk 4 ⟨25, 27, 4, 32, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od4_4 :
    botB2a1_odBoxOk 4 ⟨27, 29, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od4_5 :
    botB2a1_odBoxOk 4 ⟨29, 33, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od4_6 :
    botB2a1_odBoxOk 4 ⟨33, 37, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od4_7 :
    botB2a1_odBoxOk 4 ⟨37, 41, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od4_8 :
    botB2a1_odBoxOk 4 ⟨41, 45, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od4_9 :
    botB2a1_odBoxOk 4 ⟨45, 49, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od4_10 :
    botB2a1_odBoxOk 4 ⟨49, 53, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od4_11 :
    botB2a1_odBoxOk 4 ⟨53, 61, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od4_12 :
    botB2a1_odBoxOk 4 ⟨61, 69, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od4_13 :
    botB2a1_odBoxOk 4 ⟨69, 77, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od4_14 :
    botB2a1_odBoxOk 4 ⟨77, 85, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od4_15 :
    botB2a1_odBoxOk 4 ⟨85, 93, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od4_16 :
    botB2a1_odBoxOk 4 ⟨93, 109, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od4_17 :
    botB2a1_odBoxOk 4 ⟨109, 125, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od4_18 :
    botB2a1_odBoxOk 4 ⟨125, 141, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od4_19 :
    botB2a1_odBoxOk 4 ⟨141, 152, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2a1_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a1_pPos botB2a1_pNeg
      botB2a1_pPosCol botB2a1_pNegCol 2585 2592 4750 5000 5000 4
      38 1 5 1 botB2a1_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od4_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a1_od5_0 :
    botB2a1_odBoxOk 5 ⟨24, 25, 4, 32, 5, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od5_1 :
    botB2a1_odBoxOk 5 ⟨25, 26, 4, 32, 5, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od5_2 :
    botB2a1_odBoxOk 5 ⟨26, 27, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od5_3 :
    botB2a1_odBoxOk 5 ⟨27, 28, 4, 32, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od5_4 :
    botB2a1_odBoxOk 5 ⟨14, 15, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od5_5 :
    botB2a1_odBoxOk 5 ⟨15, 16, 2, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od5_6 :
    botB2a1_odBoxOk 5 ⟨16, 17, 2, 30, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od5_7 :
    botB2a1_odBoxOk 5 ⟨17, 19, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od5_8 :
    botB2a1_odBoxOk 5 ⟨19, 21, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od5_9 :
    botB2a1_odBoxOk 5 ⟨21, 23, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od5_10 :
    botB2a1_odBoxOk 5 ⟨23, 25, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od5_11 :
    botB2a1_odBoxOk 5 ⟨25, 29, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od5_12 :
    botB2a1_odBoxOk 5 ⟨29, 33, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od5_13 :
    botB2a1_odBoxOk 5 ⟨33, 37, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od5_14 :
    botB2a1_odBoxOk 5 ⟨37, 41, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od5_15 :
    botB2a1_odBoxOk 5 ⟨41, 45, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od5_16 :
    botB2a1_odBoxOk 5 ⟨45, 53, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od5_17 :
    botB2a1_odBoxOk 5 ⟨53, 61, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od5_18 :
    botB2a1_odBoxOk 5 ⟨61, 69, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od5_19 :
    botB2a1_odBoxOk 5 ⟨69, 76, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem botB2a1_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a1_pPos botB2a1_pNeg
      botB2a1_pPosCol botB2a1_pNegCol 2585 2592 4750 5000 5000 5
      38 1 6 1 botB2a1_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od5_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od5_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od5_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od5_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od5_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od5_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od5_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od5_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od5_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od5_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od5_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a1_od6_0 :
    botB2a1_odBoxOk 6 ⟨14, 15, 2, 31, 6, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od6_1 :
    botB2a1_odBoxOk 6 ⟨15, 16, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od6_2 :
    botB2a1_odBoxOk 6 ⟨16, 17, 2, 30, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od6_3 :
    botB2a1_odBoxOk 6 ⟨17, 18, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od6_4 :
    botB2a1_odBoxOk 6 ⟨9, 10, 1, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od6_5 :
    botB2a1_odBoxOk 6 ⟨10, 11, 1, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od6_6 :
    botB2a1_odBoxOk 6 ⟨11, 12, 1, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od6_7 :
    botB2a1_odBoxOk 6 ⟨12, 13, 1, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od6_8 :
    botB2a1_odBoxOk 6 ⟨13, 14, 1, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od6_9 :
    botB2a1_odBoxOk 6 ⟨14, 16, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od6_10 :
    botB2a1_odBoxOk 6 ⟨16, 18, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od6_11 :
    botB2a1_odBoxOk 6 ⟨18, 20, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od6_12 :
    botB2a1_odBoxOk 6 ⟨20, 22, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od6_13 :
    botB2a1_odBoxOk 6 ⟨22, 24, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od6_14 :
    botB2a1_odBoxOk 6 ⟨24, 28, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od6_15 :
    botB2a1_odBoxOk 6 ⟨28, 32, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od6_16 :
    botB2a1_odBoxOk 6 ⟨32, 36, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od6_17 :
    botB2a1_odBoxOk 6 ⟨36, 38, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2a1_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a1_pPos botB2a1_pNeg
      botB2a1_pPosCol botB2a1_pNegCol 2585 2592 4750 5000 5000 6
      38 1 7 1 botB2a1_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od6_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2a1_od7_0 :
    botB2a1_odBoxOk 7 ⟨32, 33, 4, 30, 5, 1, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od7_1 :
    botB2a1_odBoxOk 7 ⟨33, 35, 4, 30, 7, 4, true⟩ = true := by
  decide +kernel
private theorem botB2a1_od7_2 :
    botB2a1_odBoxOk 7 ⟨35, 37, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od7_3 :
    botB2a1_odBoxOk 7 ⟨37, 39, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od7_4 :
    botB2a1_odBoxOk 7 ⟨39, 41, 4, 29, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od7_5 :
    botB2a1_odBoxOk 7 ⟨41, 45, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od7_6 :
    botB2a1_odBoxOk 7 ⟨45, 49, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od7_7 :
    botB2a1_odBoxOk 7 ⟨49, 53, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od7_8 :
    botB2a1_odBoxOk 7 ⟨53, 57, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od7_9 :
    botB2a1_odBoxOk 7 ⟨57, 65, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od7_10 :
    botB2a1_odBoxOk 7 ⟨65, 73, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od7_11 :
    botB2a1_odBoxOk 7 ⟨73, 81, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od7_12 :
    botB2a1_odBoxOk 7 ⟨81, 89, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od7_13 :
    botB2a1_odBoxOk 7 ⟨89, 97, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od7_14 :
    botB2a1_odBoxOk 7 ⟨97, 113, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od7_15 :
    botB2a1_odBoxOk 7 ⟨113, 129, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od7_16 :
    botB2a1_odBoxOk 7 ⟨129, 145, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2a1_od7_17 :
    botB2a1_odBoxOk 7 ⟨145, 152, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem botB2a1_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2a1_pPos botB2a1_pNeg
      botB2a1_pPosCol botB2a1_pNegCol 2585 2592 4750 5000 5000 7
      38 1 8 1 botB2a1_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2a1_od7_17 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
