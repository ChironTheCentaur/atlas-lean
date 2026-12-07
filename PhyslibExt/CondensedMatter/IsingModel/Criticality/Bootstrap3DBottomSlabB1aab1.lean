/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aab1Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aab1Odd0

/-!
# Mixed Odd Continuum (Final) for `[0.5170, 0.5184] × [0.5750, 0.6000]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10]` for `b1aab_1` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b1aab_1_od2_0 :
    b1aab_1_odBoxOk 2 ⟨192, 193, 64, 9, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od2_1 :
    b1aab_1_odBoxOk 2 ⟨193, 194, 64, 9, 9, 5, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od2_2 :
    b1aab_1_odBoxOk 2 ⟨97, 98, 32, 9, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od2_3 :
    b1aab_1_odBoxOk 2 ⟨49, 50, 16, 9, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od2_4 :
    b1aab_1_odBoxOk 2 ⟨25, 26, 8, 9, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od2_5 :
    b1aab_1_odBoxOk 2 ⟨13, 14, 4, 9, 7, 4, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od2_6 :
    b1aab_1_odBoxOk 2 ⟨14, 15, 4, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od2_7 :
    b1aab_1_odBoxOk 2 ⟨15, 16, 4, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od2_8 :
    b1aab_1_odBoxOk 2 ⟨16, 17, 4, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od2_9 :
    b1aab_1_odBoxOk 2 ⟨17, 18, 4, 8, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od2_10 :
    b1aab_1_odBoxOk 2 ⟨18, 19, 4, 8, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od2_11 :
    b1aab_1_odBoxOk 2 ⟨19, 21, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od2_12 :
    b1aab_1_odBoxOk 2 ⟨21, 23, 4, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od2_13 :
    b1aab_1_odBoxOk 2 ⟨23, 25, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od2_14 :
    b1aab_1_odBoxOk 2 ⟨25, 27, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od2_15 :
    b1aab_1_odBoxOk 2 ⟨27, 29, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od2_16 :
    b1aab_1_odBoxOk 2 ⟨29, 33, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od2_17 :
    b1aab_1_odBoxOk 2 ⟨33, 37, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od2_18 :
    b1aab_1_odBoxOk 2 ⟨37, 41, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od2_19 :
    b1aab_1_odBoxOk 2 ⟨41, 48, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od2_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1aab_1_pPos b1aab_1_pNeg
      b1aab_1_pPosCol b1aab_1_pNegCol 2585 2592 2875 3000 5000 2
      12 1 3 1 b1aab_1_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od2_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1aab_1_od3_0 :
    b1aab_1_odBoxOk 3 ⟨128, 129, 32, 8, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od3_1 :
    b1aab_1_odBoxOk 3 ⟨129, 130, 32, 8, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od3_2 :
    b1aab_1_odBoxOk 3 ⟨130, 131, 32, 8, 8, 5, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od3_3 :
    b1aab_1_odBoxOk 3 ⟨131, 133, 32, 8, 8, 5, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od3_4 :
    b1aab_1_odBoxOk 3 ⟨133, 137, 32, 8, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od3_5 :
    b1aab_1_odBoxOk 3 ⟨137, 141, 32, 8, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od3_6 :
    b1aab_1_odBoxOk 3 ⟨141, 149, 32, 8, 6, 4, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od3_7 :
    b1aab_1_odBoxOk 3 ⟨149, 157, 32, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od3_8 :
    b1aab_1_odBoxOk 3 ⟨157, 165, 32, 8, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od3_9 :
    b1aab_1_odBoxOk 3 ⟨165, 181, 32, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od3_10 :
    b1aab_1_odBoxOk 3 ⟨181, 197, 32, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od3_11 :
    b1aab_1_odBoxOk 3 ⟨197, 213, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od3_12 :
    b1aab_1_odBoxOk 3 ⟨213, 245, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od3_13 :
    b1aab_1_odBoxOk 3 ⟨245, 277, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od3_14 :
    b1aab_1_odBoxOk 3 ⟨277, 309, 32, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od3_15 :
    b1aab_1_odBoxOk 3 ⟨309, 341, 32, 3, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od3_16 :
    b1aab_1_odBoxOk 3 ⟨341, 384, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1aab_1_pPos b1aab_1_pNeg
      b1aab_1_pPosCol b1aab_1_pNegCol 2585 2592 2875 3000 5000 3
      12 1 4 1 b1aab_1_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od3_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1aab_1_od4_0 :
    b1aab_1_odBoxOk 4 ⟨40, 41, 8, 7, 6, 4, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od4_1 :
    b1aab_1_odBoxOk 4 ⟨41, 43, 8, 7, 5, 4, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od4_2 :
    b1aab_1_odBoxOk 4 ⟨43, 45, 8, 7, 5, 1, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od4_3 :
    b1aab_1_odBoxOk 4 ⟨45, 49, 8, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od4_4 :
    b1aab_1_odBoxOk 4 ⟨49, 53, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od4_5 :
    b1aab_1_odBoxOk 4 ⟨53, 57, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od4_6 :
    b1aab_1_odBoxOk 4 ⟨57, 65, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od4_7 :
    b1aab_1_odBoxOk 4 ⟨65, 73, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od4_8 :
    b1aab_1_odBoxOk 4 ⟨73, 81, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od4_9 :
    b1aab_1_odBoxOk 4 ⟨81, 96, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1aab_1_pPos b1aab_1_pNeg
      b1aab_1_pPosCol b1aab_1_pNegCol 2585 2592 2875 3000 5000 4
      12 1 5 1 b1aab_1_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od4_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1aab_1_od5_0 :
    b1aab_1_odBoxOk 5 ⟨12, 13, 2, 6, 5, 3, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od5_1 :
    b1aab_1_odBoxOk 5 ⟨13, 14, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od5_2 :
    b1aab_1_odBoxOk 5 ⟨14, 15, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od5_3 :
    b1aab_1_odBoxOk 5 ⟨15, 17, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od5_4 :
    b1aab_1_odBoxOk 5 ⟨17, 19, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od5_5 :
    b1aab_1_odBoxOk 5 ⟨19, 21, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od5_6 :
    b1aab_1_odBoxOk 5 ⟨21, 24, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1aab_1_pPos b1aab_1_pNeg
      b1aab_1_pPosCol b1aab_1_pNegCol 2585 2592 2875 3000 5000 5
      12 1 6 1 b1aab_1_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od5_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1aab_1_od6_0 :
    b1aab_1_odBoxOk 6 ⟨14, 15, 2, 5, 4, 3, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od6_1 :
    b1aab_1_odBoxOk 6 ⟨15, 16, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od6_2 :
    b1aab_1_odBoxOk 6 ⟨16, 17, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od6_3 :
    b1aab_1_odBoxOk 6 ⟨17, 19, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od6_4 :
    b1aab_1_odBoxOk 6 ⟨19, 21, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od6_5 :
    b1aab_1_odBoxOk 6 ⟨21, 24, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1aab_1_pPos b1aab_1_pNeg
      b1aab_1_pPosCol b1aab_1_pNegCol 2585 2592 2875 3000 5000 6
      12 1 7 1 b1aab_1_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od6_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1aab_1_od7_0 :
    b1aab_1_odBoxOk 7 ⟨16, 17, 2, 4, 3, 3, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od7_1 :
    b1aab_1_odBoxOk 7 ⟨17, 18, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od7_2 :
    b1aab_1_odBoxOk 7 ⟨9, 10, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od7_3 :
    b1aab_1_odBoxOk 7 ⟨10, 11, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od7_4 :
    b1aab_1_odBoxOk 7 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1aab_1_pPos b1aab_1_pNeg
      b1aab_1_pPosCol b1aab_1_pNegCol 2585 2592 2875 3000 5000 7
      12 1 8 1 b1aab_1_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od7_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1aab_1_od8_0 :
    b1aab_1_odBoxOk 8 ⟨18, 19, 2, 3, 3, 3, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od8_1 :
    b1aab_1_odBoxOk 8 ⟨19, 20, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od8_2 :
    b1aab_1_odBoxOk 8 ⟨10, 11, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od8_3 :
    b1aab_1_odBoxOk 8 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1aab_1_pPos b1aab_1_pNeg
      b1aab_1_pPosCol b1aab_1_pNegCol 2585 2592 2875 3000 5000 8
      12 1 9 1 b1aab_1_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od8_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1aab_1_od9_0 :
    b1aab_1_odBoxOk 9 ⟨20, 21, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od9_1 :
    b1aab_1_odBoxOk 9 ⟨21, 22, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od9_2 :
    b1aab_1_odBoxOk 9 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1aab_1_pPos b1aab_1_pNeg
      b1aab_1_pPosCol b1aab_1_pNegCol 2585 2592 2875 3000 5000 9
      12 1 10 1 b1aab_1_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od9_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1aab_1_od10_0 :
    b1aab_1_odBoxOk 10 ⟨22, 23, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
private theorem b1aab_1_od10_1 :
    b1aab_1_odBoxOk 10 ⟨23, 24, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b1aab_1_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1aab_1_pPos b1aab_1_pNeg
      b1aab_1_pPosCol b1aab_1_pNegCol 2585 2592 2875 3000 5000 10
      12 1 11 1 b1aab_1_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aab_1_od10_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1aab_1_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I b1aab_1_pPos b1aab_1_pNeg
      b1aab_1_pPosCol b1aab_1_pNegCol 2585 2592 2875 3000 5000
      12 1 b1aab_1_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact b1aab_1_od0_ok
  | 1 => exact b1aab_1_od1_ok
  | 2 => exact b1aab_1_od2_ok
  | 3 => exact b1aab_1_od3_ok
  | 4 => exact b1aab_1_od4_ok
  | 5 => exact b1aab_1_od5_ok
  | 6 => exact b1aab_1_od6_ok
  | 7 => exact b1aab_1_od7_ok
  | 8 => exact b1aab_1_od8_ok
  | 9 => exact b1aab_1_od9_ok
  | 10 => exact b1aab_1_od10_ok
  | _ + 11 => simp [b1aab_1_oddSpins] at hℓ

theorem b1aab_1_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2585 : ℝ) / 5000 ≤ ds) (hs1 : ds ≤ (2592 : ℝ) / 5000)
    (he0 : (2875 : ℝ) / 5000 ≤ de) (he1 : de ≤ (3000 : ℝ) / 5000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  b1aab_1_excluded_of_odd b1aab_1_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
