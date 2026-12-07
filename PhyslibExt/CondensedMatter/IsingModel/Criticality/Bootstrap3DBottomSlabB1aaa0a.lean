/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1aaa0aCore

/-!
# Mixed Odd Continuum (Final) for `[0.5170, 0.5184] × [0.5000, 0.5050]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..12]` for `b1aaa_0a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b1aaa_0a_od0_0 :
    b1aaa_0a_odBoxOk 0 ⟨12, 13, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od0_1 :
    b1aaa_0a_odBoxOk 0 ⟨13, 14, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od0_2 :
    b1aaa_0a_odBoxOk 0 ⟨14, 15, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od0_3 :
    b1aaa_0a_odBoxOk 0 ⟨15, 16, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od0_4 :
    b1aaa_0a_odBoxOk 0 ⟨16, 17, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od0_5 :
    b1aaa_0a_odBoxOk 0 ⟨17, 18, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od0_6 :
    b1aaa_0a_odBoxOk 0 ⟨9, 10, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od0_7 :
    b1aaa_0a_odBoxOk 0 ⟨10, 11, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od0_8 :
    b1aaa_0a_odBoxOk 0 ⟨11, 12, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od0_9 :
    b1aaa_0a_odBoxOk 0 ⟨12, 13, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od0_10 :
    b1aaa_0a_odBoxOk 0 ⟨13, 14, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od0_11 :
    b1aaa_0a_odBoxOk 0 ⟨7, 8, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od0_12 :
    b1aaa_0a_odBoxOk 0 ⟨8, 9, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od0_13 :
    b1aaa_0a_odBoxOk 0 ⟨9, 10, 1, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od0_14 :
    b1aaa_0a_odBoxOk 0 ⟨10, 11, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od0_15 :
    b1aaa_0a_odBoxOk 0 ⟨11, 13, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od0_16 :
    b1aaa_0a_odBoxOk 0 ⟨13, 14, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od0_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I b1aaa_0a_pPos b1aaa_0a_pNeg
      b1aaa_0a_pPosCol b1aaa_0a_pNegCol 2585 2592 2500 2525 5000 0
      14 1 3 1 b1aaa_0a_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od0_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1aaa_0a_od1_0 :
    b1aaa_0a_odBoxOk 1 ⟨16, 17, 8, 12, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_1 :
    b1aaa_0a_odBoxOk 1 ⟨17, 18, 8, 12, 7, 4, true⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_2 :
    b1aaa_0a_odBoxOk 1 ⟨18, 19, 8, 12, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_3 :
    b1aaa_0a_odBoxOk 1 ⟨19, 20, 8, 12, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_4 :
    b1aaa_0a_odBoxOk 1 ⟨20, 21, 8, 12, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_5 :
    b1aaa_0a_odBoxOk 1 ⟨21, 22, 8, 12, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_6 :
    b1aaa_0a_odBoxOk 1 ⟨22, 23, 8, 12, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_7 :
    b1aaa_0a_odBoxOk 1 ⟨23, 24, 8, 12, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_8 :
    b1aaa_0a_odBoxOk 1 ⟨24, 25, 8, 11, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_9 :
    b1aaa_0a_odBoxOk 1 ⟨25, 26, 8, 11, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_10 :
    b1aaa_0a_odBoxOk 1 ⟨26, 27, 8, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_11 :
    b1aaa_0a_odBoxOk 1 ⟨27, 29, 8, 11, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_12 :
    b1aaa_0a_odBoxOk 1 ⟨29, 31, 8, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_13 :
    b1aaa_0a_odBoxOk 1 ⟨31, 33, 8, 11, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_14 :
    b1aaa_0a_odBoxOk 1 ⟨33, 35, 8, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_15 :
    b1aaa_0a_odBoxOk 1 ⟨35, 37, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_16 :
    b1aaa_0a_odBoxOk 1 ⟨37, 41, 8, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_17 :
    b1aaa_0a_odBoxOk 1 ⟨41, 45, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_18 :
    b1aaa_0a_odBoxOk 1 ⟨45, 49, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_19 :
    b1aaa_0a_odBoxOk 1 ⟨49, 53, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_20 :
    b1aaa_0a_odBoxOk 1 ⟨53, 57, 8, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_21 :
    b1aaa_0a_odBoxOk 1 ⟨57, 65, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_22 :
    b1aaa_0a_odBoxOk 1 ⟨65, 73, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_23 :
    b1aaa_0a_odBoxOk 1 ⟨73, 81, 8, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_24 :
    b1aaa_0a_odBoxOk 1 ⟨81, 89, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_25 :
    b1aaa_0a_odBoxOk 1 ⟨89, 97, 8, 3, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_26 :
    b1aaa_0a_odBoxOk 1 ⟨97, 112, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od1_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I b1aaa_0a_pPos b1aaa_0a_pNeg
      b1aaa_0a_pPosCol b1aaa_0a_pNegCol 2585 2592 2500 2525 5000 1
      14 1 2 1 b1aaa_0a_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od1_26 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1aaa_0a_od2_0 :
    b1aaa_0a_odBoxOk 2 ⟨24, 25, 8, 11, 7, 4, true⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od2_1 :
    b1aaa_0a_odBoxOk 2 ⟨25, 26, 8, 11, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od2_2 :
    b1aaa_0a_odBoxOk 2 ⟨13, 14, 4, 11, 6, 4, true⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od2_3 :
    b1aaa_0a_odBoxOk 2 ⟨14, 15, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od2_4 :
    b1aaa_0a_odBoxOk 2 ⟨15, 16, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od2_5 :
    b1aaa_0a_odBoxOk 2 ⟨16, 17, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od2_6 :
    b1aaa_0a_odBoxOk 2 ⟨17, 18, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od2_7 :
    b1aaa_0a_odBoxOk 2 ⟨9, 10, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od2_8 :
    b1aaa_0a_odBoxOk 2 ⟨10, 11, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od2_9 :
    b1aaa_0a_odBoxOk 2 ⟨11, 12, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od2_10 :
    b1aaa_0a_odBoxOk 2 ⟨12, 13, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od2_11 :
    b1aaa_0a_odBoxOk 2 ⟨13, 14, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od2_12 :
    b1aaa_0a_odBoxOk 2 ⟨7, 8, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od2_13 :
    b1aaa_0a_odBoxOk 2 ⟨8, 9, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od2_14 :
    b1aaa_0a_odBoxOk 2 ⟨9, 10, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od2_15 :
    b1aaa_0a_odBoxOk 2 ⟨10, 11, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od2_16 :
    b1aaa_0a_odBoxOk 2 ⟨11, 13, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od2_17 :
    b1aaa_0a_odBoxOk 2 ⟨13, 14, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od2_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I b1aaa_0a_pPos b1aaa_0a_pNeg
      b1aaa_0a_pPosCol b1aaa_0a_pNegCol 2585 2592 2500 2525 5000 2
      14 1 3 1 b1aaa_0a_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od2_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1aaa_0a_od3_0 :
    b1aaa_0a_odBoxOk 3 ⟨32, 33, 8, 10, 6, 4, true⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od3_1 :
    b1aaa_0a_odBoxOk 3 ⟨33, 35, 8, 10, 8, 4, true⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od3_2 :
    b1aaa_0a_odBoxOk 3 ⟨35, 37, 8, 10, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od3_3 :
    b1aaa_0a_odBoxOk 3 ⟨37, 39, 8, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od3_4 :
    b1aaa_0a_odBoxOk 3 ⟨39, 41, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od3_5 :
    b1aaa_0a_odBoxOk 3 ⟨41, 43, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od3_6 :
    b1aaa_0a_odBoxOk 3 ⟨43, 47, 8, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od3_7 :
    b1aaa_0a_odBoxOk 3 ⟨47, 51, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od3_8 :
    b1aaa_0a_odBoxOk 3 ⟨51, 55, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od3_9 :
    b1aaa_0a_odBoxOk 3 ⟨55, 59, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od3_10 :
    b1aaa_0a_odBoxOk 3 ⟨59, 67, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od3_11 :
    b1aaa_0a_odBoxOk 3 ⟨67, 75, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od3_12 :
    b1aaa_0a_odBoxOk 3 ⟨75, 83, 8, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od3_13 :
    b1aaa_0a_odBoxOk 3 ⟨83, 91, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od3_14 :
    b1aaa_0a_odBoxOk 3 ⟨91, 99, 8, 3, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od3_15 :
    b1aaa_0a_odBoxOk 3 ⟨99, 112, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od3_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I b1aaa_0a_pPos b1aaa_0a_pNeg
      b1aaa_0a_pPosCol b1aaa_0a_pNegCol 2585 2592 2500 2525 5000 3
      14 1 4 1 b1aaa_0a_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od3_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1aaa_0a_od4_0 :
    b1aaa_0a_odBoxOk 4 ⟨20, 21, 4, 9, 5, 3, true⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od4_1 :
    b1aaa_0a_odBoxOk 4 ⟨21, 23, 4, 9, 6, 3, true⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od4_2 :
    b1aaa_0a_odBoxOk 4 ⟨23, 25, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od4_3 :
    b1aaa_0a_odBoxOk 4 ⟨25, 27, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od4_4 :
    b1aaa_0a_odBoxOk 4 ⟨27, 29, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od4_5 :
    b1aaa_0a_odBoxOk 4 ⟨29, 31, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od4_6 :
    b1aaa_0a_odBoxOk 4 ⟨31, 35, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od4_7 :
    b1aaa_0a_odBoxOk 4 ⟨35, 39, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od4_8 :
    b1aaa_0a_odBoxOk 4 ⟨39, 43, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od4_9 :
    b1aaa_0a_odBoxOk 4 ⟨43, 47, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od4_10 :
    b1aaa_0a_odBoxOk 4 ⟨47, 55, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od4_11 :
    b1aaa_0a_odBoxOk 4 ⟨55, 56, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od4_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I b1aaa_0a_pPos b1aaa_0a_pNeg
      b1aaa_0a_pPosCol b1aaa_0a_pNegCol 2585 2592 2500 2525 5000 4
      14 1 5 1 b1aaa_0a_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od4_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1aaa_0a_od5_0 :
    b1aaa_0a_odBoxOk 5 ⟨24, 25, 4, 8, 4, 3, true⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od5_1 :
    b1aaa_0a_odBoxOk 5 ⟨25, 27, 4, 8, 5, 3, true⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od5_2 :
    b1aaa_0a_odBoxOk 5 ⟨27, 29, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od5_3 :
    b1aaa_0a_odBoxOk 5 ⟨29, 31, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od5_4 :
    b1aaa_0a_odBoxOk 5 ⟨31, 33, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od5_5 :
    b1aaa_0a_odBoxOk 5 ⟨33, 37, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od5_6 :
    b1aaa_0a_odBoxOk 5 ⟨37, 41, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od5_7 :
    b1aaa_0a_odBoxOk 5 ⟨41, 45, 4, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od5_8 :
    b1aaa_0a_odBoxOk 5 ⟨45, 49, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od5_9 :
    b1aaa_0a_odBoxOk 5 ⟨49, 56, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od5_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I b1aaa_0a_pPos b1aaa_0a_pNeg
      b1aaa_0a_pPosCol b1aaa_0a_pNegCol 2585 2592 2500 2525 5000 5
      14 1 6 1 b1aaa_0a_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od5_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od5_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od5_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1aaa_0a_od6_0 :
    b1aaa_0a_odBoxOk 6 ⟨14, 15, 2, 7, 4, 3, true⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od6_1 :
    b1aaa_0a_odBoxOk 6 ⟨15, 16, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od6_2 :
    b1aaa_0a_odBoxOk 6 ⟨16, 17, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od6_3 :
    b1aaa_0a_odBoxOk 6 ⟨17, 19, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od6_4 :
    b1aaa_0a_odBoxOk 6 ⟨19, 21, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od6_5 :
    b1aaa_0a_odBoxOk 6 ⟨21, 23, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od6_6 :
    b1aaa_0a_odBoxOk 6 ⟨23, 25, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od6_7 :
    b1aaa_0a_odBoxOk 6 ⟨25, 28, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od6_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I b1aaa_0a_pPos b1aaa_0a_pNeg
      b1aaa_0a_pPosCol b1aaa_0a_pNegCol 2585 2592 2500 2525 5000 6
      14 1 7 1 b1aaa_0a_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od6_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1aaa_0a_od7_0 :
    b1aaa_0a_odBoxOk 7 ⟨16, 17, 2, 6, 4, 3, true⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od7_1 :
    b1aaa_0a_odBoxOk 7 ⟨17, 18, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od7_2 :
    b1aaa_0a_odBoxOk 7 ⟨18, 19, 2, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od7_3 :
    b1aaa_0a_odBoxOk 7 ⟨19, 21, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od7_4 :
    b1aaa_0a_odBoxOk 7 ⟨21, 23, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od7_5 :
    b1aaa_0a_odBoxOk 7 ⟨23, 25, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od7_6 :
    b1aaa_0a_odBoxOk 7 ⟨25, 28, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od7_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I b1aaa_0a_pPos b1aaa_0a_pNeg
      b1aaa_0a_pPosCol b1aaa_0a_pNegCol 2585 2592 2500 2525 5000 7
      14 1 8 1 b1aaa_0a_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od7_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1aaa_0a_od8_0 :
    b1aaa_0a_odBoxOk 8 ⟨18, 19, 2, 5, 4, 3, true⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od8_1 :
    b1aaa_0a_odBoxOk 8 ⟨19, 20, 2, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od8_2 :
    b1aaa_0a_odBoxOk 8 ⟨10, 11, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od8_3 :
    b1aaa_0a_odBoxOk 8 ⟨11, 12, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od8_4 :
    b1aaa_0a_odBoxOk 8 ⟨12, 13, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od8_5 :
    b1aaa_0a_odBoxOk 8 ⟨13, 14, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od8_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I b1aaa_0a_pPos b1aaa_0a_pNeg
      b1aaa_0a_pPosCol b1aaa_0a_pNegCol 2585 2592 2500 2525 5000 8
      14 1 9 1 b1aaa_0a_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od8_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1aaa_0a_od9_0 :
    b1aaa_0a_odBoxOk 9 ⟨20, 21, 2, 4, 3, 3, true⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od9_1 :
    b1aaa_0a_odBoxOk 9 ⟨21, 22, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od9_2 :
    b1aaa_0a_odBoxOk 9 ⟨11, 12, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od9_3 :
    b1aaa_0a_odBoxOk 9 ⟨12, 13, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od9_4 :
    b1aaa_0a_odBoxOk 9 ⟨13, 14, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od9_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I b1aaa_0a_pPos b1aaa_0a_pNeg
      b1aaa_0a_pPosCol b1aaa_0a_pNegCol 2585 2592 2500 2525 5000 9
      14 1 10 1 b1aaa_0a_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od9_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1aaa_0a_od10_0 :
    b1aaa_0a_odBoxOk 10 ⟨22, 23, 2, 3, 3, 3, true⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od10_1 :
    b1aaa_0a_odBoxOk 10 ⟨23, 24, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od10_2 :
    b1aaa_0a_odBoxOk 10 ⟨12, 13, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od10_3 :
    b1aaa_0a_odBoxOk 10 ⟨13, 14, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od10_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I b1aaa_0a_pPos b1aaa_0a_pNeg
      b1aaa_0a_pPosCol b1aaa_0a_pNegCol 2585 2592 2500 2525 5000 10
      14 1 11 1 b1aaa_0a_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od10_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1aaa_0a_od11_0 :
    b1aaa_0a_odBoxOk 11 ⟨24, 25, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od11_1 :
    b1aaa_0a_odBoxOk 11 ⟨25, 26, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od11_2 :
    b1aaa_0a_odBoxOk 11 ⟨13, 14, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od11_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I b1aaa_0a_pPos b1aaa_0a_pNeg
      b1aaa_0a_pPosCol b1aaa_0a_pNegCol 2585 2592 2500 2525 5000 11
      14 1 12 1 b1aaa_0a_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od11_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1aaa_0a_od12_0 :
    b1aaa_0a_odBoxOk 12 ⟨26, 27, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od12_1 :
    b1aaa_0a_odBoxOk 12 ⟨27, 28, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b1aaa_0a_od12_ok :
    checkOddSpinBoxesFast s20_scale 9 s20_sqrt2I b1aaa_0a_pPos b1aaa_0a_pNeg
      b1aaa_0a_pPosCol b1aaa_0a_pNegCol 2585 2592 2500 2525 5000 12
      14 1 13 1 b1aaa_0a_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1aaa_0a_od12_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1aaa_0a_odd_ok :
    checkOddContinuumFast s20_scale 9 s20_sqrt2I b1aaa_0a_pPos b1aaa_0a_pNeg
      b1aaa_0a_pPosCol b1aaa_0a_pNegCol 2585 2592 2500 2525 5000
      14 1 b1aaa_0a_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact b1aaa_0a_od0_ok
  | 1 => exact b1aaa_0a_od1_ok
  | 2 => exact b1aaa_0a_od2_ok
  | 3 => exact b1aaa_0a_od3_ok
  | 4 => exact b1aaa_0a_od4_ok
  | 5 => exact b1aaa_0a_od5_ok
  | 6 => exact b1aaa_0a_od6_ok
  | 7 => exact b1aaa_0a_od7_ok
  | 8 => exact b1aaa_0a_od8_ok
  | 9 => exact b1aaa_0a_od9_ok
  | 10 => exact b1aaa_0a_od10_ok
  | 11 => exact b1aaa_0a_od11_ok
  | 12 => exact b1aaa_0a_od12_ok
  | _ + 13 => simp [b1aaa_0a_oddSpins] at hℓ

theorem b1aaa_0a_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2585 : ℝ) / 5000 ≤ ds) (hs1 : ds ≤ (2592 : ℝ) / 5000)
    (he0 : (2500 : ℝ) / 5000 ≤ de) (he1 : de ≤ (2525 : ℝ) / 5000) :
    ¬ isingMixedODE.{u, v} 9 (by decide) ds de :=
  b1aaa_0a_excluded_of_odd b1aaa_0a_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
