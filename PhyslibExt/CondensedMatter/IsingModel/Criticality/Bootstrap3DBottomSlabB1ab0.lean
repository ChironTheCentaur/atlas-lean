/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1ab0Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB1ab0Odd0

/-!
# Mixed Odd Continuum (Final) for `[0.5170, 0.5184] × [0.6000, 0.6250]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3, 4, 5, 6, 7, 8, 9, 10]` for `b1ab_0` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b1ab_0_od3_0 :
    b1ab_0_odBoxOk 3 ⟨64, 65, 16, 8, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od3_1 :
    b1ab_0_odBoxOk 3 ⟨65, 67, 16, 8, 7, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od3_2 :
    b1ab_0_odBoxOk 3 ⟨67, 69, 16, 8, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od3_3 :
    b1ab_0_odBoxOk 3 ⟨69, 73, 16, 8, 7, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od3_4 :
    b1ab_0_odBoxOk 3 ⟨73, 77, 16, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od3_5 :
    b1ab_0_odBoxOk 3 ⟨77, 81, 16, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od3_6 :
    b1ab_0_odBoxOk 3 ⟨81, 85, 16, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od3_7 :
    b1ab_0_odBoxOk 3 ⟨85, 93, 16, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od3_8 :
    b1ab_0_odBoxOk 3 ⟨93, 101, 16, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od3_9 :
    b1ab_0_odBoxOk 3 ⟨101, 109, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od3_10 :
    b1ab_0_odBoxOk 3 ⟨109, 125, 16, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od3_11 :
    b1ab_0_odBoxOk 3 ⟨125, 141, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od3_12 :
    b1ab_0_odBoxOk 3 ⟨141, 157, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od3_13 :
    b1ab_0_odBoxOk 3 ⟨157, 173, 16, 3, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od3_14 :
    b1ab_0_odBoxOk 3 ⟨173, 192, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od3_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_0_pPos b1ab_0_pNeg
      b1ab_0_pPosCol b1ab_0_pNegCol 2585 2592 3000 3125 5000 3
      12 1 4 1 b1ab_0_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od3_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_0_od4_0 :
    b1ab_0_odBoxOk 4 ⟨80, 81, 16, 7, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od4_1 :
    b1ab_0_odBoxOk 4 ⟨81, 83, 16, 7, 7, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od4_2 :
    b1ab_0_odBoxOk 4 ⟨83, 85, 16, 7, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od4_3 :
    b1ab_0_odBoxOk 4 ⟨85, 89, 16, 7, 6, 1, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od4_4 :
    b1ab_0_odBoxOk 4 ⟨89, 93, 16, 7, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od4_5 :
    b1ab_0_odBoxOk 4 ⟨93, 101, 16, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od4_6 :
    b1ab_0_odBoxOk 4 ⟨101, 109, 16, 6, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od4_7 :
    b1ab_0_odBoxOk 4 ⟨109, 117, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od4_8 :
    b1ab_0_odBoxOk 4 ⟨117, 133, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od4_9 :
    b1ab_0_odBoxOk 4 ⟨133, 149, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od4_10 :
    b1ab_0_odBoxOk 4 ⟨149, 165, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od4_11 :
    b1ab_0_odBoxOk 4 ⟨165, 192, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od4_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_0_pPos b1ab_0_pNeg
      b1ab_0_pPosCol b1ab_0_pNegCol 2585 2592 3000 3125 5000 4
      12 1 5 1 b1ab_0_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od4_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_0_od5_0 :
    b1ab_0_odBoxOk 5 ⟨24, 25, 4, 6, 4, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od5_1 :
    b1ab_0_odBoxOk 5 ⟨25, 27, 4, 6, 5, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od5_2 :
    b1ab_0_odBoxOk 5 ⟨27, 29, 4, 6, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od5_3 :
    b1ab_0_odBoxOk 5 ⟨29, 31, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od5_4 :
    b1ab_0_odBoxOk 5 ⟨31, 35, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od5_5 :
    b1ab_0_odBoxOk 5 ⟨35, 39, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od5_6 :
    b1ab_0_odBoxOk 5 ⟨39, 43, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od5_7 :
    b1ab_0_odBoxOk 5 ⟨43, 48, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od5_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_0_pPos b1ab_0_pNeg
      b1ab_0_pPosCol b1ab_0_pNegCol 2585 2592 3000 3125 5000 5
      12 1 6 1 b1ab_0_od5_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od5_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od5_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od5_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od5_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od5_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od5_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od5_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od5_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_0_od6_0 :
    b1ab_0_odBoxOk 6 ⟨14, 15, 2, 5, 5, 4, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od6_1 :
    b1ab_0_odBoxOk 6 ⟨15, 16, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od6_2 :
    b1ab_0_odBoxOk 6 ⟨16, 17, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od6_3 :
    b1ab_0_odBoxOk 6 ⟨17, 19, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od6_4 :
    b1ab_0_odBoxOk 6 ⟨19, 21, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od6_5 :
    b1ab_0_odBoxOk 6 ⟨21, 24, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od6_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_0_pPos b1ab_0_pNeg
      b1ab_0_pPosCol b1ab_0_pNegCol 2585 2592 3000 3125 5000 6
      12 1 7 1 b1ab_0_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od6_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_0_od7_0 :
    b1ab_0_odBoxOk 7 ⟨16, 17, 2, 4, 4, 3, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od7_1 :
    b1ab_0_odBoxOk 7 ⟨17, 18, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od7_2 :
    b1ab_0_odBoxOk 7 ⟨9, 10, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od7_3 :
    b1ab_0_odBoxOk 7 ⟨10, 11, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od7_4 :
    b1ab_0_odBoxOk 7 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od7_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_0_pPos b1ab_0_pNeg
      b1ab_0_pPosCol b1ab_0_pNegCol 2585 2592 3000 3125 5000 7
      12 1 8 1 b1ab_0_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od7_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_0_od8_0 :
    b1ab_0_odBoxOk 8 ⟨18, 19, 2, 3, 3, 3, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od8_1 :
    b1ab_0_odBoxOk 8 ⟨19, 20, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od8_2 :
    b1ab_0_odBoxOk 8 ⟨10, 11, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od8_3 :
    b1ab_0_odBoxOk 8 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od8_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_0_pPos b1ab_0_pNeg
      b1ab_0_pPosCol b1ab_0_pNegCol 2585 2592 3000 3125 5000 8
      12 1 9 1 b1ab_0_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od8_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_0_od9_0 :
    b1ab_0_odBoxOk 9 ⟨20, 21, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od9_1 :
    b1ab_0_odBoxOk 9 ⟨21, 22, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od9_2 :
    b1ab_0_odBoxOk 9 ⟨11, 12, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od9_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_0_pPos b1ab_0_pNeg
      b1ab_0_pPosCol b1ab_0_pNegCol 2585 2592 3000 3125 5000 9
      12 1 10 1 b1ab_0_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od9_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_0_od10_0 :
    b1ab_0_odBoxOk 10 ⟨22, 23, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
private theorem b1ab_0_od10_1 :
    b1ab_0_odBoxOk 10 ⟨23, 24, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b1ab_0_od10_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I b1ab_0_pPos b1ab_0_pNeg
      b1ab_0_pPosCol b1ab_0_pNegCol 2585 2592 3000 3125 5000 10
      12 1 11 1 b1ab_0_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b1ab_0_od10_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b1ab_0_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I b1ab_0_pPos b1ab_0_pNeg
      b1ab_0_pPosCol b1ab_0_pNegCol 2585 2592 3000 3125 5000
      12 1 b1ab_0_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact b1ab_0_od0_ok
  | 1 => exact b1ab_0_od1_ok
  | 2 => exact b1ab_0_od2_ok
  | 3 => exact b1ab_0_od3_ok
  | 4 => exact b1ab_0_od4_ok
  | 5 => exact b1ab_0_od5_ok
  | 6 => exact b1ab_0_od6_ok
  | 7 => exact b1ab_0_od7_ok
  | 8 => exact b1ab_0_od8_ok
  | 9 => exact b1ab_0_od9_ok
  | 10 => exact b1ab_0_od10_ok
  | _ + 11 => simp [b1ab_0_oddSpins] at hℓ

theorem b1ab_0_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2585 : ℝ) / 5000 ≤ ds) (hs1 : ds ≤ (2592 : ℝ) / 5000)
    (he0 : (3000 : ℝ) / 5000 ≤ de) (he1 : de ≤ (3125 : ℝ) / 5000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  b1ab_0_excluded_of_odd b1ab_0_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
