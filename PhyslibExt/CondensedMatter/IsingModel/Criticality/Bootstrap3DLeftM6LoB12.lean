/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB12Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB12Even
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB12Odd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6LoB12Odd1

/-!
# Mixed Odd Continuum (Final) for `[0.5145, 0.5170] x [0.8000, 0.8500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [11..18]` for `lm6LoB12` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6LoB12_od11_0 :
    lm6LoB12_odBoxOk 11 ⟨24, 25, 2, 8, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od11_1 :
    lm6LoB12_odBoxOk 11 ⟨25, 26, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od11_2 :
    lm6LoB12_odBoxOk 11 ⟨13, 14, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od11_3 :
    lm6LoB12_odBoxOk 11 ⟨14, 15, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od11_4 :
    lm6LoB12_odBoxOk 11 ⟨15, 16, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od11_5 :
    lm6LoB12_odBoxOk 11 ⟨16, 18, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od11_6 :
    lm6LoB12_odBoxOk 11 ⟨18, 20, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od11_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB12_pPos lm6LoB12_pNeg
      lm6LoB12_pPosCol lm6LoB12_pNegCol 1029 1034 1600 1700 2000 11
      20 1 12 1 lm6LoB12_od11_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od11_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoB12_od12_0 :
    lm6LoB12_odBoxOk 12 ⟨26, 27, 2, 7, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od12_1 :
    lm6LoB12_odBoxOk 12 ⟨27, 28, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od12_2 :
    lm6LoB12_odBoxOk 12 ⟨14, 15, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od12_3 :
    lm6LoB12_odBoxOk 12 ⟨15, 16, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od12_4 :
    lm6LoB12_odBoxOk 12 ⟨16, 18, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od12_5 :
    lm6LoB12_odBoxOk 12 ⟨18, 20, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od12_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB12_pPos lm6LoB12_pNeg
      lm6LoB12_pPosCol lm6LoB12_pNegCol 1029 1034 1600 1700 2000 12
      20 1 13 1 lm6LoB12_od12_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od12_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od12_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od12_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od12_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od12_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od12_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoB12_od13_0 :
    lm6LoB12_odBoxOk 13 ⟨28, 29, 2, 6, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od13_1 :
    lm6LoB12_odBoxOk 13 ⟨29, 30, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od13_2 :
    lm6LoB12_odBoxOk 13 ⟨15, 16, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od13_3 :
    lm6LoB12_odBoxOk 13 ⟨16, 17, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od13_4 :
    lm6LoB12_odBoxOk 13 ⟨17, 19, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od13_5 :
    lm6LoB12_odBoxOk 13 ⟨19, 20, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od13_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB12_pPos lm6LoB12_pNeg
      lm6LoB12_pPosCol lm6LoB12_pNegCol 1029 1034 1600 1700 2000 13
      20 1 14 1 lm6LoB12_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od13_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoB12_od14_0 :
    lm6LoB12_odBoxOk 14 ⟨30, 31, 2, 5, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od14_1 :
    lm6LoB12_odBoxOk 14 ⟨31, 32, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od14_2 :
    lm6LoB12_odBoxOk 14 ⟨16, 17, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od14_3 :
    lm6LoB12_odBoxOk 14 ⟨17, 19, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od14_4 :
    lm6LoB12_odBoxOk 14 ⟨19, 20, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od14_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB12_pPos lm6LoB12_pNeg
      lm6LoB12_pPosCol lm6LoB12_pNegCol 1029 1034 1600 1700 2000 14
      20 1 15 1 lm6LoB12_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od14_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoB12_od15_0 :
    lm6LoB12_odBoxOk 15 ⟨32, 33, 2, 4, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od15_1 :
    lm6LoB12_odBoxOk 15 ⟨33, 34, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od15_2 :
    lm6LoB12_odBoxOk 15 ⟨17, 18, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od15_3 :
    lm6LoB12_odBoxOk 15 ⟨18, 20, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od15_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB12_pPos lm6LoB12_pNeg
      lm6LoB12_pPosCol lm6LoB12_pNegCol 1029 1034 1600 1700 2000 15
      20 1 16 1 lm6LoB12_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od15_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoB12_od16_0 :
    lm6LoB12_odBoxOk 16 ⟨34, 35, 2, 3, 3, 3, true⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od16_1 :
    lm6LoB12_odBoxOk 16 ⟨35, 36, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od16_2 :
    lm6LoB12_odBoxOk 16 ⟨18, 19, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od16_3 :
    lm6LoB12_odBoxOk 16 ⟨19, 20, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od16_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB12_pPos lm6LoB12_pNeg
      lm6LoB12_pPosCol lm6LoB12_pNegCol 1029 1034 1600 1700 2000 16
      20 1 17 1 lm6LoB12_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od16_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoB12_od17_0 :
    lm6LoB12_odBoxOk 17 ⟨36, 37, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od17_1 :
    lm6LoB12_odBoxOk 17 ⟨37, 38, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od17_2 :
    lm6LoB12_odBoxOk 17 ⟨19, 20, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od17_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB12_pPos lm6LoB12_pNeg
      lm6LoB12_pPosCol lm6LoB12_pNegCol 1029 1034 1600 1700 2000 17
      20 1 18 1 lm6LoB12_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od17_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoB12_od18_0 :
    lm6LoB12_odBoxOk 18 ⟨38, 39, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od18_1 :
    lm6LoB12_odBoxOk 18 ⟨39, 40, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6LoB12_od18_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6LoB12_pPos lm6LoB12_pNeg
      lm6LoB12_pPosCol lm6LoB12_pNegCol 1029 1034 1600 1700 2000 18
      20 1 19 1 lm6LoB12_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6LoB12_od18_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6LoB12_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      lm6LoB12_pPos lm6LoB12_pNeg
      lm6LoB12_pPosCol lm6LoB12_pNegCol 1029 1034 1600 1700 2000
      20 1 lm6LoB12_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm6LoB12_od0_ok
  | 1 => exact lm6LoB12_od1_ok
  | 2 => exact lm6LoB12_od2_ok
  | 3 => exact lm6LoB12_od3_ok
  | 4 => exact lm6LoB12_od4_ok
  | 5 => exact lm6LoB12_od5_ok
  | 6 => exact lm6LoB12_od6_ok
  | 7 => exact lm6LoB12_od7_ok
  | 8 => exact lm6LoB12_od8_ok
  | 9 => exact lm6LoB12_od9_ok
  | 10 => exact lm6LoB12_od10_ok
  | 11 => exact lm6LoB12_od11_ok
  | 12 => exact lm6LoB12_od12_ok
  | 13 => exact lm6LoB12_od13_ok
  | 14 => exact lm6LoB12_od14_ok
  | 15 => exact lm6LoB12_od15_ok
  | 16 => exact lm6LoB12_od16_ok
  | 17 => exact lm6LoB12_od17_ok
  | 18 => exact lm6LoB12_od18_ok
  | _ + 19 => simp [lm6LoB12_oddSpins] at hℓ

theorem lm6LoB12_excluded.{u, v} {ds de : ℝ}
    (hs0 : (1029 : ℝ) / 2000 ≤ ds) (hs1 : ds ≤ (1034 : ℝ) / 2000)
    (he0 : (1600 : ℝ) / 2000 ≤ de) (he1 : de ≤ (1700 : ℝ) / 2000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  lm6LoB12_excluded_of_cont
    lm6LoB12_even_ok
    lm6LoB12_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
