/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbbbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbbbCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbbbEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbbbOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi03bbbbOdd1

/-!
# Mixed Odd Continuum (Final) for `[0.5005, 0.5015] x [1.084375, 1.087187]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [30..38]` for `lm1Hi03bbbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi03bbbb_od30_0 :
    lm1Hi03bbbb_odBoxOk 30 ⟨62, 63, 2, 9, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od30_1 :
    lm1Hi03bbbb_odBoxOk 30 ⟨63, 64, 2, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od30_2 :
    lm1Hi03bbbb_odBoxOk 30 ⟨32, 33, 1, 8, 8, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od30_3 :
    lm1Hi03bbbb_odBoxOk 30 ⟨33, 34, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od30_4 :
    lm1Hi03bbbb_odBoxOk 30 ⟨34, 35, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od30_5 :
    lm1Hi03bbbb_odBoxOk 30 ⟨35, 37, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od30_6 :
    lm1Hi03bbbb_odBoxOk 30 ⟨74, 77, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od30_7 :
    lm1Hi03bbbb_odBoxOk 30 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od30_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbbb_pPos lm1Hi03bbbb_pNeg
      lm1Hi03bbbb_pPosCol lm1Hi03bbbb_pNegCol 8008 8024 17350 17395 16000 30
      40 1 31 1 lm1Hi03bbbb_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od30_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi03bbbb_od31_0 :
    lm1Hi03bbbb_odBoxOk 31 ⟨64, 65, 2, 8, 7, 0, true⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od31_1 :
    lm1Hi03bbbb_odBoxOk 31 ⟨65, 66, 2, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od31_2 :
    lm1Hi03bbbb_odBoxOk 31 ⟨66, 67, 2, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od31_3 :
    lm1Hi03bbbb_odBoxOk 31 ⟨67, 69, 2, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od31_4 :
    lm1Hi03bbbb_odBoxOk 31 ⟨69, 71, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od31_5 :
    lm1Hi03bbbb_odBoxOk 31 ⟨71, 73, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od31_6 :
    lm1Hi03bbbb_odBoxOk 31 ⟨73, 77, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od31_7 :
    lm1Hi03bbbb_odBoxOk 31 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od31_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbbb_pPos lm1Hi03bbbb_pNeg
      lm1Hi03bbbb_pPosCol lm1Hi03bbbb_pNegCol 8008 8024 17350 17395 16000 31
      40 1 32 1 lm1Hi03bbbb_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od31_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi03bbbb_od32_0 :
    lm1Hi03bbbb_odBoxOk 32 ⟨66, 67, 2, 7, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od32_1 :
    lm1Hi03bbbb_odBoxOk 32 ⟨67, 68, 2, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od32_2 :
    lm1Hi03bbbb_odBoxOk 32 ⟨34, 35, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od32_3 :
    lm1Hi03bbbb_odBoxOk 32 ⟨35, 36, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od32_4 :
    lm1Hi03bbbb_odBoxOk 32 ⟨36, 37, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od32_5 :
    lm1Hi03bbbb_odBoxOk 32 ⟨37, 39, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od32_6 :
    lm1Hi03bbbb_odBoxOk 32 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od32_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbbb_pPos lm1Hi03bbbb_pNeg
      lm1Hi03bbbb_pPosCol lm1Hi03bbbb_pNegCol 8008 8024 17350 17395 16000 32
      40 1 33 1 lm1Hi03bbbb_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od32_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi03bbbb_od33_0 :
    lm1Hi03bbbb_odBoxOk 33 ⟨68, 69, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od33_1 :
    lm1Hi03bbbb_odBoxOk 33 ⟨69, 70, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od33_2 :
    lm1Hi03bbbb_odBoxOk 33 ⟨70, 71, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od33_3 :
    lm1Hi03bbbb_odBoxOk 33 ⟨71, 73, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od33_4 :
    lm1Hi03bbbb_odBoxOk 33 ⟨73, 75, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od33_5 :
    lm1Hi03bbbb_odBoxOk 33 ⟨75, 79, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od33_6 :
    lm1Hi03bbbb_odBoxOk 33 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od33_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbbb_pPos lm1Hi03bbbb_pNeg
      lm1Hi03bbbb_pPosCol lm1Hi03bbbb_pNegCol 8008 8024 17350 17395 16000 33
      40 1 34 1 lm1Hi03bbbb_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od33_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi03bbbb_od34_0 :
    lm1Hi03bbbb_odBoxOk 34 ⟨70, 71, 2, 5, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od34_1 :
    lm1Hi03bbbb_odBoxOk 34 ⟨71, 72, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od34_2 :
    lm1Hi03bbbb_odBoxOk 34 ⟨36, 37, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od34_3 :
    lm1Hi03bbbb_odBoxOk 34 ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od34_4 :
    lm1Hi03bbbb_odBoxOk 34 ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od34_5 :
    lm1Hi03bbbb_odBoxOk 34 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od34_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbbb_pPos lm1Hi03bbbb_pNeg
      lm1Hi03bbbb_pPosCol lm1Hi03bbbb_pNegCol 8008 8024 17350 17395 16000 34
      40 1 35 1 lm1Hi03bbbb_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od34_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi03bbbb_od35_0 :
    lm1Hi03bbbb_odBoxOk 35 ⟨72, 73, 2, 4, 4, 3, true⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od35_1 :
    lm1Hi03bbbb_odBoxOk 35 ⟨73, 74, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od35_2 :
    lm1Hi03bbbb_odBoxOk 35 ⟨37, 38, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od35_3 :
    lm1Hi03bbbb_odBoxOk 35 ⟨38, 39, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od35_4 :
    lm1Hi03bbbb_odBoxOk 35 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od35_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbbb_pPos lm1Hi03bbbb_pNeg
      lm1Hi03bbbb_pPosCol lm1Hi03bbbb_pNegCol 8008 8024 17350 17395 16000 35
      40 1 36 1 lm1Hi03bbbb_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od35_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi03bbbb_od36_0 :
    lm1Hi03bbbb_odBoxOk 36 ⟨74, 75, 2, 3, 3, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od36_1 :
    lm1Hi03bbbb_odBoxOk 36 ⟨75, 76, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od36_2 :
    lm1Hi03bbbb_odBoxOk 36 ⟨38, 39, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od36_3 :
    lm1Hi03bbbb_odBoxOk 36 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od36_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbbb_pPos lm1Hi03bbbb_pNeg
      lm1Hi03bbbb_pPosCol lm1Hi03bbbb_pNegCol 8008 8024 17350 17395 16000 36
      40 1 37 1 lm1Hi03bbbb_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od36_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi03bbbb_od37_0 :
    lm1Hi03bbbb_odBoxOk 37 ⟨76, 77, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od37_1 :
    lm1Hi03bbbb_odBoxOk 37 ⟨77, 78, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od37_2 :
    lm1Hi03bbbb_odBoxOk 37 ⟨39, 40, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od37_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbbb_pPos lm1Hi03bbbb_pNeg
      lm1Hi03bbbb_pPosCol lm1Hi03bbbb_pNegCol 8008 8024 17350 17395 16000 37
      40 1 38 1 lm1Hi03bbbb_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od37_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi03bbbb_od38_0 :
    lm1Hi03bbbb_odBoxOk 38 ⟨78, 79, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od38_1 :
    lm1Hi03bbbb_odBoxOk 38 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi03bbbb_od38_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbbb_pPos lm1Hi03bbbb_pNeg
      lm1Hi03bbbb_pPosCol lm1Hi03bbbb_pNegCol 8008 8024 17350 17395 16000 38
      40 1 39 1 lm1Hi03bbbb_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi03bbbb_od38_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi03bbbb_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      lm1Hi03bbbb_pPos lm1Hi03bbbb_pNeg
      lm1Hi03bbbb_pPosCol lm1Hi03bbbb_pNegCol 8008 8024 17350 17395 16000
      40 1 lm1Hi03bbbb_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm1Hi03bbbb_od0_ok
  | 1 => exact lm1Hi03bbbb_od1_ok
  | 2 => exact lm1Hi03bbbb_od2_ok
  | 3 => exact lm1Hi03bbbb_od3_ok
  | 4 => exact lm1Hi03bbbb_od4_ok
  | 5 => exact lm1Hi03bbbb_od5_ok
  | 6 => exact lm1Hi03bbbb_od6_ok
  | 7 => exact lm1Hi03bbbb_od7_ok
  | 8 => exact lm1Hi03bbbb_od8_ok
  | 9 => exact lm1Hi03bbbb_od9_ok
  | 10 => exact lm1Hi03bbbb_od10_ok
  | 11 => exact lm1Hi03bbbb_od11_ok
  | 12 => exact lm1Hi03bbbb_od12_ok
  | 13 => exact lm1Hi03bbbb_od13_ok
  | 14 => exact lm1Hi03bbbb_od14_ok
  | 15 => exact lm1Hi03bbbb_od15_ok
  | 16 => exact lm1Hi03bbbb_od16_ok
  | 17 => exact lm1Hi03bbbb_od17_ok
  | 18 => exact lm1Hi03bbbb_od18_ok
  | 19 => exact lm1Hi03bbbb_od19_ok
  | 20 => exact lm1Hi03bbbb_od20_ok
  | 21 => exact lm1Hi03bbbb_od21_ok
  | 22 => exact lm1Hi03bbbb_od22_ok
  | 23 => exact lm1Hi03bbbb_od23_ok
  | 24 => exact lm1Hi03bbbb_od24_ok
  | 25 => exact lm1Hi03bbbb_od25_ok
  | 26 => exact lm1Hi03bbbb_od26_ok
  | 27 => exact lm1Hi03bbbb_od27_ok
  | 28 => exact lm1Hi03bbbb_od28_ok
  | 29 => exact lm1Hi03bbbb_od29_ok
  | 30 => exact lm1Hi03bbbb_od30_ok
  | 31 => exact lm1Hi03bbbb_od31_ok
  | 32 => exact lm1Hi03bbbb_od32_ok
  | 33 => exact lm1Hi03bbbb_od33_ok
  | 34 => exact lm1Hi03bbbb_od34_ok
  | 35 => exact lm1Hi03bbbb_od35_ok
  | 36 => exact lm1Hi03bbbb_od36_ok
  | 37 => exact lm1Hi03bbbb_od37_ok
  | 38 => exact lm1Hi03bbbb_od38_ok
  | _ + 39 => simp [lm1Hi03bbbb_oddSpins] at hℓ

theorem lm1Hi03bbbb_excluded.{u, v} {ds de : ℝ}
    (hs0 : (8008 : ℝ) / 16000 ≤ ds) (hs1 : ds ≤ (8024 : ℝ) / 16000)
    (he0 : (17350 : ℝ) / 16000 ≤ de) (he1 : de ≤ (17395 : ℝ) / 16000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  lm1Hi03bbbb_excluded_of_parts
    lm1Hi03bbbb_coneE_ok lm1Hi03bbbb_coneP_ok lm1Hi03bbbb_coneN_ok
    lm1Hi03bbbb_even_ok
    lm1Hi03bbbb_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
