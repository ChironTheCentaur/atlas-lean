/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12aCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12aCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12aEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12aOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12aOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi12aOdd2

/-!
# Mixed Odd Continuum (Final) for `[0.5030, 0.5060] x [1.0000, 1.0225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [29..34]` for `lm1Hi12a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi12a_od29_0 :
    lm1Hi12a_odBoxOk 29 ⟨60, 61, 2, 6, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od29_1 :
    lm1Hi12a_odBoxOk 29 ⟨61, 62, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od29_2 :
    lm1Hi12a_odBoxOk 29 ⟨62, 63, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od29_3 :
    lm1Hi12a_odBoxOk 29 ⟨63, 65, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od29_4 :
    lm1Hi12a_odBoxOk 29 ⟨65, 67, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od29_5 :
    lm1Hi12a_odBoxOk 29 ⟨67, 71, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od29_6 :
    lm1Hi12a_odBoxOk 29 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od29_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_pPos lm1Hi12a_pNeg
      lm1Hi12a_pPosCol lm1Hi12a_pNegCol 1006 1012 2000 2045 2000 29
      36 1 30 1 lm1Hi12a_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od29_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_od30_0 :
    lm1Hi12a_odBoxOk 30 ⟨62, 63, 2, 5, 5, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od30_1 :
    lm1Hi12a_odBoxOk 30 ⟨63, 64, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od30_2 :
    lm1Hi12a_odBoxOk 30 ⟨32, 33, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od30_3 :
    lm1Hi12a_odBoxOk 30 ⟨33, 34, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od30_4 :
    lm1Hi12a_odBoxOk 30 ⟨34, 35, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od30_5 :
    lm1Hi12a_odBoxOk 30 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od30_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_pPos lm1Hi12a_pNeg
      lm1Hi12a_pPosCol lm1Hi12a_pNegCol 1006 1012 2000 2045 2000 30
      36 1 31 1 lm1Hi12a_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od30_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_od31_0 :
    lm1Hi12a_odBoxOk 31 ⟨64, 65, 2, 4, 4, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od31_1 :
    lm1Hi12a_odBoxOk 31 ⟨65, 66, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od31_2 :
    lm1Hi12a_odBoxOk 31 ⟨33, 34, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od31_3 :
    lm1Hi12a_odBoxOk 31 ⟨34, 35, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od31_4 :
    lm1Hi12a_odBoxOk 31 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od31_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_pPos lm1Hi12a_pNeg
      lm1Hi12a_pPosCol lm1Hi12a_pNegCol 1006 1012 2000 2045 2000 31
      36 1 32 1 lm1Hi12a_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od31_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_od32_0 :
    lm1Hi12a_odBoxOk 32 ⟨66, 67, 2, 3, 3, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od32_1 :
    lm1Hi12a_odBoxOk 32 ⟨67, 68, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od32_2 :
    lm1Hi12a_odBoxOk 32 ⟨34, 35, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od32_3 :
    lm1Hi12a_odBoxOk 32 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od32_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_pPos lm1Hi12a_pNeg
      lm1Hi12a_pPosCol lm1Hi12a_pNegCol 1006 1012 2000 2045 2000 32
      36 1 33 1 lm1Hi12a_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od32_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_od33_0 :
    lm1Hi12a_odBoxOk 33 ⟨68, 69, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od33_1 :
    lm1Hi12a_odBoxOk 33 ⟨69, 70, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od33_2 :
    lm1Hi12a_odBoxOk 33 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od33_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_pPos lm1Hi12a_pNeg
      lm1Hi12a_pPosCol lm1Hi12a_pNegCol 1006 1012 2000 2045 2000 33
      36 1 34 1 lm1Hi12a_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od33_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_od34_0 :
    lm1Hi12a_odBoxOk 34 ⟨70, 71, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od34_1 :
    lm1Hi12a_odBoxOk 34 ⟨71, 72, 2, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi12a_od34_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_pPos lm1Hi12a_pNeg
      lm1Hi12a_pPosCol lm1Hi12a_pNegCol 1006 1012 2000 2045 2000 34
      36 1 35 1 lm1Hi12a_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi12a_od34_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi12a_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      lm1Hi12a_pPos lm1Hi12a_pNeg
      lm1Hi12a_pPosCol lm1Hi12a_pNegCol 1006 1012 2000 2045 2000
      36 1 lm1Hi12a_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm1Hi12a_od0_ok
  | 1 => exact lm1Hi12a_od1_ok
  | 2 => exact lm1Hi12a_od2_ok
  | 3 => exact lm1Hi12a_od3_ok
  | 4 => exact lm1Hi12a_od4_ok
  | 5 => exact lm1Hi12a_od5_ok
  | 6 => exact lm1Hi12a_od6_ok
  | 7 => exact lm1Hi12a_od7_ok
  | 8 => exact lm1Hi12a_od8_ok
  | 9 => exact lm1Hi12a_od9_ok
  | 10 => exact lm1Hi12a_od10_ok
  | 11 => exact lm1Hi12a_od11_ok
  | 12 => exact lm1Hi12a_od12_ok
  | 13 => exact lm1Hi12a_od13_ok
  | 14 => exact lm1Hi12a_od14_ok
  | 15 => exact lm1Hi12a_od15_ok
  | 16 => exact lm1Hi12a_od16_ok
  | 17 => exact lm1Hi12a_od17_ok
  | 18 => exact lm1Hi12a_od18_ok
  | 19 => exact lm1Hi12a_od19_ok
  | 20 => exact lm1Hi12a_od20_ok
  | 21 => exact lm1Hi12a_od21_ok
  | 22 => exact lm1Hi12a_od22_ok
  | 23 => exact lm1Hi12a_od23_ok
  | 24 => exact lm1Hi12a_od24_ok
  | 25 => exact lm1Hi12a_od25_ok
  | 26 => exact lm1Hi12a_od26_ok
  | 27 => exact lm1Hi12a_od27_ok
  | 28 => exact lm1Hi12a_od28_ok
  | 29 => exact lm1Hi12a_od29_ok
  | 30 => exact lm1Hi12a_od30_ok
  | 31 => exact lm1Hi12a_od31_ok
  | 32 => exact lm1Hi12a_od32_ok
  | 33 => exact lm1Hi12a_od33_ok
  | 34 => exact lm1Hi12a_od34_ok
  | _ + 35 => simp [lm1Hi12a_oddSpins] at hℓ

theorem lm1Hi12a_excluded.{u, v} {ds de : ℝ}
    (hs0 : (1006 : ℝ) / 2000 ≤ ds) (hs1 : ds ≤ (1012 : ℝ) / 2000)
    (he0 : (2000 : ℝ) / 2000 ≤ de) (he1 : de ≤ (2045 : ℝ) / 2000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  lm1Hi12a_excluded_of_parts
    lm1Hi12a_coneE_ok lm1Hi12a_coneP_ok lm1Hi12a_coneN_ok
    lm1Hi12a_even_ok
    lm1Hi12a_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
