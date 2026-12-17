/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13abCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13abCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13abIso
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13abEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13abOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13abOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM1Hi13abOdd2

/-!
# Mixed Odd Continuum (Final) for `[0.5030, 0.5045] x [1.05625, 1.0900]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [28..34]` for `lm1Hi13ab` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm1Hi13ab_od28_0 :
    lm1Hi13ab_odBoxOk 28 ⟨58, 59, 2, 7, 6, 4, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od28_1 :
    lm1Hi13ab_odBoxOk 28 ⟨59, 60, 2, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od28_2 :
    lm1Hi13ab_odBoxOk 28 ⟨30, 31, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od28_3 :
    lm1Hi13ab_odBoxOk 28 ⟨31, 32, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od28_4 :
    lm1Hi13ab_odBoxOk 28 ⟨32, 33, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od28_5 :
    lm1Hi13ab_odBoxOk 28 ⟨33, 35, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od28_6 :
    lm1Hi13ab_odBoxOk 28 ⟨35, 36, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od28_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 28
      36 1 29 1 lm1Hi13ab_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od28_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od29_0 :
    lm1Hi13ab_odBoxOk 29 ⟨60, 61, 2, 6, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od29_1 :
    lm1Hi13ab_odBoxOk 29 ⟨61, 62, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od29_2 :
    lm1Hi13ab_odBoxOk 29 ⟨62, 63, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od29_3 :
    lm1Hi13ab_odBoxOk 29 ⟨63, 65, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od29_4 :
    lm1Hi13ab_odBoxOk 29 ⟨65, 67, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od29_5 :
    lm1Hi13ab_odBoxOk 29 ⟨67, 71, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od29_6 :
    lm1Hi13ab_odBoxOk 29 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od29_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 29
      36 1 30 1 lm1Hi13ab_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od29_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od30_0 :
    lm1Hi13ab_odBoxOk 30 ⟨62, 63, 2, 5, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od30_1 :
    lm1Hi13ab_odBoxOk 30 ⟨63, 64, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od30_2 :
    lm1Hi13ab_odBoxOk 30 ⟨32, 33, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od30_3 :
    lm1Hi13ab_odBoxOk 30 ⟨33, 34, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od30_4 :
    lm1Hi13ab_odBoxOk 30 ⟨34, 36, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od30_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 30
      36 1 31 1 lm1Hi13ab_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od30_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od31_0 :
    lm1Hi13ab_odBoxOk 31 ⟨64, 65, 2, 4, 4, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od31_1 :
    lm1Hi13ab_odBoxOk 31 ⟨65, 66, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od31_2 :
    lm1Hi13ab_odBoxOk 31 ⟨33, 34, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od31_3 :
    lm1Hi13ab_odBoxOk 31 ⟨34, 35, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od31_4 :
    lm1Hi13ab_odBoxOk 31 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od31_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 31
      36 1 32 1 lm1Hi13ab_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od31_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od32_0 :
    lm1Hi13ab_odBoxOk 32 ⟨66, 67, 2, 3, 3, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od32_1 :
    lm1Hi13ab_odBoxOk 32 ⟨67, 68, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od32_2 :
    lm1Hi13ab_odBoxOk 32 ⟨34, 35, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od32_3 :
    lm1Hi13ab_odBoxOk 32 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od32_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 32
      36 1 33 1 lm1Hi13ab_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od32_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od33_0 :
    lm1Hi13ab_odBoxOk 33 ⟨68, 69, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od33_1 :
    lm1Hi13ab_odBoxOk 33 ⟨69, 70, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od33_2 :
    lm1Hi13ab_odBoxOk 33 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od33_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 33
      36 1 34 1 lm1Hi13ab_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od33_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_od34_0 :
    lm1Hi13ab_odBoxOk 34 ⟨70, 71, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od34_1 :
    lm1Hi13ab_odBoxOk 34 ⟨71, 72, 2, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm1Hi13ab_od34_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000 34
      36 1 35 1 lm1Hi13ab_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm1Hi13ab_od34_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm1Hi13ab_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      lm1Hi13ab_pPos lm1Hi13ab_pNeg
      lm1Hi13ab_pPosCol lm1Hi13ab_pNegCol 2012 2018 4225 4360 4000
      36 1 lm1Hi13ab_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm1Hi13ab_od0_ok
  | 1 => exact lm1Hi13ab_od1_ok
  | 2 => exact lm1Hi13ab_od2_ok
  | 3 => exact lm1Hi13ab_od3_ok
  | 4 => exact lm1Hi13ab_od4_ok
  | 5 => exact lm1Hi13ab_od5_ok
  | 6 => exact lm1Hi13ab_od6_ok
  | 7 => exact lm1Hi13ab_od7_ok
  | 8 => exact lm1Hi13ab_od8_ok
  | 9 => exact lm1Hi13ab_od9_ok
  | 10 => exact lm1Hi13ab_od10_ok
  | 11 => exact lm1Hi13ab_od11_ok
  | 12 => exact lm1Hi13ab_od12_ok
  | 13 => exact lm1Hi13ab_od13_ok
  | 14 => exact lm1Hi13ab_od14_ok
  | 15 => exact lm1Hi13ab_od15_ok
  | 16 => exact lm1Hi13ab_od16_ok
  | 17 => exact lm1Hi13ab_od17_ok
  | 18 => exact lm1Hi13ab_od18_ok
  | 19 => exact lm1Hi13ab_od19_ok
  | 20 => exact lm1Hi13ab_od20_ok
  | 21 => exact lm1Hi13ab_od21_ok
  | 22 => exact lm1Hi13ab_od22_ok
  | 23 => exact lm1Hi13ab_od23_ok
  | 24 => exact lm1Hi13ab_od24_ok
  | 25 => exact lm1Hi13ab_od25_ok
  | 26 => exact lm1Hi13ab_od26_ok
  | 27 => exact lm1Hi13ab_od27_ok
  | 28 => exact lm1Hi13ab_od28_ok
  | 29 => exact lm1Hi13ab_od29_ok
  | 30 => exact lm1Hi13ab_od30_ok
  | 31 => exact lm1Hi13ab_od31_ok
  | 32 => exact lm1Hi13ab_od32_ok
  | 33 => exact lm1Hi13ab_od33_ok
  | 34 => exact lm1Hi13ab_od34_ok
  | _ + 35 => simp [lm1Hi13ab_oddSpins] at hℓ

theorem lm1Hi13ab_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2012 : ℝ) / 4000 ≤ ds) (hs1 : ds ≤ (2018 : ℝ) / 4000)
    (he0 : (4225 : ℝ) / 4000 ≤ de) (he1 : de ≤ (4360 : ℝ) / 4000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  lm1Hi13ab_excluded_of_parts
    lm1Hi13ab_coneE_ok lm1Hi13ab_coneP_ok lm1Hi13ab_coneN_ok
    lm1Hi13ab_iso_ok
    lm1Hi13ab_even_ok
    lm1Hi13ab_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
