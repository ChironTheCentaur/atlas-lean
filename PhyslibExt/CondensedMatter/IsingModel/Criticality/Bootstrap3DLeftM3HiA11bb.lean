/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA11bbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA11bbCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA11bbEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA11bbOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA11bbOdd1

/-!
# Mixed Odd Continuum (Final) for `[0.5090, 0.5120] x [1.0094, 1.0250]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [29..34]` for `lm3HiA11bb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiA11bb_od29_0 :
    lm3HiA11bb_odBoxOk 29 ⟨60, 61, 2, 6, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_od29_1 :
    lm3HiA11bb_odBoxOk 29 ⟨61, 62, 2, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_od29_2 :
    lm3HiA11bb_odBoxOk 29 ⟨31, 32, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_od29_3 :
    lm3HiA11bb_odBoxOk 29 ⟨32, 33, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_od29_4 :
    lm3HiA11bb_odBoxOk 29 ⟨33, 35, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_od29_5 :
    lm3HiA11bb_odBoxOk 29 ⟨35, 36, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_od29_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA11bb_pPos lm3HiA11bb_pNeg
      lm3HiA11bb_pPosCol lm3HiA11bb_pNegCol 4072 4096 8075 8200 8000 29
      36 1 30 1 lm3HiA11bb_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_od29_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA11bb_od30_0 :
    lm3HiA11bb_odBoxOk 30 ⟨62, 63, 2, 5, 5, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_od30_1 :
    lm3HiA11bb_odBoxOk 30 ⟨63, 64, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_od30_2 :
    lm3HiA11bb_odBoxOk 30 ⟨32, 33, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_od30_3 :
    lm3HiA11bb_odBoxOk 30 ⟨33, 34, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_od30_4 :
    lm3HiA11bb_odBoxOk 30 ⟨34, 36, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_od30_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA11bb_pPos lm3HiA11bb_pNeg
      lm3HiA11bb_pPosCol lm3HiA11bb_pNegCol 4072 4096 8075 8200 8000 30
      36 1 31 1 lm3HiA11bb_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_od30_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA11bb_od31_0 :
    lm3HiA11bb_odBoxOk 31 ⟨64, 65, 2, 4, 4, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_od31_1 :
    lm3HiA11bb_odBoxOk 31 ⟨65, 66, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_od31_2 :
    lm3HiA11bb_odBoxOk 31 ⟨33, 34, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_od31_3 :
    lm3HiA11bb_odBoxOk 31 ⟨34, 35, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_od31_4 :
    lm3HiA11bb_odBoxOk 31 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_od31_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA11bb_pPos lm3HiA11bb_pNeg
      lm3HiA11bb_pPosCol lm3HiA11bb_pNegCol 4072 4096 8075 8200 8000 31
      36 1 32 1 lm3HiA11bb_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_od31_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA11bb_od32_0 :
    lm3HiA11bb_odBoxOk 32 ⟨66, 67, 2, 3, 3, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_od32_1 :
    lm3HiA11bb_odBoxOk 32 ⟨67, 68, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_od32_2 :
    lm3HiA11bb_odBoxOk 32 ⟨34, 35, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_od32_3 :
    lm3HiA11bb_odBoxOk 32 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_od32_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA11bb_pPos lm3HiA11bb_pNeg
      lm3HiA11bb_pPosCol lm3HiA11bb_pNegCol 4072 4096 8075 8200 8000 32
      36 1 33 1 lm3HiA11bb_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_od32_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA11bb_od33_0 :
    lm3HiA11bb_odBoxOk 33 ⟨68, 69, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_od33_1 :
    lm3HiA11bb_odBoxOk 33 ⟨69, 70, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_od33_2 :
    lm3HiA11bb_odBoxOk 33 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_od33_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA11bb_pPos lm3HiA11bb_pNeg
      lm3HiA11bb_pPosCol lm3HiA11bb_pNegCol 4072 4096 8075 8200 8000 33
      36 1 34 1 lm3HiA11bb_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_od33_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA11bb_od34_0 :
    lm3HiA11bb_odBoxOk 34 ⟨70, 71, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_od34_1 :
    lm3HiA11bb_odBoxOk 34 ⟨71, 72, 2, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11bb_od34_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA11bb_pPos lm3HiA11bb_pNeg
      lm3HiA11bb_pPosCol lm3HiA11bb_pNegCol 4072 4096 8075 8200 8000 34
      36 1 35 1 lm3HiA11bb_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11bb_od34_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA11bb_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      lm3HiA11bb_pPos lm3HiA11bb_pNeg
      lm3HiA11bb_pPosCol lm3HiA11bb_pNegCol 4072 4096 8075 8200 8000
      36 1 lm3HiA11bb_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm3HiA11bb_od0_ok
  | 1 => exact lm3HiA11bb_od1_ok
  | 2 => exact lm3HiA11bb_od2_ok
  | 3 => exact lm3HiA11bb_od3_ok
  | 4 => exact lm3HiA11bb_od4_ok
  | 5 => exact lm3HiA11bb_od5_ok
  | 6 => exact lm3HiA11bb_od6_ok
  | 7 => exact lm3HiA11bb_od7_ok
  | 8 => exact lm3HiA11bb_od8_ok
  | 9 => exact lm3HiA11bb_od9_ok
  | 10 => exact lm3HiA11bb_od10_ok
  | 11 => exact lm3HiA11bb_od11_ok
  | 12 => exact lm3HiA11bb_od12_ok
  | 13 => exact lm3HiA11bb_od13_ok
  | 14 => exact lm3HiA11bb_od14_ok
  | 15 => exact lm3HiA11bb_od15_ok
  | 16 => exact lm3HiA11bb_od16_ok
  | 17 => exact lm3HiA11bb_od17_ok
  | 18 => exact lm3HiA11bb_od18_ok
  | 19 => exact lm3HiA11bb_od19_ok
  | 20 => exact lm3HiA11bb_od20_ok
  | 21 => exact lm3HiA11bb_od21_ok
  | 22 => exact lm3HiA11bb_od22_ok
  | 23 => exact lm3HiA11bb_od23_ok
  | 24 => exact lm3HiA11bb_od24_ok
  | 25 => exact lm3HiA11bb_od25_ok
  | 26 => exact lm3HiA11bb_od26_ok
  | 27 => exact lm3HiA11bb_od27_ok
  | 28 => exact lm3HiA11bb_od28_ok
  | 29 => exact lm3HiA11bb_od29_ok
  | 30 => exact lm3HiA11bb_od30_ok
  | 31 => exact lm3HiA11bb_od31_ok
  | 32 => exact lm3HiA11bb_od32_ok
  | 33 => exact lm3HiA11bb_od33_ok
  | 34 => exact lm3HiA11bb_od34_ok
  | _ + 35 => simp [lm3HiA11bb_oddSpins] at hℓ

theorem lm3HiA11bb_excluded.{u, v} {ds de : ℝ}
    (hs0 : (4072 : ℝ) / 8000 ≤ ds) (hs1 : ds ≤ (4096 : ℝ) / 8000)
    (he0 : (8075 : ℝ) / 8000 ≤ de) (he1 : de ≤ (8200 : ℝ) / 8000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  lm3HiA11bb_excluded_of_parts
    lm3HiA11bb_coneE_ok lm3HiA11bb_coneP_ok lm3HiA11bb_coneN_ok
    lm3HiA11bb_even_ok
    lm3HiA11bb_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
