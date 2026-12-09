/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA11baCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA11baCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA11baEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA11baOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiA11baOdd1

/-!
# Mixed Odd Continuum (Final) for `[0.5090, 0.5120] x [0.9938, 1.0094]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [34..34]` for `lm3HiA11ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiA11ba_od34_0 :
    lm3HiA11ba_odBoxOk 34 ⟨70, 71, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od34_1 :
    lm3HiA11ba_odBoxOk 34 ⟨71, 72, 2, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiA11ba_od34_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiA11ba_pPos lm3HiA11ba_pNeg
      lm3HiA11ba_pPosCol lm3HiA11ba_pNegCol 4072 4096 7950 8075 8000 34
      36 1 35 1 lm3HiA11ba_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiA11ba_od34_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiA11ba_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      lm3HiA11ba_pPos lm3HiA11ba_pNeg
      lm3HiA11ba_pPosCol lm3HiA11ba_pNegCol 4072 4096 7950 8075 8000
      36 1 lm3HiA11ba_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm3HiA11ba_od0_ok
  | 1 => exact lm3HiA11ba_od1_ok
  | 2 => exact lm3HiA11ba_od2_ok
  | 3 => exact lm3HiA11ba_od3_ok
  | 4 => exact lm3HiA11ba_od4_ok
  | 5 => exact lm3HiA11ba_od5_ok
  | 6 => exact lm3HiA11ba_od6_ok
  | 7 => exact lm3HiA11ba_od7_ok
  | 8 => exact lm3HiA11ba_od8_ok
  | 9 => exact lm3HiA11ba_od9_ok
  | 10 => exact lm3HiA11ba_od10_ok
  | 11 => exact lm3HiA11ba_od11_ok
  | 12 => exact lm3HiA11ba_od12_ok
  | 13 => exact lm3HiA11ba_od13_ok
  | 14 => exact lm3HiA11ba_od14_ok
  | 15 => exact lm3HiA11ba_od15_ok
  | 16 => exact lm3HiA11ba_od16_ok
  | 17 => exact lm3HiA11ba_od17_ok
  | 18 => exact lm3HiA11ba_od18_ok
  | 19 => exact lm3HiA11ba_od19_ok
  | 20 => exact lm3HiA11ba_od20_ok
  | 21 => exact lm3HiA11ba_od21_ok
  | 22 => exact lm3HiA11ba_od22_ok
  | 23 => exact lm3HiA11ba_od23_ok
  | 24 => exact lm3HiA11ba_od24_ok
  | 25 => exact lm3HiA11ba_od25_ok
  | 26 => exact lm3HiA11ba_od26_ok
  | 27 => exact lm3HiA11ba_od27_ok
  | 28 => exact lm3HiA11ba_od28_ok
  | 29 => exact lm3HiA11ba_od29_ok
  | 30 => exact lm3HiA11ba_od30_ok
  | 31 => exact lm3HiA11ba_od31_ok
  | 32 => exact lm3HiA11ba_od32_ok
  | 33 => exact lm3HiA11ba_od33_ok
  | 34 => exact lm3HiA11ba_od34_ok
  | _ + 35 => simp [lm3HiA11ba_oddSpins] at hℓ

theorem lm3HiA11ba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (4072 : ℝ) / 8000 ≤ ds) (hs1 : ds ≤ (4096 : ℝ) / 8000)
    (he0 : (7950 : ℝ) / 8000 ≤ de) (he1 : de ≤ (8075 : ℝ) / 8000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  lm3HiA11ba_excluded_of_parts
    lm3HiA11ba_coneE_ok lm3HiA11ba_coneP_ok lm3HiA11ba_coneN_ok
    lm3HiA11ba_even_ok
    lm3HiA11ba_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
