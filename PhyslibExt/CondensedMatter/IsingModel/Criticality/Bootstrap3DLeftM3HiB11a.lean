/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11aCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11aCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11aEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11aOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11aOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB11aOdd2

/-!
# Mixed Odd Continuum (Final) for `[0.5090, 0.5120] x [1.0875, 1.11875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [30..30]` for `lm3HiB11a` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB11a_od30_0 :
    lm3HiB11a_odBoxOk 30 ⟨62, 63, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_od30_1 :
    lm3HiB11a_odBoxOk 30 ⟨63, 64, 2, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB11a_od30_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB11a_pPos lm3HiB11a_pNeg
      lm3HiB11a_pPosCol lm3HiB11a_pNegCol 2036 2048 4350 4475 4000 30
      32 1 31 1 lm3HiB11a_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB11a_od30_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB11a_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      lm3HiB11a_pPos lm3HiB11a_pNeg
      lm3HiB11a_pPosCol lm3HiB11a_pNegCol 2036 2048 4350 4475 4000
      32 1 lm3HiB11a_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm3HiB11a_od0_ok
  | 1 => exact lm3HiB11a_od1_ok
  | 2 => exact lm3HiB11a_od2_ok
  | 3 => exact lm3HiB11a_od3_ok
  | 4 => exact lm3HiB11a_od4_ok
  | 5 => exact lm3HiB11a_od5_ok
  | 6 => exact lm3HiB11a_od6_ok
  | 7 => exact lm3HiB11a_od7_ok
  | 8 => exact lm3HiB11a_od8_ok
  | 9 => exact lm3HiB11a_od9_ok
  | 10 => exact lm3HiB11a_od10_ok
  | 11 => exact lm3HiB11a_od11_ok
  | 12 => exact lm3HiB11a_od12_ok
  | 13 => exact lm3HiB11a_od13_ok
  | 14 => exact lm3HiB11a_od14_ok
  | 15 => exact lm3HiB11a_od15_ok
  | 16 => exact lm3HiB11a_od16_ok
  | 17 => exact lm3HiB11a_od17_ok
  | 18 => exact lm3HiB11a_od18_ok
  | 19 => exact lm3HiB11a_od19_ok
  | 20 => exact lm3HiB11a_od20_ok
  | 21 => exact lm3HiB11a_od21_ok
  | 22 => exact lm3HiB11a_od22_ok
  | 23 => exact lm3HiB11a_od23_ok
  | 24 => exact lm3HiB11a_od24_ok
  | 25 => exact lm3HiB11a_od25_ok
  | 26 => exact lm3HiB11a_od26_ok
  | 27 => exact lm3HiB11a_od27_ok
  | 28 => exact lm3HiB11a_od28_ok
  | 29 => exact lm3HiB11a_od29_ok
  | 30 => exact lm3HiB11a_od30_ok
  | _ + 31 => simp [lm3HiB11a_oddSpins] at hℓ

theorem lm3HiB11a_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2036 : ℝ) / 4000 ≤ ds) (hs1 : ds ≤ (2048 : ℝ) / 4000)
    (he0 : (4350 : ℝ) / 4000 ≤ de) (he1 : de ≤ (4475 : ℝ) / 4000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  lm3HiB11a_excluded_of_parts
    lm3HiB11a_coneE_ok lm3HiB11a_coneP_ok lm3HiB11a_coneN_ok
    lm3HiB11a_even_ok
    lm3HiB11a_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
