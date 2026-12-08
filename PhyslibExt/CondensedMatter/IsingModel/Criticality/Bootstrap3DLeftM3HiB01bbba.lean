/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbaCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbaIso
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbaEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbaOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM3HiB01bbbaOdd1

/-!
# Mixed Odd Continuum (Final) for `[0.5060, 0.5075] x [1.142187, 1.150000]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [27..30]` for `lm3HiB01bbba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm3HiB01bbba_od27_0 :
    lm3HiB01bbba_odBoxOk 27 ⟨56, 57, 2, 4, 4, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od27_1 :
    lm3HiB01bbba_odBoxOk 27 ⟨57, 58, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od27_2 :
    lm3HiB01bbba_odBoxOk 27 ⟨58, 59, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od27_3 :
    lm3HiB01bbba_odBoxOk 27 ⟨59, 61, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od27_4 :
    lm3HiB01bbba_odBoxOk 27 ⟨61, 64, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od27_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB01bbba_pPos lm3HiB01bbba_pNeg
      lm3HiB01bbba_pPosCol lm3HiB01bbba_pNegCol 8096 8120 18275 18400 16000 27
      32 1 28 1 lm3HiB01bbba_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od27_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB01bbba_od28_0 :
    lm3HiB01bbba_odBoxOk 28 ⟨58, 59, 2, 3, 3, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od28_1 :
    lm3HiB01bbba_odBoxOk 28 ⟨59, 60, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od28_2 :
    lm3HiB01bbba_odBoxOk 28 ⟨30, 31, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od28_3 :
    lm3HiB01bbba_odBoxOk 28 ⟨31, 32, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od28_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB01bbba_pPos lm3HiB01bbba_pNeg
      lm3HiB01bbba_pPosCol lm3HiB01bbba_pNegCol 8096 8120 18275 18400 16000 28
      32 1 29 1 lm3HiB01bbba_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od28_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB01bbba_od29_0 :
    lm3HiB01bbba_odBoxOk 29 ⟨60, 61, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od29_1 :
    lm3HiB01bbba_odBoxOk 29 ⟨61, 62, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od29_2 :
    lm3HiB01bbba_odBoxOk 29 ⟨31, 32, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od29_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB01bbba_pPos lm3HiB01bbba_pNeg
      lm3HiB01bbba_pPosCol lm3HiB01bbba_pNegCol 8096 8120 18275 18400 16000 29
      32 1 30 1 lm3HiB01bbba_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od29_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB01bbba_od30_0 :
    lm3HiB01bbba_odBoxOk 30 ⟨62, 63, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od30_1 :
    lm3HiB01bbba_odBoxOk 30 ⟨63, 64, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm3HiB01bbba_od30_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm3HiB01bbba_pPos lm3HiB01bbba_pNeg
      lm3HiB01bbba_pPosCol lm3HiB01bbba_pNegCol 8096 8120 18275 18400 16000 30
      32 1 31 1 lm3HiB01bbba_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm3HiB01bbba_od30_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm3HiB01bbba_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      lm3HiB01bbba_pPos lm3HiB01bbba_pNeg
      lm3HiB01bbba_pPosCol lm3HiB01bbba_pNegCol 8096 8120 18275 18400 16000
      32 1 lm3HiB01bbba_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm3HiB01bbba_od0_ok
  | 1 => exact lm3HiB01bbba_od1_ok
  | 2 => exact lm3HiB01bbba_od2_ok
  | 3 => exact lm3HiB01bbba_od3_ok
  | 4 => exact lm3HiB01bbba_od4_ok
  | 5 => exact lm3HiB01bbba_od5_ok
  | 6 => exact lm3HiB01bbba_od6_ok
  | 7 => exact lm3HiB01bbba_od7_ok
  | 8 => exact lm3HiB01bbba_od8_ok
  | 9 => exact lm3HiB01bbba_od9_ok
  | 10 => exact lm3HiB01bbba_od10_ok
  | 11 => exact lm3HiB01bbba_od11_ok
  | 12 => exact lm3HiB01bbba_od12_ok
  | 13 => exact lm3HiB01bbba_od13_ok
  | 14 => exact lm3HiB01bbba_od14_ok
  | 15 => exact lm3HiB01bbba_od15_ok
  | 16 => exact lm3HiB01bbba_od16_ok
  | 17 => exact lm3HiB01bbba_od17_ok
  | 18 => exact lm3HiB01bbba_od18_ok
  | 19 => exact lm3HiB01bbba_od19_ok
  | 20 => exact lm3HiB01bbba_od20_ok
  | 21 => exact lm3HiB01bbba_od21_ok
  | 22 => exact lm3HiB01bbba_od22_ok
  | 23 => exact lm3HiB01bbba_od23_ok
  | 24 => exact lm3HiB01bbba_od24_ok
  | 25 => exact lm3HiB01bbba_od25_ok
  | 26 => exact lm3HiB01bbba_od26_ok
  | 27 => exact lm3HiB01bbba_od27_ok
  | 28 => exact lm3HiB01bbba_od28_ok
  | 29 => exact lm3HiB01bbba_od29_ok
  | 30 => exact lm3HiB01bbba_od30_ok
  | _ + 31 => simp [lm3HiB01bbba_oddSpins] at hℓ

theorem lm3HiB01bbba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (8096 : ℝ) / 16000 ≤ ds) (hs1 : ds ≤ (8120 : ℝ) / 16000)
    (he0 : (18275 : ℝ) / 16000 ≤ de) (he1 : de ≤ (18400 : ℝ) / 16000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  lm3HiB01bbba_excluded_of_parts
    lm3HiB01bbba_coneE_ok lm3HiB01bbba_coneP_ok lm3HiB01bbba_coneN_ok
    lm3HiB01bbba_iso_ok
    lm3HiB01bbba_even_ok
    lm3HiB01bbba_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
