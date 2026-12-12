/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1baCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1baCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1baEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1baOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1baOdd1

/-!
# Mixed Odd Continuum (Final) for `[0.5170, 0.5184] x [1.181250, 1.190625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [26..34]` for `botB2bb1ba` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2bb1ba_od26_0 :
    botB2bb1ba_odBoxOk 26 ⟨54, 55, 2, 9, 7, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od26_1 :
    botB2bb1ba_odBoxOk 26 ⟨55, 56, 2, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od26_2 :
    botB2bb1ba_odBoxOk 26 ⟨28, 29, 1, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od26_3 :
    botB2bb1ba_odBoxOk 26 ⟨29, 30, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od26_4 :
    botB2bb1ba_odBoxOk 26 ⟨30, 31, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od26_5 :
    botB2bb1ba_odBoxOk 26 ⟨31, 33, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od26_6 :
    botB2bb1ba_odBoxOk 26 ⟨33, 36, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od26_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1ba_pPos botB2bb1ba_pNeg
      botB2bb1ba_pPosCol botB2bb1ba_pNegCol 20680 20736 47250 47625 40000 26
      36 1 27 1 botB2bb1ba_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od26_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1ba_od27_0 :
    botB2bb1ba_odBoxOk 27 ⟨56, 57, 2, 8, 6, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od27_1 :
    botB2bb1ba_odBoxOk 27 ⟨57, 58, 2, 8, 8, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od27_2 :
    botB2bb1ba_odBoxOk 27 ⟨58, 59, 2, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od27_3 :
    botB2bb1ba_odBoxOk 27 ⟨59, 61, 2, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od27_4 :
    botB2bb1ba_odBoxOk 27 ⟨61, 63, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od27_5 :
    botB2bb1ba_odBoxOk 27 ⟨63, 67, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od27_6 :
    botB2bb1ba_odBoxOk 27 ⟨67, 72, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od27_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1ba_pPos botB2bb1ba_pNeg
      botB2bb1ba_pPosCol botB2bb1ba_pNegCol 20680 20736 47250 47625 40000 27
      36 1 28 1 botB2bb1ba_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od27_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1ba_od28_0 :
    botB2bb1ba_odBoxOk 28 ⟨58, 59, 2, 7, 7, 3, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od28_1 :
    botB2bb1ba_odBoxOk 28 ⟨59, 60, 2, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od28_2 :
    botB2bb1ba_odBoxOk 28 ⟨30, 31, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od28_3 :
    botB2bb1ba_odBoxOk 28 ⟨31, 32, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od28_4 :
    botB2bb1ba_odBoxOk 28 ⟨32, 34, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od28_5 :
    botB2bb1ba_odBoxOk 28 ⟨34, 36, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od28_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1ba_pPos botB2bb1ba_pNeg
      botB2bb1ba_pPosCol botB2bb1ba_pNegCol 20680 20736 47250 47625 40000 28
      36 1 29 1 botB2bb1ba_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od28_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1ba_od29_0 :
    botB2bb1ba_odBoxOk 29 ⟨60, 61, 2, 6, 6, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od29_1 :
    botB2bb1ba_odBoxOk 29 ⟨61, 62, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od29_2 :
    botB2bb1ba_odBoxOk 29 ⟨62, 63, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od29_3 :
    botB2bb1ba_odBoxOk 29 ⟨63, 65, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od29_4 :
    botB2bb1ba_odBoxOk 29 ⟨65, 67, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od29_5 :
    botB2bb1ba_odBoxOk 29 ⟨67, 71, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od29_6 :
    botB2bb1ba_odBoxOk 29 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od29_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1ba_pPos botB2bb1ba_pNeg
      botB2bb1ba_pPosCol botB2bb1ba_pNegCol 20680 20736 47250 47625 40000 29
      36 1 30 1 botB2bb1ba_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od29_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1ba_od30_0 :
    botB2bb1ba_odBoxOk 30 ⟨62, 63, 2, 5, 5, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od30_1 :
    botB2bb1ba_odBoxOk 30 ⟨63, 64, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od30_2 :
    botB2bb1ba_odBoxOk 30 ⟨32, 33, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od30_3 :
    botB2bb1ba_odBoxOk 30 ⟨33, 34, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od30_4 :
    botB2bb1ba_odBoxOk 30 ⟨34, 36, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od30_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1ba_pPos botB2bb1ba_pNeg
      botB2bb1ba_pPosCol botB2bb1ba_pNegCol 20680 20736 47250 47625 40000 30
      36 1 31 1 botB2bb1ba_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od30_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1ba_od31_0 :
    botB2bb1ba_odBoxOk 31 ⟨64, 65, 2, 4, 4, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od31_1 :
    botB2bb1ba_odBoxOk 31 ⟨65, 66, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od31_2 :
    botB2bb1ba_odBoxOk 31 ⟨33, 34, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od31_3 :
    botB2bb1ba_odBoxOk 31 ⟨34, 35, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od31_4 :
    botB2bb1ba_odBoxOk 31 ⟨35, 36, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od31_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1ba_pPos botB2bb1ba_pNeg
      botB2bb1ba_pPosCol botB2bb1ba_pNegCol 20680 20736 47250 47625 40000 31
      36 1 32 1 botB2bb1ba_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od31_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1ba_od32_0 :
    botB2bb1ba_odBoxOk 32 ⟨66, 67, 2, 3, 3, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od32_1 :
    botB2bb1ba_odBoxOk 32 ⟨67, 68, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od32_2 :
    botB2bb1ba_odBoxOk 32 ⟨34, 35, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od32_3 :
    botB2bb1ba_odBoxOk 32 ⟨35, 36, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od32_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1ba_pPos botB2bb1ba_pNeg
      botB2bb1ba_pPosCol botB2bb1ba_pNegCol 20680 20736 47250 47625 40000 32
      36 1 33 1 botB2bb1ba_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od32_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1ba_od33_0 :
    botB2bb1ba_odBoxOk 33 ⟨68, 69, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od33_1 :
    botB2bb1ba_odBoxOk 33 ⟨69, 70, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od33_2 :
    botB2bb1ba_odBoxOk 33 ⟨35, 36, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od33_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1ba_pPos botB2bb1ba_pNeg
      botB2bb1ba_pPosCol botB2bb1ba_pNegCol 20680 20736 47250 47625 40000 33
      36 1 34 1 botB2bb1ba_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od33_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1ba_od34_0 :
    botB2bb1ba_odBoxOk 34 ⟨70, 71, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od34_1 :
    botB2bb1ba_odBoxOk 34 ⟨71, 72, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1ba_od34_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1ba_pPos botB2bb1ba_pNeg
      botB2bb1ba_pPosCol botB2bb1ba_pNegCol 20680 20736 47250 47625 40000 34
      36 1 35 1 botB2bb1ba_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1ba_od34_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1ba_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      botB2bb1ba_pPos botB2bb1ba_pNeg
      botB2bb1ba_pPosCol botB2bb1ba_pNegCol 20680 20736 47250 47625 40000
      36 1 botB2bb1ba_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact botB2bb1ba_od0_ok
  | 1 => exact botB2bb1ba_od1_ok
  | 2 => exact botB2bb1ba_od2_ok
  | 3 => exact botB2bb1ba_od3_ok
  | 4 => exact botB2bb1ba_od4_ok
  | 5 => exact botB2bb1ba_od5_ok
  | 6 => exact botB2bb1ba_od6_ok
  | 7 => exact botB2bb1ba_od7_ok
  | 8 => exact botB2bb1ba_od8_ok
  | 9 => exact botB2bb1ba_od9_ok
  | 10 => exact botB2bb1ba_od10_ok
  | 11 => exact botB2bb1ba_od11_ok
  | 12 => exact botB2bb1ba_od12_ok
  | 13 => exact botB2bb1ba_od13_ok
  | 14 => exact botB2bb1ba_od14_ok
  | 15 => exact botB2bb1ba_od15_ok
  | 16 => exact botB2bb1ba_od16_ok
  | 17 => exact botB2bb1ba_od17_ok
  | 18 => exact botB2bb1ba_od18_ok
  | 19 => exact botB2bb1ba_od19_ok
  | 20 => exact botB2bb1ba_od20_ok
  | 21 => exact botB2bb1ba_od21_ok
  | 22 => exact botB2bb1ba_od22_ok
  | 23 => exact botB2bb1ba_od23_ok
  | 24 => exact botB2bb1ba_od24_ok
  | 25 => exact botB2bb1ba_od25_ok
  | 26 => exact botB2bb1ba_od26_ok
  | 27 => exact botB2bb1ba_od27_ok
  | 28 => exact botB2bb1ba_od28_ok
  | 29 => exact botB2bb1ba_od29_ok
  | 30 => exact botB2bb1ba_od30_ok
  | 31 => exact botB2bb1ba_od31_ok
  | 32 => exact botB2bb1ba_od32_ok
  | 33 => exact botB2bb1ba_od33_ok
  | 34 => exact botB2bb1ba_od34_ok
  | _ + 35 => simp [botB2bb1ba_oddSpins] at hℓ

theorem botB2bb1ba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (20680 : ℝ) / 40000 ≤ ds) (hs1 : ds ≤ (20736 : ℝ) / 40000)
    (he0 : (47250 : ℝ) / 40000 ≤ de) (he1 : de ≤ (47625 : ℝ) / 40000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  botB2bb1ba_excluded_of_parts
    botB2bb1ba_coneE_ok botB2bb1ba_coneP_ok botB2bb1ba_coneN_ok
    botB2bb1ba_even_ok
    botB2bb1ba_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
