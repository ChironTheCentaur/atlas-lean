/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbbCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbbIso
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbbEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbbOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2ba1bbbOdd1

/-!
# Mixed Odd Continuum (Final) for `[0.5170, 0.5184] x [1.120313, 1.125000]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [31..38]` for `botB2ba1bbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2ba1bbb_od31_0 :
    botB2ba1bbb_odBoxOk 31 ⟨64, 65, 2, 8, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od31_1 :
    botB2ba1bbb_odBoxOk 31 ⟨65, 66, 2, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od31_2 :
    botB2ba1bbb_odBoxOk 31 ⟨33, 34, 1, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od31_3 :
    botB2ba1bbb_odBoxOk 31 ⟨34, 35, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od31_4 :
    botB2ba1bbb_odBoxOk 31 ⟨35, 36, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od31_5 :
    botB2ba1bbb_odBoxOk 31 ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od31_6 :
    botB2ba1bbb_odBoxOk 31 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od31_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 31
      40 1 32 1 botB2ba1bbb_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od31_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od32_0 :
    botB2ba1bbb_odBoxOk 32 ⟨66, 67, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od32_1 :
    botB2ba1bbb_odBoxOk 32 ⟨67, 68, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od32_2 :
    botB2ba1bbb_odBoxOk 32 ⟨34, 35, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od32_3 :
    botB2ba1bbb_odBoxOk 32 ⟨35, 36, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od32_4 :
    botB2ba1bbb_odBoxOk 32 ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od32_5 :
    botB2ba1bbb_odBoxOk 32 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od32_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 32
      40 1 33 1 botB2ba1bbb_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od32_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od33_0 :
    botB2ba1bbb_odBoxOk 33 ⟨68, 69, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od33_1 :
    botB2ba1bbb_odBoxOk 33 ⟨69, 70, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od33_2 :
    botB2ba1bbb_odBoxOk 33 ⟨35, 36, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od33_3 :
    botB2ba1bbb_odBoxOk 33 ⟨36, 37, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od33_4 :
    botB2ba1bbb_odBoxOk 33 ⟨37, 39, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od33_5 :
    botB2ba1bbb_odBoxOk 33 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od33_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 33
      40 1 34 1 botB2ba1bbb_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od33_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od34_0 :
    botB2ba1bbb_odBoxOk 34 ⟨70, 71, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od34_1 :
    botB2ba1bbb_odBoxOk 34 ⟨71, 72, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od34_2 :
    botB2ba1bbb_odBoxOk 34 ⟨36, 37, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od34_3 :
    botB2ba1bbb_odBoxOk 34 ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od34_4 :
    botB2ba1bbb_odBoxOk 34 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od34_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 34
      40 1 35 1 botB2ba1bbb_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od34_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od35_0 :
    botB2ba1bbb_odBoxOk 35 ⟨72, 73, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od35_1 :
    botB2ba1bbb_odBoxOk 35 ⟨73, 74, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od35_2 :
    botB2ba1bbb_odBoxOk 35 ⟨37, 38, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od35_3 :
    botB2ba1bbb_odBoxOk 35 ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od35_4 :
    botB2ba1bbb_odBoxOk 35 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od35_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 35
      40 1 36 1 botB2ba1bbb_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od35_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od36_0 :
    botB2ba1bbb_odBoxOk 36 ⟨74, 75, 2, 3, 3, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od36_1 :
    botB2ba1bbb_odBoxOk 36 ⟨75, 76, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od36_2 :
    botB2ba1bbb_odBoxOk 36 ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od36_3 :
    botB2ba1bbb_odBoxOk 36 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od36_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 36
      40 1 37 1 botB2ba1bbb_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od36_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od37_0 :
    botB2ba1bbb_odBoxOk 37 ⟨76, 77, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od37_1 :
    botB2ba1bbb_odBoxOk 37 ⟨77, 78, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od37_2 :
    botB2ba1bbb_odBoxOk 37 ⟨39, 40, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od37_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 37
      40 1 38 1 botB2ba1bbb_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od37_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_od38_0 :
    botB2ba1bbb_odBoxOk 38 ⟨78, 79, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od38_1 :
    botB2ba1bbb_odBoxOk 38 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2ba1bbb_od38_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000 38
      40 1 39 1 botB2ba1bbb_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2ba1bbb_od38_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2ba1bbb_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      botB2ba1bbb_pPos botB2ba1bbb_pNeg
      botB2ba1bbb_pPosCol botB2ba1bbb_pNegCol 41360 41472 89625 90000 80000
      40 1 botB2ba1bbb_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact botB2ba1bbb_od0_ok
  | 1 => exact botB2ba1bbb_od1_ok
  | 2 => exact botB2ba1bbb_od2_ok
  | 3 => exact botB2ba1bbb_od3_ok
  | 4 => exact botB2ba1bbb_od4_ok
  | 5 => exact botB2ba1bbb_od5_ok
  | 6 => exact botB2ba1bbb_od6_ok
  | 7 => exact botB2ba1bbb_od7_ok
  | 8 => exact botB2ba1bbb_od8_ok
  | 9 => exact botB2ba1bbb_od9_ok
  | 10 => exact botB2ba1bbb_od10_ok
  | 11 => exact botB2ba1bbb_od11_ok
  | 12 => exact botB2ba1bbb_od12_ok
  | 13 => exact botB2ba1bbb_od13_ok
  | 14 => exact botB2ba1bbb_od14_ok
  | 15 => exact botB2ba1bbb_od15_ok
  | 16 => exact botB2ba1bbb_od16_ok
  | 17 => exact botB2ba1bbb_od17_ok
  | 18 => exact botB2ba1bbb_od18_ok
  | 19 => exact botB2ba1bbb_od19_ok
  | 20 => exact botB2ba1bbb_od20_ok
  | 21 => exact botB2ba1bbb_od21_ok
  | 22 => exact botB2ba1bbb_od22_ok
  | 23 => exact botB2ba1bbb_od23_ok
  | 24 => exact botB2ba1bbb_od24_ok
  | 25 => exact botB2ba1bbb_od25_ok
  | 26 => exact botB2ba1bbb_od26_ok
  | 27 => exact botB2ba1bbb_od27_ok
  | 28 => exact botB2ba1bbb_od28_ok
  | 29 => exact botB2ba1bbb_od29_ok
  | 30 => exact botB2ba1bbb_od30_ok
  | 31 => exact botB2ba1bbb_od31_ok
  | 32 => exact botB2ba1bbb_od32_ok
  | 33 => exact botB2ba1bbb_od33_ok
  | 34 => exact botB2ba1bbb_od34_ok
  | 35 => exact botB2ba1bbb_od35_ok
  | 36 => exact botB2ba1bbb_od36_ok
  | 37 => exact botB2ba1bbb_od37_ok
  | 38 => exact botB2ba1bbb_od38_ok
  | _ + 39 => simp [botB2ba1bbb_oddSpins] at hℓ

theorem botB2ba1bbb_excluded.{u, v} {ds de : ℝ}
    (hs0 : (41360 : ℝ) / 80000 ≤ ds) (hs1 : ds ≤ (41472 : ℝ) / 80000)
    (he0 : (89625 : ℝ) / 80000 ≤ de) (he1 : de ≤ (90000 : ℝ) / 80000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  botB2ba1bbb_excluded_of_parts
    botB2ba1bbb_coneE_ok botB2ba1bbb_coneP_ok botB2ba1bbb_coneN_ok
    botB2ba1bbb_iso_ok
    botB2ba1bbb_even_ok
    botB2ba1bbb_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
