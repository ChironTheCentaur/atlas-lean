/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbbCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbbIso
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbbEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbbOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBottomSlabB2bb1bbbbOdd1

/-!
# Mixed Odd Continuum (Final) for `[0.5170, 0.5184] x [1.1976563, 1.2000000]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [35..38]` for `botB2bb1bbbb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem botB2bb1bbbb_od35_0 :
    botB2bb1bbbb_odBoxOk 35 ⟨72, 73, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbbb_od35_1 :
    botB2bb1bbbb_odBoxOk 35 ⟨73, 74, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbbb_od35_2 :
    botB2bb1bbbb_odBoxOk 35 ⟨37, 38, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbbb_od35_3 :
    botB2bb1bbbb_odBoxOk 35 ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbbb_od35_4 :
    botB2bb1bbbb_odBoxOk 35 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbbb_od35_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbbb_pPos botB2bb1bbbb_pNeg
      botB2bb1bbbb_pPosCol botB2bb1bbbb_pNegCol 82720 82944 191625 192000 160000 35
      40 1 36 1 botB2bb1bbbb_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbbb_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbbb_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbbb_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbbb_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbbb_od35_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbbb_od36_0 :
    botB2bb1bbbb_odBoxOk 36 ⟨74, 75, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbbb_od36_1 :
    botB2bb1bbbb_odBoxOk 36 ⟨75, 76, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbbb_od36_2 :
    botB2bb1bbbb_odBoxOk 36 ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbbb_od36_3 :
    botB2bb1bbbb_odBoxOk 36 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbbb_od36_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbbb_pPos botB2bb1bbbb_pNeg
      botB2bb1bbbb_pPosCol botB2bb1bbbb_pNegCol 82720 82944 191625 192000 160000 36
      40 1 37 1 botB2bb1bbbb_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbbb_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbbb_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbbb_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbbb_od36_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbbb_od37_0 :
    botB2bb1bbbb_odBoxOk 37 ⟨76, 77, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbbb_od37_1 :
    botB2bb1bbbb_odBoxOk 37 ⟨77, 78, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbbb_od37_2 :
    botB2bb1bbbb_odBoxOk 37 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbbb_od37_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbbb_pPos botB2bb1bbbb_pNeg
      botB2bb1bbbb_pPosCol botB2bb1bbbb_pNegCol 82720 82944 191625 192000 160000 37
      40 1 38 1 botB2bb1bbbb_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbbb_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbbb_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbbb_od37_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbbb_od38_0 :
    botB2bb1bbbb_odBoxOk 38 ⟨78, 79, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem botB2bb1bbbb_od38_1 :
    botB2bb1bbbb_odBoxOk 38 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem botB2bb1bbbb_od38_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      botB2bb1bbbb_pPos botB2bb1bbbb_pNeg
      botB2bb1bbbb_pPosCol botB2bb1bbbb_pNegCol 82720 82944 191625 192000 160000 38
      40 1 39 1 botB2bb1bbbb_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbbb_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) botB2bb1bbbb_od38_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem botB2bb1bbbb_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      botB2bb1bbbb_pPos botB2bb1bbbb_pNeg
      botB2bb1bbbb_pPosCol botB2bb1bbbb_pNegCol 82720 82944 191625 192000 160000
      40 1 botB2bb1bbbb_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact botB2bb1bbbb_od0_ok
  | 1 => exact botB2bb1bbbb_od1_ok
  | 2 => exact botB2bb1bbbb_od2_ok
  | 3 => exact botB2bb1bbbb_od3_ok
  | 4 => exact botB2bb1bbbb_od4_ok
  | 5 => exact botB2bb1bbbb_od5_ok
  | 6 => exact botB2bb1bbbb_od6_ok
  | 7 => exact botB2bb1bbbb_od7_ok
  | 8 => exact botB2bb1bbbb_od8_ok
  | 9 => exact botB2bb1bbbb_od9_ok
  | 10 => exact botB2bb1bbbb_od10_ok
  | 11 => exact botB2bb1bbbb_od11_ok
  | 12 => exact botB2bb1bbbb_od12_ok
  | 13 => exact botB2bb1bbbb_od13_ok
  | 14 => exact botB2bb1bbbb_od14_ok
  | 15 => exact botB2bb1bbbb_od15_ok
  | 16 => exact botB2bb1bbbb_od16_ok
  | 17 => exact botB2bb1bbbb_od17_ok
  | 18 => exact botB2bb1bbbb_od18_ok
  | 19 => exact botB2bb1bbbb_od19_ok
  | 20 => exact botB2bb1bbbb_od20_ok
  | 21 => exact botB2bb1bbbb_od21_ok
  | 22 => exact botB2bb1bbbb_od22_ok
  | 23 => exact botB2bb1bbbb_od23_ok
  | 24 => exact botB2bb1bbbb_od24_ok
  | 25 => exact botB2bb1bbbb_od25_ok
  | 26 => exact botB2bb1bbbb_od26_ok
  | 27 => exact botB2bb1bbbb_od27_ok
  | 28 => exact botB2bb1bbbb_od28_ok
  | 29 => exact botB2bb1bbbb_od29_ok
  | 30 => exact botB2bb1bbbb_od30_ok
  | 31 => exact botB2bb1bbbb_od31_ok
  | 32 => exact botB2bb1bbbb_od32_ok
  | 33 => exact botB2bb1bbbb_od33_ok
  | 34 => exact botB2bb1bbbb_od34_ok
  | 35 => exact botB2bb1bbbb_od35_ok
  | 36 => exact botB2bb1bbbb_od36_ok
  | 37 => exact botB2bb1bbbb_od37_ok
  | 38 => exact botB2bb1bbbb_od38_ok
  | _ + 39 => simp [botB2bb1bbbb_oddSpins] at hℓ

theorem botB2bb1bbbb_excluded.{u, v} {ds de : ℝ}
    (hs0 : (82720 : ℝ) / 160000 ≤ ds) (hs1 : ds ≤ (82944 : ℝ) / 160000)
    (he0 : (191625 : ℝ) / 160000 ≤ de) (he1 : de ≤ (192000 : ℝ) / 160000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  botB2bb1bbbb_excluded_of_parts
    botB2bb1bbbb_coneE_ok botB2bb1bbbb_coneP_ok botB2bb1bbbb_coneN_ok
    botB2bb1bbbb_iso_ok
    botB2bb1bbbb_even_ok
    botB2bb1bbbb_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
