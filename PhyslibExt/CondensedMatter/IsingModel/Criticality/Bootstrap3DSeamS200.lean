/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Cone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Even
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Odd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Odd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Odd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Odd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Odd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Odd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Odd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Odd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Odd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Odd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Odd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Odd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Odd12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Odd13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Odd14

/-!
# Mixed Odd (Final) for `[0.5145,0.515]x[1.3695,1.37075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [43..46]` for `sms2_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms2_00_od43_0 :
    sms2_00_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od43_1 :
    sms2_00_odBoxOk 43
      ⟨178, 179, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od43_2 :
    sms2_00_odBoxOk 43
      ⟨179, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od43_3 :
    sms2_00_odBoxOk 43
      ⟨181, 183, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od43_4 :
    sms2_00_odBoxOk 43
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od43_5 :
    sms2_00_odBoxOk 43
      ⟨374, 379, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od43_6 :
    sms2_00_odBoxOk 43
      ⟨379, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 43
      48 1 44 1 sms2_00_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od43_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od43_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od43_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms2_00_od44_0 :
    sms2_00_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od44_1 :
    sms2_00_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od44_2 :
    sms2_00_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od44_3 :
    sms2_00_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 44
      48 1 45 1 sms2_00_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms2_00_od45_0 :
    sms2_00_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od45_1 :
    sms2_00_odBoxOk 45
      ⟨186, 187, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od45_2 :
    sms2_00_odBoxOk 45
      ⟨187, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od45_3 :
    sms2_00_odBoxOk 45
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 45
      48 1 46 1 sms2_00_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od45_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od45_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms2_00_od46_0 :
    sms2_00_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od46_1 :
    sms2_00_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 46
      48 1 47 1 sms2_00_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms2_00_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000
      48 1 sms2_00_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact sms2_00_od0_ok
  | 1 => exact sms2_00_od1_ok
  | 2 => exact sms2_00_od2_ok
  | 3 => exact sms2_00_od3_ok
  | 4 => exact sms2_00_od4_ok
  | 5 => exact sms2_00_od5_ok
  | 6 => exact sms2_00_od6_ok
  | 7 => exact sms2_00_od7_ok
  | 8 => exact sms2_00_od8_ok
  | 9 => exact sms2_00_od9_ok
  | 10 => exact sms2_00_od10_ok
  | 11 => exact sms2_00_od11_ok
  | 12 => exact sms2_00_od12_ok
  | 13 => exact sms2_00_od13_ok
  | 14 => exact sms2_00_od14_ok
  | 15 => exact sms2_00_od15_ok
  | 16 => exact sms2_00_od16_ok
  | 17 => exact sms2_00_od17_ok
  | 18 => exact sms2_00_od18_ok
  | 19 => exact sms2_00_od19_ok
  | 20 => exact sms2_00_od20_ok
  | 21 => exact sms2_00_od21_ok
  | 22 => exact sms2_00_od22_ok
  | 23 => exact sms2_00_od23_ok
  | 24 => exact sms2_00_od24_ok
  | 25 => exact sms2_00_od25_ok
  | 26 => exact sms2_00_od26_ok
  | 27 => exact sms2_00_od27_ok
  | 28 => exact sms2_00_od28_ok
  | 29 => exact sms2_00_od29_ok
  | 30 => exact sms2_00_od30_ok
  | 31 => exact sms2_00_od31_ok
  | 32 => exact sms2_00_od32_ok
  | 33 => exact sms2_00_od33_ok
  | 34 => exact sms2_00_od34_ok
  | 35 => exact sms2_00_od35_ok
  | 36 => exact sms2_00_od36_ok
  | 37 => exact sms2_00_od37_ok
  | 38 => exact sms2_00_od38_ok
  | 39 => exact sms2_00_od39_ok
  | 40 => exact sms2_00_od40_ok
  | 41 => exact sms2_00_od41_ok
  | 42 => exact sms2_00_od42_ok
  | 43 => exact sms2_00_od43_ok
  | 44 => exact sms2_00_od44_ok
  | 45 => exact sms2_00_od45_ok
  | 46 => exact sms2_00_od46_ok
  | _ + 47 => simp [sms2_00_oddSpins] at hℓ

theorem sms2_00_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2058 : ℝ) / 4000 ≤ ds) (hs1 : ds ≤ (2060 : ℝ) / 4000)
    (he0 : (5478 : ℝ) / 4000 ≤ de) (he1 : de ≤ (5483 : ℝ) / 4000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  sms2_00_excluded_of_parts
    sms2_00_coneE_ok sms2_00_coneP_ok sms2_00_coneN_ok
    sms2_00_even_ok
    sms2_00_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
