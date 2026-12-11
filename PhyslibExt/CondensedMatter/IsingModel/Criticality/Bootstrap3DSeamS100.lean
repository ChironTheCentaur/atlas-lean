/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Cone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Even
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Odd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Odd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Odd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Odd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Odd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Odd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Odd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Odd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Odd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Odd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Odd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Odd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Odd12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Odd13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Odd14

/-!
# Mixed Odd (Final) for `[0.5145,0.515]x[1.368,1.3695]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [41..46]` for `sms1_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms1_00_od41_0 :
    sms1_00_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od41_1 :
    sms1_00_odBoxOk 41
      ⟨170, 171, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od41_2 :
    sms1_00_odBoxOk 41
      ⟨171, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od41_3 :
    sms1_00_odBoxOk 41
      ⟨173, 175, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od41_4 :
    sms1_00_odBoxOk 41
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od41_5 :
    sms1_00_odBoxOk 41
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od41_6 :
    sms1_00_odBoxOk 41
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od41_7 :
    sms1_00_odBoxOk 41
      ⟨374, 379, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od41_8 :
    sms1_00_odBoxOk 41
      ⟨379, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 41
      48 1 42 1 sms1_00_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od41_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od41_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od41_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms1_00_od42_0 :
    sms1_00_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od42_1 :
    sms1_00_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od42_2 :
    sms1_00_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od42_3 :
    sms1_00_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od42_4 :
    sms1_00_odBoxOk 42
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 42
      48 1 43 1 sms1_00_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od42_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms1_00_od43_0 :
    sms1_00_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od43_1 :
    sms1_00_odBoxOk 43
      ⟨178, 179, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od43_2 :
    sms1_00_odBoxOk 43
      ⟨179, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od43_3 :
    sms1_00_odBoxOk 43
      ⟨181, 183, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od43_4 :
    sms1_00_odBoxOk 43
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od43_5 :
    sms1_00_odBoxOk 43
      ⟨374, 379, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od43_6 :
    sms1_00_odBoxOk 43
      ⟨379, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 43
      48 1 44 1 sms1_00_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od43_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od43_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od43_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms1_00_od44_0 :
    sms1_00_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od44_1 :
    sms1_00_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od44_2 :
    sms1_00_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od44_3 :
    sms1_00_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 44
      48 1 45 1 sms1_00_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms1_00_od45_0 :
    sms1_00_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od45_1 :
    sms1_00_odBoxOk 45
      ⟨186, 187, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od45_2 :
    sms1_00_odBoxOk 45
      ⟨187, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od45_3 :
    sms1_00_odBoxOk 45
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 45
      48 1 46 1 sms1_00_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od45_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od45_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms1_00_od46_0 :
    sms1_00_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem sms1_00_od46_1 :
    sms1_00_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem sms1_00_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000 46
      48 1 47 1 sms1_00_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms1_00_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem sms1_00_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      sms1_00_pPos sms1_00_pNeg sms1_00_pPosCol sms1_00_pNegCol
      1029 1030 2736 2739 2000
      48 1 sms1_00_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact sms1_00_od0_ok
  | 1 => exact sms1_00_od1_ok
  | 2 => exact sms1_00_od2_ok
  | 3 => exact sms1_00_od3_ok
  | 4 => exact sms1_00_od4_ok
  | 5 => exact sms1_00_od5_ok
  | 6 => exact sms1_00_od6_ok
  | 7 => exact sms1_00_od7_ok
  | 8 => exact sms1_00_od8_ok
  | 9 => exact sms1_00_od9_ok
  | 10 => exact sms1_00_od10_ok
  | 11 => exact sms1_00_od11_ok
  | 12 => exact sms1_00_od12_ok
  | 13 => exact sms1_00_od13_ok
  | 14 => exact sms1_00_od14_ok
  | 15 => exact sms1_00_od15_ok
  | 16 => exact sms1_00_od16_ok
  | 17 => exact sms1_00_od17_ok
  | 18 => exact sms1_00_od18_ok
  | 19 => exact sms1_00_od19_ok
  | 20 => exact sms1_00_od20_ok
  | 21 => exact sms1_00_od21_ok
  | 22 => exact sms1_00_od22_ok
  | 23 => exact sms1_00_od23_ok
  | 24 => exact sms1_00_od24_ok
  | 25 => exact sms1_00_od25_ok
  | 26 => exact sms1_00_od26_ok
  | 27 => exact sms1_00_od27_ok
  | 28 => exact sms1_00_od28_ok
  | 29 => exact sms1_00_od29_ok
  | 30 => exact sms1_00_od30_ok
  | 31 => exact sms1_00_od31_ok
  | 32 => exact sms1_00_od32_ok
  | 33 => exact sms1_00_od33_ok
  | 34 => exact sms1_00_od34_ok
  | 35 => exact sms1_00_od35_ok
  | 36 => exact sms1_00_od36_ok
  | 37 => exact sms1_00_od37_ok
  | 38 => exact sms1_00_od38_ok
  | 39 => exact sms1_00_od39_ok
  | 40 => exact sms1_00_od40_ok
  | 41 => exact sms1_00_od41_ok
  | 42 => exact sms1_00_od42_ok
  | 43 => exact sms1_00_od43_ok
  | 44 => exact sms1_00_od44_ok
  | 45 => exact sms1_00_od45_ok
  | 46 => exact sms1_00_od46_ok
  | _ + 47 => simp [sms1_00_oddSpins] at hℓ

theorem sms1_00_excluded.{u, v} {ds de : ℝ}
    (hs0 : (1029 : ℝ) / 2000 ≤ ds) (hs1 : ds ≤ (1030 : ℝ) / 2000)
    (he0 : (2736 : ℝ) / 2000 ≤ de) (he1 : de ≤ (2739 : ℝ) / 2000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  sms1_00_excluded_of_parts
    sms1_00_coneE_ok sms1_00_coneP_ok sms1_00_coneN_ok
    sms1_00_even_ok
    sms1_00_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
