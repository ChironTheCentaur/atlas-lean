/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1006Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1006Cone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1006Even
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1006Odd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1006Odd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1006Odd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1006Odd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1006Odd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1006Odd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1006Odd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1006Odd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1006Odd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1006Odd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1006Odd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1006Odd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1006Odd12

/-!
# Mixed Odd (Final) for `[0.516,0.517]x[1.403,1.4035]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [44..46]` for `m9t10_06` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t10_06_od44_0 :
    m9t10_06_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m9t10_06_od44_1 :
    m9t10_06_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od44_2 :
    m9t10_06_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od44_3 :
    m9t10_06_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_06_pPos m9t10_06_pNeg m9t10_06_pPosCol m9t10_06_pNegCol
      1032 1034 2806 2807 2000 44
      48 1 45 1 m9t10_06_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t10_06_od45_0 :
    m9t10_06_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m9t10_06_od45_1 :
    m9t10_06_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od45_2 :
    m9t10_06_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_06_pPos m9t10_06_pNeg m9t10_06_pPosCol m9t10_06_pNegCol
      1032 1034 2806 2807 2000 45
      48 1 46 1 m9t10_06_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t10_06_od46_0 :
    m9t10_06_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m9t10_06_od46_1 :
    m9t10_06_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t10_06_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t10_06_pPos m9t10_06_pNeg m9t10_06_pPosCol m9t10_06_pNegCol
      1032 1034 2806 2807 2000 46
      48 1 47 1 m9t10_06_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t10_06_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t10_06_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      m9t10_06_pPos m9t10_06_pNeg m9t10_06_pPosCol m9t10_06_pNegCol
      1032 1034 2806 2807 2000
      48 1 m9t10_06_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m9t10_06_od0_ok
  | 1 => exact m9t10_06_od1_ok
  | 2 => exact m9t10_06_od2_ok
  | 3 => exact m9t10_06_od3_ok
  | 4 => exact m9t10_06_od4_ok
  | 5 => exact m9t10_06_od5_ok
  | 6 => exact m9t10_06_od6_ok
  | 7 => exact m9t10_06_od7_ok
  | 8 => exact m9t10_06_od8_ok
  | 9 => exact m9t10_06_od9_ok
  | 10 => exact m9t10_06_od10_ok
  | 11 => exact m9t10_06_od11_ok
  | 12 => exact m9t10_06_od12_ok
  | 13 => exact m9t10_06_od13_ok
  | 14 => exact m9t10_06_od14_ok
  | 15 => exact m9t10_06_od15_ok
  | 16 => exact m9t10_06_od16_ok
  | 17 => exact m9t10_06_od17_ok
  | 18 => exact m9t10_06_od18_ok
  | 19 => exact m9t10_06_od19_ok
  | 20 => exact m9t10_06_od20_ok
  | 21 => exact m9t10_06_od21_ok
  | 22 => exact m9t10_06_od22_ok
  | 23 => exact m9t10_06_od23_ok
  | 24 => exact m9t10_06_od24_ok
  | 25 => exact m9t10_06_od25_ok
  | 26 => exact m9t10_06_od26_ok
  | 27 => exact m9t10_06_od27_ok
  | 28 => exact m9t10_06_od28_ok
  | 29 => exact m9t10_06_od29_ok
  | 30 => exact m9t10_06_od30_ok
  | 31 => exact m9t10_06_od31_ok
  | 32 => exact m9t10_06_od32_ok
  | 33 => exact m9t10_06_od33_ok
  | 34 => exact m9t10_06_od34_ok
  | 35 => exact m9t10_06_od35_ok
  | 36 => exact m9t10_06_od36_ok
  | 37 => exact m9t10_06_od37_ok
  | 38 => exact m9t10_06_od38_ok
  | 39 => exact m9t10_06_od39_ok
  | 40 => exact m9t10_06_od40_ok
  | 41 => exact m9t10_06_od41_ok
  | 42 => exact m9t10_06_od42_ok
  | 43 => exact m9t10_06_od43_ok
  | 44 => exact m9t10_06_od44_ok
  | 45 => exact m9t10_06_od45_ok
  | 46 => exact m9t10_06_od46_ok
  | _ + 47 => simp [m9t10_06_oddSpins] at hℓ

theorem m9t10_06_excluded.{u, v} {ds de : ℝ}
    (hs0 : (1032 : ℝ) / 2000 ≤ ds) (hs1 : ds ≤ (1034 : ℝ) / 2000)
    (he0 : (2806 : ℝ) / 2000 ≤ de) (he1 : de ≤ (2807 : ℝ) / 2000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m9t10_06_excluded_of_parts
    m9t10_06_coneE_ok m9t10_06_coneP_ok m9t10_06_coneN_ok
    m9t10_06_even_ok
    m9t10_06_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
