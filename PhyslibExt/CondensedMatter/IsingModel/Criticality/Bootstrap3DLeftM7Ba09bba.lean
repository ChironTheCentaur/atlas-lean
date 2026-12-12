/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09bbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09bbaCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09bbaEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09bbaOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09bbaOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09bbaOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09bbaOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09bbaOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09bbaOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09bbaOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09bbaOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09bbaOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09bbaOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09bbaOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09bbaOdd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09bbaOdd12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09bbaOdd13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba09bbaOdd14

/-!
# Mixed Odd (Final) for `[0.51425,0.515]x[1.2925,1.29375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [42..46]` for `m7ba_09bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_09bba_od42_0 :
    m7ba_09bba_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od42_1 :
    m7ba_09bba_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od42_2 :
    m7ba_09bba_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od42_3 :
    m7ba_09bba_odBoxOk 42
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od42_4 :
    m7ba_09bba_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09bba_pPos m7ba_09bba_pNeg m7ba_09bba_pPosCol m7ba_09bba_pNegCol
      2057 2060 5170 5175 4000 42
      48 1 43 1 m7ba_09bba_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09bba_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09bba_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09bba_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09bba_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09bba_od42_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_09bba_od43_0 :
    m7ba_09bba_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od43_1 :
    m7ba_09bba_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od43_2 :
    m7ba_09bba_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od43_3 :
    m7ba_09bba_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od43_4 :
    m7ba_09bba_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09bba_pPos m7ba_09bba_pNeg m7ba_09bba_pPosCol m7ba_09bba_pNegCol
      2057 2060 5170 5175 4000 43
      48 1 44 1 m7ba_09bba_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09bba_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09bba_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09bba_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09bba_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09bba_od43_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_09bba_od44_0 :
    m7ba_09bba_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od44_1 :
    m7ba_09bba_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od44_2 :
    m7ba_09bba_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od44_3 :
    m7ba_09bba_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09bba_pPos m7ba_09bba_pNeg m7ba_09bba_pPosCol m7ba_09bba_pNegCol
      2057 2060 5170 5175 4000 44
      48 1 45 1 m7ba_09bba_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09bba_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09bba_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09bba_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09bba_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_09bba_od45_0 :
    m7ba_09bba_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od45_1 :
    m7ba_09bba_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od45_2 :
    m7ba_09bba_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09bba_pPos m7ba_09bba_pNeg m7ba_09bba_pPosCol m7ba_09bba_pNegCol
      2057 2060 5170 5175 4000 45
      48 1 46 1 m7ba_09bba_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09bba_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09bba_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09bba_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_09bba_od46_0 :
    m7ba_09bba_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od46_1 :
    m7ba_09bba_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_09bba_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_09bba_pPos m7ba_09bba_pNeg m7ba_09bba_pPosCol m7ba_09bba_pNegCol
      2057 2060 5170 5175 4000 46
      48 1 47 1 m7ba_09bba_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09bba_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_09bba_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_09bba_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      m7ba_09bba_pPos m7ba_09bba_pNeg m7ba_09bba_pPosCol m7ba_09bba_pNegCol
      2057 2060 5170 5175 4000
      48 1 m7ba_09bba_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m7ba_09bba_od0_ok
  | 1 => exact m7ba_09bba_od1_ok
  | 2 => exact m7ba_09bba_od2_ok
  | 3 => exact m7ba_09bba_od3_ok
  | 4 => exact m7ba_09bba_od4_ok
  | 5 => exact m7ba_09bba_od5_ok
  | 6 => exact m7ba_09bba_od6_ok
  | 7 => exact m7ba_09bba_od7_ok
  | 8 => exact m7ba_09bba_od8_ok
  | 9 => exact m7ba_09bba_od9_ok
  | 10 => exact m7ba_09bba_od10_ok
  | 11 => exact m7ba_09bba_od11_ok
  | 12 => exact m7ba_09bba_od12_ok
  | 13 => exact m7ba_09bba_od13_ok
  | 14 => exact m7ba_09bba_od14_ok
  | 15 => exact m7ba_09bba_od15_ok
  | 16 => exact m7ba_09bba_od16_ok
  | 17 => exact m7ba_09bba_od17_ok
  | 18 => exact m7ba_09bba_od18_ok
  | 19 => exact m7ba_09bba_od19_ok
  | 20 => exact m7ba_09bba_od20_ok
  | 21 => exact m7ba_09bba_od21_ok
  | 22 => exact m7ba_09bba_od22_ok
  | 23 => exact m7ba_09bba_od23_ok
  | 24 => exact m7ba_09bba_od24_ok
  | 25 => exact m7ba_09bba_od25_ok
  | 26 => exact m7ba_09bba_od26_ok
  | 27 => exact m7ba_09bba_od27_ok
  | 28 => exact m7ba_09bba_od28_ok
  | 29 => exact m7ba_09bba_od29_ok
  | 30 => exact m7ba_09bba_od30_ok
  | 31 => exact m7ba_09bba_od31_ok
  | 32 => exact m7ba_09bba_od32_ok
  | 33 => exact m7ba_09bba_od33_ok
  | 34 => exact m7ba_09bba_od34_ok
  | 35 => exact m7ba_09bba_od35_ok
  | 36 => exact m7ba_09bba_od36_ok
  | 37 => exact m7ba_09bba_od37_ok
  | 38 => exact m7ba_09bba_od38_ok
  | 39 => exact m7ba_09bba_od39_ok
  | 40 => exact m7ba_09bba_od40_ok
  | 41 => exact m7ba_09bba_od41_ok
  | 42 => exact m7ba_09bba_od42_ok
  | 43 => exact m7ba_09bba_od43_ok
  | 44 => exact m7ba_09bba_od44_ok
  | 45 => exact m7ba_09bba_od45_ok
  | 46 => exact m7ba_09bba_od46_ok
  | _ + 47 => simp [m7ba_09bba_oddSpins] at hℓ

theorem m7ba_09bba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2057 : ℝ) / 4000 ≤ ds) (hs1 : ds ≤ (2060 : ℝ) / 4000)
    (he0 : (5170 : ℝ) / 4000 ≤ de) (he1 : de ≤ (5175 : ℝ) / 4000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m7ba_09bba_excluded_of_parts
    m7ba_09bba_coneE_ok m7ba_09bba_coneP_ok m7ba_09bba_coneN_ok
    m7ba_09bba_even_ok
    m7ba_09bba_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
