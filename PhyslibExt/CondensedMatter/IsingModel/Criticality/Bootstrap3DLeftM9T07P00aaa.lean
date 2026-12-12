/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaOdd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaOdd12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P00aaaOdd13

/-!
# Mixed Odd (Final) for `[0.515,0.51525]x[1.3965,1.39675]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [42..46]` for `m9t07p_00aaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_00aaa_od42_0 :
    m9t07p_00aaa_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od42_1 :
    m9t07p_00aaa_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od42_2 :
    m9t07p_00aaa_odBoxOk 42
      ⟨88, 89, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od42_3 :
    m9t07p_00aaa_odBoxOk 42
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od42_4 :
    m9t07p_00aaa_odBoxOk 42
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od42_5 :
    m9t07p_00aaa_odBoxOk 42
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od42_6 :
    m9t07p_00aaa_odBoxOk 42
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_00aaa_pPos m9t07p_00aaa_pNeg m9t07p_00aaa_pPosCol m9t07p_00aaa_pNegCol
      2060 2061 5586 5587 4000 42
      48 1 43 1 m9t07p_00aaa_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od42_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od42_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od42_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_00aaa_od43_0 :
    m9t07p_00aaa_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od43_1 :
    m9t07p_00aaa_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od43_2 :
    m9t07p_00aaa_odBoxOk 43
      ⟨90, 91, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od43_3 :
    m9t07p_00aaa_odBoxOk 43
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od43_4 :
    m9t07p_00aaa_odBoxOk 43
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od43_5 :
    m9t07p_00aaa_odBoxOk 43
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_00aaa_pPos m9t07p_00aaa_pNeg m9t07p_00aaa_pPosCol m9t07p_00aaa_pNegCol
      2060 2061 5586 5587 4000 43
      48 1 44 1 m9t07p_00aaa_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od43_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od43_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_00aaa_od44_0 :
    m9t07p_00aaa_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od44_1 :
    m9t07p_00aaa_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od44_2 :
    m9t07p_00aaa_odBoxOk 44
      ⟨92, 93, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od44_3 :
    m9t07p_00aaa_odBoxOk 44
      ⟨93, 95, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od44_4 :
    m9t07p_00aaa_odBoxOk 44
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_00aaa_pPos m9t07p_00aaa_pNeg m9t07p_00aaa_pPosCol m9t07p_00aaa_pNegCol
      2060 2061 5586 5587 4000 44
      48 1 45 1 m9t07p_00aaa_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od44_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od44_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_00aaa_od45_0 :
    m9t07p_00aaa_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od45_1 :
    m9t07p_00aaa_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od45_2 :
    m9t07p_00aaa_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_00aaa_pPos m9t07p_00aaa_pNeg m9t07p_00aaa_pPosCol m9t07p_00aaa_pNegCol
      2060 2061 5586 5587 4000 45
      48 1 46 1 m9t07p_00aaa_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_00aaa_od46_0 :
    m9t07p_00aaa_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od46_1 :
    m9t07p_00aaa_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_00aaa_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_00aaa_pPos m9t07p_00aaa_pNeg m9t07p_00aaa_pPosCol m9t07p_00aaa_pNegCol
      2060 2061 5586 5587 4000 46
      48 1 47 1 m9t07p_00aaa_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_00aaa_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_00aaa_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      m9t07p_00aaa_pPos m9t07p_00aaa_pNeg m9t07p_00aaa_pPosCol m9t07p_00aaa_pNegCol
      2060 2061 5586 5587 4000
      48 1 m9t07p_00aaa_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m9t07p_00aaa_od0_ok
  | 1 => exact m9t07p_00aaa_od1_ok
  | 2 => exact m9t07p_00aaa_od2_ok
  | 3 => exact m9t07p_00aaa_od3_ok
  | 4 => exact m9t07p_00aaa_od4_ok
  | 5 => exact m9t07p_00aaa_od5_ok
  | 6 => exact m9t07p_00aaa_od6_ok
  | 7 => exact m9t07p_00aaa_od7_ok
  | 8 => exact m9t07p_00aaa_od8_ok
  | 9 => exact m9t07p_00aaa_od9_ok
  | 10 => exact m9t07p_00aaa_od10_ok
  | 11 => exact m9t07p_00aaa_od11_ok
  | 12 => exact m9t07p_00aaa_od12_ok
  | 13 => exact m9t07p_00aaa_od13_ok
  | 14 => exact m9t07p_00aaa_od14_ok
  | 15 => exact m9t07p_00aaa_od15_ok
  | 16 => exact m9t07p_00aaa_od16_ok
  | 17 => exact m9t07p_00aaa_od17_ok
  | 18 => exact m9t07p_00aaa_od18_ok
  | 19 => exact m9t07p_00aaa_od19_ok
  | 20 => exact m9t07p_00aaa_od20_ok
  | 21 => exact m9t07p_00aaa_od21_ok
  | 22 => exact m9t07p_00aaa_od22_ok
  | 23 => exact m9t07p_00aaa_od23_ok
  | 24 => exact m9t07p_00aaa_od24_ok
  | 25 => exact m9t07p_00aaa_od25_ok
  | 26 => exact m9t07p_00aaa_od26_ok
  | 27 => exact m9t07p_00aaa_od27_ok
  | 28 => exact m9t07p_00aaa_od28_ok
  | 29 => exact m9t07p_00aaa_od29_ok
  | 30 => exact m9t07p_00aaa_od30_ok
  | 31 => exact m9t07p_00aaa_od31_ok
  | 32 => exact m9t07p_00aaa_od32_ok
  | 33 => exact m9t07p_00aaa_od33_ok
  | 34 => exact m9t07p_00aaa_od34_ok
  | 35 => exact m9t07p_00aaa_od35_ok
  | 36 => exact m9t07p_00aaa_od36_ok
  | 37 => exact m9t07p_00aaa_od37_ok
  | 38 => exact m9t07p_00aaa_od38_ok
  | 39 => exact m9t07p_00aaa_od39_ok
  | 40 => exact m9t07p_00aaa_od40_ok
  | 41 => exact m9t07p_00aaa_od41_ok
  | 42 => exact m9t07p_00aaa_od42_ok
  | 43 => exact m9t07p_00aaa_od43_ok
  | 44 => exact m9t07p_00aaa_od44_ok
  | 45 => exact m9t07p_00aaa_od45_ok
  | 46 => exact m9t07p_00aaa_od46_ok
  | _ + 47 => simp [m9t07p_00aaa_oddSpins] at hℓ

theorem m9t07p_00aaa_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2060 : ℝ) / 4000 ≤ ds) (hs1 : ds ≤ (2061 : ℝ) / 4000)
    (he0 : (5586 : ℝ) / 4000 ≤ de) (he1 : de ≤ (5587 : ℝ) / 4000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m9t07p_00aaa_excluded_of_parts
    m9t07p_00aaa_coneE_ok m9t07p_00aaa_coneP_ok m9t07p_00aaa_coneN_ok
    m9t07p_00aaa_even_ok
    m9t07p_00aaa_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
