/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbaaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbaaCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbaaEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbaaOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbaaOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbaaOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbaaOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbaaOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbaaOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbaaOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbaaOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbaaOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbaaOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbaaOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbaaOdd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0904bbaaOdd12

/-!
# Mixed Odd (Final) for `[0.51675,0.516875]x[1.4,1.40025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [40..46]` for `m9t09_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t09_04bbaa_od40_0 :
    m9t09_04bbaa_odBoxOk 40
      ⟨82, 83, 2, 7, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od40_1 :
    m9t09_04bbaa_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od40_2 :
    m9t09_04bbaa_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od40_3 :
    m9t09_04bbaa_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od40_4 :
    m9t09_04bbaa_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od40_5 :
    m9t09_04bbaa_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od40_6 :
    m9t09_04bbaa_odBoxOk 40
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od40_7 :
    m9t09_04bbaa_odBoxOk 40
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaa_pPos m9t09_04bbaa_pNeg m9t09_04bbaa_pPosCol m9t09_04bbaa_pNegCol
      4134 4135 11200 11202 8000 40
      48 1 41 1 m9t09_04bbaa_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od40_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od40_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od40_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_04bbaa_od41_0 :
    m9t09_04bbaa_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od41_1 :
    m9t09_04bbaa_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od41_2 :
    m9t09_04bbaa_odBoxOk 41
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od41_3 :
    m9t09_04bbaa_odBoxOk 41
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od41_4 :
    m9t09_04bbaa_odBoxOk 41
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od41_5 :
    m9t09_04bbaa_odBoxOk 41
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od41_6 :
    m9t09_04bbaa_odBoxOk 41
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaa_pPos m9t09_04bbaa_pNeg m9t09_04bbaa_pPosCol m9t09_04bbaa_pNegCol
      4134 4135 11200 11202 8000 41
      48 1 42 1 m9t09_04bbaa_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od41_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_04bbaa_od42_0 :
    m9t09_04bbaa_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od42_1 :
    m9t09_04bbaa_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od42_2 :
    m9t09_04bbaa_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od42_3 :
    m9t09_04bbaa_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od42_4 :
    m9t09_04bbaa_odBoxOk 42
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od42_5 :
    m9t09_04bbaa_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaa_pPos m9t09_04bbaa_pNeg m9t09_04bbaa_pPosCol m9t09_04bbaa_pNegCol
      4134 4135 11200 11202 8000 42
      48 1 43 1 m9t09_04bbaa_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od42_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od42_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_04bbaa_od43_0 :
    m9t09_04bbaa_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od43_1 :
    m9t09_04bbaa_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od43_2 :
    m9t09_04bbaa_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od43_3 :
    m9t09_04bbaa_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od43_4 :
    m9t09_04bbaa_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaa_pPos m9t09_04bbaa_pNeg m9t09_04bbaa_pPosCol m9t09_04bbaa_pNegCol
      4134 4135 11200 11202 8000 43
      48 1 44 1 m9t09_04bbaa_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od43_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_04bbaa_od44_0 :
    m9t09_04bbaa_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od44_1 :
    m9t09_04bbaa_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od44_2 :
    m9t09_04bbaa_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od44_3 :
    m9t09_04bbaa_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaa_pPos m9t09_04bbaa_pNeg m9t09_04bbaa_pPosCol m9t09_04bbaa_pNegCol
      4134 4135 11200 11202 8000 44
      48 1 45 1 m9t09_04bbaa_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_04bbaa_od45_0 :
    m9t09_04bbaa_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od45_1 :
    m9t09_04bbaa_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od45_2 :
    m9t09_04bbaa_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaa_pPos m9t09_04bbaa_pNeg m9t09_04bbaa_pPosCol m9t09_04bbaa_pNegCol
      4134 4135 11200 11202 8000 45
      48 1 46 1 m9t09_04bbaa_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_04bbaa_od46_0 :
    m9t09_04bbaa_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od46_1 :
    m9t09_04bbaa_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_04bbaa_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaa_pPos m9t09_04bbaa_pNeg m9t09_04bbaa_pPosCol m9t09_04bbaa_pNegCol
      4134 4135 11200 11202 8000 46
      48 1 47 1 m9t09_04bbaa_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_04bbaa_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_04bbaa_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      m9t09_04bbaa_pPos m9t09_04bbaa_pNeg m9t09_04bbaa_pPosCol m9t09_04bbaa_pNegCol
      4134 4135 11200 11202 8000
      48 1 m9t09_04bbaa_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m9t09_04bbaa_od0_ok
  | 1 => exact m9t09_04bbaa_od1_ok
  | 2 => exact m9t09_04bbaa_od2_ok
  | 3 => exact m9t09_04bbaa_od3_ok
  | 4 => exact m9t09_04bbaa_od4_ok
  | 5 => exact m9t09_04bbaa_od5_ok
  | 6 => exact m9t09_04bbaa_od6_ok
  | 7 => exact m9t09_04bbaa_od7_ok
  | 8 => exact m9t09_04bbaa_od8_ok
  | 9 => exact m9t09_04bbaa_od9_ok
  | 10 => exact m9t09_04bbaa_od10_ok
  | 11 => exact m9t09_04bbaa_od11_ok
  | 12 => exact m9t09_04bbaa_od12_ok
  | 13 => exact m9t09_04bbaa_od13_ok
  | 14 => exact m9t09_04bbaa_od14_ok
  | 15 => exact m9t09_04bbaa_od15_ok
  | 16 => exact m9t09_04bbaa_od16_ok
  | 17 => exact m9t09_04bbaa_od17_ok
  | 18 => exact m9t09_04bbaa_od18_ok
  | 19 => exact m9t09_04bbaa_od19_ok
  | 20 => exact m9t09_04bbaa_od20_ok
  | 21 => exact m9t09_04bbaa_od21_ok
  | 22 => exact m9t09_04bbaa_od22_ok
  | 23 => exact m9t09_04bbaa_od23_ok
  | 24 => exact m9t09_04bbaa_od24_ok
  | 25 => exact m9t09_04bbaa_od25_ok
  | 26 => exact m9t09_04bbaa_od26_ok
  | 27 => exact m9t09_04bbaa_od27_ok
  | 28 => exact m9t09_04bbaa_od28_ok
  | 29 => exact m9t09_04bbaa_od29_ok
  | 30 => exact m9t09_04bbaa_od30_ok
  | 31 => exact m9t09_04bbaa_od31_ok
  | 32 => exact m9t09_04bbaa_od32_ok
  | 33 => exact m9t09_04bbaa_od33_ok
  | 34 => exact m9t09_04bbaa_od34_ok
  | 35 => exact m9t09_04bbaa_od35_ok
  | 36 => exact m9t09_04bbaa_od36_ok
  | 37 => exact m9t09_04bbaa_od37_ok
  | 38 => exact m9t09_04bbaa_od38_ok
  | 39 => exact m9t09_04bbaa_od39_ok
  | 40 => exact m9t09_04bbaa_od40_ok
  | 41 => exact m9t09_04bbaa_od41_ok
  | 42 => exact m9t09_04bbaa_od42_ok
  | 43 => exact m9t09_04bbaa_od43_ok
  | 44 => exact m9t09_04bbaa_od44_ok
  | 45 => exact m9t09_04bbaa_od45_ok
  | 46 => exact m9t09_04bbaa_od46_ok
  | _ + 47 => simp [m9t09_04bbaa_oddSpins] at hℓ

theorem m9t09_04bbaa_excluded.{u, v} {ds de : ℝ}
    (hs0 : (4134 : ℝ) / 8000 ≤ ds) (hs1 : ds ≤ (4135 : ℝ) / 8000)
    (he0 : (11200 : ℝ) / 8000 ≤ de) (he1 : de ≤ (11202 : ℝ) / 8000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m9t09_04bbaa_excluded_of_parts
    m9t09_04bbaa_coneE_ok m9t09_04bbaa_coneP_ok m9t09_04bbaa_coneN_ok
    m9t09_04bbaa_even_ok
    m9t09_04bbaa_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
