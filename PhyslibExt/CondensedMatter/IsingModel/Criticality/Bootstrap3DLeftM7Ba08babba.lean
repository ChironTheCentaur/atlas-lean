/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08babbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08babbaCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08babbaEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08babbaOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08babbaOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08babbaOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08babbaOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08babbaOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08babbaOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08babbaOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08babbaOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08babbaOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08babbaOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08babbaOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08babbaOdd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08babbaOdd12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08babbaOdd13

/-!
# Mixed Odd (Final) for `[0.512375,0.51275]x[1.33375,1.334375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [39..46]` for `m7ba_08babba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_08babba_od39_0 :
    m7ba_08babba_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od39_1 :
    m7ba_08babba_odBoxOk 39
      ⟨81, 82, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od39_2 :
    m7ba_08babba_odBoxOk 39
      ⟨82, 83, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od39_3 :
    m7ba_08babba_odBoxOk 39
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od39_4 :
    m7ba_08babba_odBoxOk 39
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od39_5 :
    m7ba_08babba_odBoxOk 39
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od39_6 :
    m7ba_08babba_odBoxOk 39
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od39_7 :
    m7ba_08babba_odBoxOk 39
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od39_8 :
    m7ba_08babba_odBoxOk 39
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od39_9 :
    m7ba_08babba_odBoxOk 39
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babba_pPos m7ba_08babba_pNeg m7ba_08babba_pPosCol m7ba_08babba_pNegCol
      4099 4102 10670 10675 8000 39
      48 1 40 1 m7ba_08babba_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od39_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od39_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08babba_od40_0 :
    m7ba_08babba_odBoxOk 40
      ⟨82, 83, 2, 7, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od40_1 :
    m7ba_08babba_odBoxOk 40
      ⟨83, 84, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od40_2 :
    m7ba_08babba_odBoxOk 40
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od40_3 :
    m7ba_08babba_odBoxOk 40
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od40_4 :
    m7ba_08babba_odBoxOk 40
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od40_5 :
    m7ba_08babba_odBoxOk 40
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babba_pPos m7ba_08babba_pNeg m7ba_08babba_pPosCol m7ba_08babba_pNegCol
      4099 4102 10670 10675 8000 40
      48 1 41 1 m7ba_08babba_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od40_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08babba_od41_0 :
    m7ba_08babba_odBoxOk 41
      ⟨84, 85, 2, 6, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od41_1 :
    m7ba_08babba_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od41_2 :
    m7ba_08babba_odBoxOk 41
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od41_3 :
    m7ba_08babba_odBoxOk 41
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od41_4 :
    m7ba_08babba_odBoxOk 41
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od41_5 :
    m7ba_08babba_odBoxOk 41
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od41_6 :
    m7ba_08babba_odBoxOk 41
      ⟨47, 48, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babba_pPos m7ba_08babba_pNeg m7ba_08babba_pPosCol m7ba_08babba_pNegCol
      4099 4102 10670 10675 8000 41
      48 1 42 1 m7ba_08babba_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od41_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08babba_od42_0 :
    m7ba_08babba_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od42_1 :
    m7ba_08babba_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od42_2 :
    m7ba_08babba_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od42_3 :
    m7ba_08babba_odBoxOk 42
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od42_4 :
    m7ba_08babba_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babba_pPos m7ba_08babba_pNeg m7ba_08babba_pPosCol m7ba_08babba_pNegCol
      4099 4102 10670 10675 8000 42
      48 1 43 1 m7ba_08babba_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od42_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08babba_od43_0 :
    m7ba_08babba_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od43_1 :
    m7ba_08babba_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od43_2 :
    m7ba_08babba_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od43_3 :
    m7ba_08babba_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od43_4 :
    m7ba_08babba_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babba_pPos m7ba_08babba_pNeg m7ba_08babba_pPosCol m7ba_08babba_pNegCol
      4099 4102 10670 10675 8000 43
      48 1 44 1 m7ba_08babba_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od43_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08babba_od44_0 :
    m7ba_08babba_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od44_1 :
    m7ba_08babba_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od44_2 :
    m7ba_08babba_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od44_3 :
    m7ba_08babba_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babba_pPos m7ba_08babba_pNeg m7ba_08babba_pPosCol m7ba_08babba_pNegCol
      4099 4102 10670 10675 8000 44
      48 1 45 1 m7ba_08babba_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08babba_od45_0 :
    m7ba_08babba_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od45_1 :
    m7ba_08babba_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od45_2 :
    m7ba_08babba_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babba_pPos m7ba_08babba_pNeg m7ba_08babba_pPosCol m7ba_08babba_pNegCol
      4099 4102 10670 10675 8000 45
      48 1 46 1 m7ba_08babba_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08babba_od46_0 :
    m7ba_08babba_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od46_1 :
    m7ba_08babba_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08babba_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08babba_pPos m7ba_08babba_pNeg m7ba_08babba_pPosCol m7ba_08babba_pNegCol
      4099 4102 10670 10675 8000 46
      48 1 47 1 m7ba_08babba_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08babba_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_08babba_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      m7ba_08babba_pPos m7ba_08babba_pNeg m7ba_08babba_pPosCol m7ba_08babba_pNegCol
      4099 4102 10670 10675 8000
      48 1 m7ba_08babba_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m7ba_08babba_od0_ok
  | 1 => exact m7ba_08babba_od1_ok
  | 2 => exact m7ba_08babba_od2_ok
  | 3 => exact m7ba_08babba_od3_ok
  | 4 => exact m7ba_08babba_od4_ok
  | 5 => exact m7ba_08babba_od5_ok
  | 6 => exact m7ba_08babba_od6_ok
  | 7 => exact m7ba_08babba_od7_ok
  | 8 => exact m7ba_08babba_od8_ok
  | 9 => exact m7ba_08babba_od9_ok
  | 10 => exact m7ba_08babba_od10_ok
  | 11 => exact m7ba_08babba_od11_ok
  | 12 => exact m7ba_08babba_od12_ok
  | 13 => exact m7ba_08babba_od13_ok
  | 14 => exact m7ba_08babba_od14_ok
  | 15 => exact m7ba_08babba_od15_ok
  | 16 => exact m7ba_08babba_od16_ok
  | 17 => exact m7ba_08babba_od17_ok
  | 18 => exact m7ba_08babba_od18_ok
  | 19 => exact m7ba_08babba_od19_ok
  | 20 => exact m7ba_08babba_od20_ok
  | 21 => exact m7ba_08babba_od21_ok
  | 22 => exact m7ba_08babba_od22_ok
  | 23 => exact m7ba_08babba_od23_ok
  | 24 => exact m7ba_08babba_od24_ok
  | 25 => exact m7ba_08babba_od25_ok
  | 26 => exact m7ba_08babba_od26_ok
  | 27 => exact m7ba_08babba_od27_ok
  | 28 => exact m7ba_08babba_od28_ok
  | 29 => exact m7ba_08babba_od29_ok
  | 30 => exact m7ba_08babba_od30_ok
  | 31 => exact m7ba_08babba_od31_ok
  | 32 => exact m7ba_08babba_od32_ok
  | 33 => exact m7ba_08babba_od33_ok
  | 34 => exact m7ba_08babba_od34_ok
  | 35 => exact m7ba_08babba_od35_ok
  | 36 => exact m7ba_08babba_od36_ok
  | 37 => exact m7ba_08babba_od37_ok
  | 38 => exact m7ba_08babba_od38_ok
  | 39 => exact m7ba_08babba_od39_ok
  | 40 => exact m7ba_08babba_od40_ok
  | 41 => exact m7ba_08babba_od41_ok
  | 42 => exact m7ba_08babba_od42_ok
  | 43 => exact m7ba_08babba_od43_ok
  | 44 => exact m7ba_08babba_od44_ok
  | 45 => exact m7ba_08babba_od45_ok
  | 46 => exact m7ba_08babba_od46_ok
  | _ + 47 => simp [m7ba_08babba_oddSpins] at hℓ

theorem m7ba_08babba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (4099 : ℝ) / 8000 ≤ ds) (hs1 : ds ≤ (4102 : ℝ) / 8000)
    (he0 : (10670 : ℝ) / 8000 ≤ de) (he1 : de ≤ (10675 : ℝ) / 8000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m7ba_08babba_excluded_of_parts
    m7ba_08babba_coneE_ok m7ba_08babba_coneP_ok m7ba_08babba_coneN_ok
    m7ba_08babba_even_ok
    m7ba_08babba_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
