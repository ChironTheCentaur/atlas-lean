/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A06Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A06Cone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A06Even
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A06Odd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A06Odd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A06Odd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A06Odd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A06Odd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A06Odd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A06Odd6

/-!
# Mixed Odd (Final) for `[0.509,0.5105]x[1.21,1.22]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [34..38]` for `m5a_06` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_06_od34_0 :
    m5a_06_odBoxOk 34
      ⟨70, 71, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_06_od34_1 :
    m5a_06_odBoxOk 34
      ⟨71, 72, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_06_od34_2 :
    m5a_06_odBoxOk 34
      ⟨36, 37, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_06_od34_3 :
    m5a_06_odBoxOk 34
      ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_06_od34_4 :
    m5a_06_odBoxOk 34
      ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_06_od34_5 :
    m5a_06_odBoxOk 34
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_06_od34_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_06_pPos m5a_06_pNeg m5a_06_pPosCol m5a_06_pNegCol
      1018 1021 2420 2440 2000 34
      40 1 35 1 m5a_06_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_06_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_06_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_06_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_06_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_06_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_06_od34_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_06_od35_0 :
    m5a_06_odBoxOk 35
      ⟨72, 73, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_06_od35_1 :
    m5a_06_odBoxOk 35
      ⟨73, 74, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_06_od35_2 :
    m5a_06_odBoxOk 35
      ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_06_od35_3 :
    m5a_06_odBoxOk 35
      ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_06_od35_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_06_pPos m5a_06_pNeg m5a_06_pPosCol m5a_06_pNegCol
      1018 1021 2420 2440 2000 35
      40 1 36 1 m5a_06_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_06_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_06_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_06_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_06_od35_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_06_od36_0 :
    m5a_06_odBoxOk 36
      ⟨74, 75, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_06_od36_1 :
    m5a_06_odBoxOk 36
      ⟨75, 76, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_06_od36_2 :
    m5a_06_odBoxOk 36
      ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_06_od36_3 :
    m5a_06_odBoxOk 36
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_06_od36_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_06_pPos m5a_06_pNeg m5a_06_pPosCol m5a_06_pNegCol
      1018 1021 2420 2440 2000 36
      40 1 37 1 m5a_06_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_06_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_06_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_06_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_06_od36_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_06_od37_0 :
    m5a_06_odBoxOk 37
      ⟨76, 77, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_06_od37_1 :
    m5a_06_odBoxOk 37
      ⟨77, 78, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_06_od37_2 :
    m5a_06_odBoxOk 37
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_06_od37_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_06_pPos m5a_06_pNeg m5a_06_pPosCol m5a_06_pNegCol
      1018 1021 2420 2440 2000 37
      40 1 38 1 m5a_06_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_06_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_06_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_06_od37_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_06_od38_0 :
    m5a_06_odBoxOk 38
      ⟨78, 79, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m5a_06_od38_1 :
    m5a_06_odBoxOk 38
      ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_06_od38_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_06_pPos m5a_06_pNeg m5a_06_pPosCol m5a_06_pNegCol
      1018 1021 2420 2440 2000 38
      40 1 39 1 m5a_06_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_06_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_06_od38_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5a_06_odd_ok :
    checkOddContinuumFast s25_scale 9 s25_sqrt2I
      m5a_06_pPos m5a_06_pNeg m5a_06_pPosCol m5a_06_pNegCol
      1018 1021 2420 2440 2000
      40 1 m5a_06_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m5a_06_od0_ok
  | 1 => exact m5a_06_od1_ok
  | 2 => exact m5a_06_od2_ok
  | 3 => exact m5a_06_od3_ok
  | 4 => exact m5a_06_od4_ok
  | 5 => exact m5a_06_od5_ok
  | 6 => exact m5a_06_od6_ok
  | 7 => exact m5a_06_od7_ok
  | 8 => exact m5a_06_od8_ok
  | 9 => exact m5a_06_od9_ok
  | 10 => exact m5a_06_od10_ok
  | 11 => exact m5a_06_od11_ok
  | 12 => exact m5a_06_od12_ok
  | 13 => exact m5a_06_od13_ok
  | 14 => exact m5a_06_od14_ok
  | 15 => exact m5a_06_od15_ok
  | 16 => exact m5a_06_od16_ok
  | 17 => exact m5a_06_od17_ok
  | 18 => exact m5a_06_od18_ok
  | 19 => exact m5a_06_od19_ok
  | 20 => exact m5a_06_od20_ok
  | 21 => exact m5a_06_od21_ok
  | 22 => exact m5a_06_od22_ok
  | 23 => exact m5a_06_od23_ok
  | 24 => exact m5a_06_od24_ok
  | 25 => exact m5a_06_od25_ok
  | 26 => exact m5a_06_od26_ok
  | 27 => exact m5a_06_od27_ok
  | 28 => exact m5a_06_od28_ok
  | 29 => exact m5a_06_od29_ok
  | 30 => exact m5a_06_od30_ok
  | 31 => exact m5a_06_od31_ok
  | 32 => exact m5a_06_od32_ok
  | 33 => exact m5a_06_od33_ok
  | 34 => exact m5a_06_od34_ok
  | 35 => exact m5a_06_od35_ok
  | 36 => exact m5a_06_od36_ok
  | 37 => exact m5a_06_od37_ok
  | 38 => exact m5a_06_od38_ok
  | _ + 39 => simp [m5a_06_oddSpins] at hℓ

theorem m5a_06_excluded.{u, v} {ds de : ℝ}
    (hs0 : (1018 : ℝ) / 2000 ≤ ds) (hs1 : ds ≤ (1021 : ℝ) / 2000)
    (he0 : (2420 : ℝ) / 2000 ≤ de) (he1 : de ≤ (2440 : ℝ) / 2000) :
    ¬ isingMixedODE.{u, v} 9 (by decide) ds de :=
  m5a_06_excluded_of_parts
    m5a_06_coneE_ok m5a_06_coneP_ok m5a_06_coneN_ok
    m5a_06_even_ok
    m5a_06_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
