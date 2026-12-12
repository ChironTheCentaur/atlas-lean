/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi05aCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi05aCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi05aEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi05aOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi05aOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi05aOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi05aOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi05aOdd4

/-!
# Mixed Odd (Final) for `[0.507,0.5075]x[1.2625,1.26625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [30..38]` for `m4hi_05a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_05a_od30_0 :
    m4hi_05a_odBoxOk 30
      ⟨62, 63, 2, 9, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od30_1 :
    m4hi_05a_odBoxOk 30
      ⟨63, 64, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od30_2 :
    m4hi_05a_odBoxOk 30
      ⟨32, 33, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od30_3 :
    m4hi_05a_odBoxOk 30
      ⟨33, 34, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od30_4 :
    m4hi_05a_odBoxOk 30
      ⟨34, 35, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od30_5 :
    m4hi_05a_odBoxOk 30
      ⟨35, 36, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od30_6 :
    m4hi_05a_odBoxOk 30
      ⟨36, 37, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od30_7 :
    m4hi_05a_odBoxOk 30
      ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od30_8 :
    m4hi_05a_odBoxOk 30
      ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od30_9 :
    m4hi_05a_odBoxOk 30
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od30_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_05a_pPos m4hi_05a_pNeg m4hi_05a_pPosCol m4hi_05a_pNegCol
      2028 2030 5050 5065 4000 30
      40 1 31 1 m4hi_05a_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od30_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_05a_od31_0 :
    m4hi_05a_odBoxOk 31
      ⟨64, 65, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od31_1 :
    m4hi_05a_odBoxOk 31
      ⟨65, 66, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od31_2 :
    m4hi_05a_odBoxOk 31
      ⟨33, 34, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od31_3 :
    m4hi_05a_odBoxOk 31
      ⟨34, 36, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od31_4 :
    m4hi_05a_odBoxOk 31
      ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od31_5 :
    m4hi_05a_odBoxOk 31
      ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od31_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_05a_pPos m4hi_05a_pNeg m4hi_05a_pPosCol m4hi_05a_pNegCol
      2028 2030 5050 5065 4000 31
      40 1 32 1 m4hi_05a_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od31_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_05a_od32_0 :
    m4hi_05a_odBoxOk 32
      ⟨66, 67, 2, 7, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od32_1 :
    m4hi_05a_odBoxOk 32
      ⟨67, 68, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od32_2 :
    m4hi_05a_odBoxOk 32
      ⟨34, 35, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od32_3 :
    m4hi_05a_odBoxOk 32
      ⟨35, 36, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od32_4 :
    m4hi_05a_odBoxOk 32
      ⟨36, 37, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od32_5 :
    m4hi_05a_odBoxOk 32
      ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od32_6 :
    m4hi_05a_odBoxOk 32
      ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od32_7 :
    m4hi_05a_odBoxOk 32
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od32_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_05a_pPos m4hi_05a_pNeg m4hi_05a_pPosCol m4hi_05a_pNegCol
      2028 2030 5050 5065 4000 32
      40 1 33 1 m4hi_05a_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od32_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_05a_od33_0 :
    m4hi_05a_odBoxOk 33
      ⟨68, 69, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od33_1 :
    m4hi_05a_odBoxOk 33
      ⟨69, 70, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od33_2 :
    m4hi_05a_odBoxOk 33
      ⟨35, 36, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od33_3 :
    m4hi_05a_odBoxOk 33
      ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od33_4 :
    m4hi_05a_odBoxOk 33
      ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od33_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_05a_pPos m4hi_05a_pNeg m4hi_05a_pPosCol m4hi_05a_pNegCol
      2028 2030 5050 5065 4000 33
      40 1 34 1 m4hi_05a_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od33_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_05a_od34_0 :
    m4hi_05a_odBoxOk 34
      ⟨70, 71, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od34_1 :
    m4hi_05a_odBoxOk 34
      ⟨71, 72, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od34_2 :
    m4hi_05a_odBoxOk 34
      ⟨36, 37, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od34_3 :
    m4hi_05a_odBoxOk 34
      ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od34_4 :
    m4hi_05a_odBoxOk 34
      ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od34_5 :
    m4hi_05a_odBoxOk 34
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od34_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_05a_pPos m4hi_05a_pNeg m4hi_05a_pPosCol m4hi_05a_pNegCol
      2028 2030 5050 5065 4000 34
      40 1 35 1 m4hi_05a_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od34_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_05a_od35_0 :
    m4hi_05a_odBoxOk 35
      ⟨72, 73, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od35_1 :
    m4hi_05a_odBoxOk 35
      ⟨73, 74, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od35_2 :
    m4hi_05a_odBoxOk 35
      ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od35_3 :
    m4hi_05a_odBoxOk 35
      ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od35_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_05a_pPos m4hi_05a_pNeg m4hi_05a_pPosCol m4hi_05a_pNegCol
      2028 2030 5050 5065 4000 35
      40 1 36 1 m4hi_05a_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od35_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_05a_od36_0 :
    m4hi_05a_odBoxOk 36
      ⟨74, 75, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od36_1 :
    m4hi_05a_odBoxOk 36
      ⟨75, 76, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od36_2 :
    m4hi_05a_odBoxOk 36
      ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od36_3 :
    m4hi_05a_odBoxOk 36
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od36_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_05a_pPos m4hi_05a_pNeg m4hi_05a_pPosCol m4hi_05a_pNegCol
      2028 2030 5050 5065 4000 36
      40 1 37 1 m4hi_05a_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od36_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_05a_od37_0 :
    m4hi_05a_odBoxOk 37
      ⟨76, 77, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od37_1 :
    m4hi_05a_odBoxOk 37
      ⟨77, 78, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od37_2 :
    m4hi_05a_odBoxOk 37
      ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od37_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_05a_pPos m4hi_05a_pNeg m4hi_05a_pPosCol m4hi_05a_pNegCol
      2028 2030 5050 5065 4000 37
      40 1 38 1 m4hi_05a_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od37_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_05a_od38_0 :
    m4hi_05a_odBoxOk 38
      ⟨78, 79, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od38_1 :
    m4hi_05a_odBoxOk 38
      ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_05a_od38_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_05a_pPos m4hi_05a_pNeg m4hi_05a_pPosCol m4hi_05a_pNegCol
      2028 2030 5050 5065 4000 38
      40 1 39 1 m4hi_05a_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_05a_od38_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m4hi_05a_odd_ok :
    checkOddContinuumFast s25_scale 9 s25_sqrt2I
      m4hi_05a_pPos m4hi_05a_pNeg m4hi_05a_pPosCol m4hi_05a_pNegCol
      2028 2030 5050 5065 4000
      40 1 m4hi_05a_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m4hi_05a_od0_ok
  | 1 => exact m4hi_05a_od1_ok
  | 2 => exact m4hi_05a_od2_ok
  | 3 => exact m4hi_05a_od3_ok
  | 4 => exact m4hi_05a_od4_ok
  | 5 => exact m4hi_05a_od5_ok
  | 6 => exact m4hi_05a_od6_ok
  | 7 => exact m4hi_05a_od7_ok
  | 8 => exact m4hi_05a_od8_ok
  | 9 => exact m4hi_05a_od9_ok
  | 10 => exact m4hi_05a_od10_ok
  | 11 => exact m4hi_05a_od11_ok
  | 12 => exact m4hi_05a_od12_ok
  | 13 => exact m4hi_05a_od13_ok
  | 14 => exact m4hi_05a_od14_ok
  | 15 => exact m4hi_05a_od15_ok
  | 16 => exact m4hi_05a_od16_ok
  | 17 => exact m4hi_05a_od17_ok
  | 18 => exact m4hi_05a_od18_ok
  | 19 => exact m4hi_05a_od19_ok
  | 20 => exact m4hi_05a_od20_ok
  | 21 => exact m4hi_05a_od21_ok
  | 22 => exact m4hi_05a_od22_ok
  | 23 => exact m4hi_05a_od23_ok
  | 24 => exact m4hi_05a_od24_ok
  | 25 => exact m4hi_05a_od25_ok
  | 26 => exact m4hi_05a_od26_ok
  | 27 => exact m4hi_05a_od27_ok
  | 28 => exact m4hi_05a_od28_ok
  | 29 => exact m4hi_05a_od29_ok
  | 30 => exact m4hi_05a_od30_ok
  | 31 => exact m4hi_05a_od31_ok
  | 32 => exact m4hi_05a_od32_ok
  | 33 => exact m4hi_05a_od33_ok
  | 34 => exact m4hi_05a_od34_ok
  | 35 => exact m4hi_05a_od35_ok
  | 36 => exact m4hi_05a_od36_ok
  | 37 => exact m4hi_05a_od37_ok
  | 38 => exact m4hi_05a_od38_ok
  | _ + 39 => simp [m4hi_05a_oddSpins] at hℓ

theorem m4hi_05a_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2028 : ℝ) / 4000 ≤ ds) (hs1 : ds ≤ (2030 : ℝ) / 4000)
    (he0 : (5050 : ℝ) / 4000 ≤ de) (he1 : de ≤ (5065 : ℝ) / 4000) :
    ¬ isingMixedODE.{u, v} 9 (by decide) ds de :=
  m4hi_05a_excluded_of_parts
    m4hi_05a_coneE_ok m4hi_05a_coneP_ok m4hi_05a_coneN_ok
    m4hi_05a_even_ok
    m4hi_05a_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
