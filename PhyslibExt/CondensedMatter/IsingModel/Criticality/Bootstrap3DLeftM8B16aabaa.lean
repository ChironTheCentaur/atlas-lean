/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabaaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabaaCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabaaEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabaaOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabaaOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabaaOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabaaOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabaaOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabaaOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabaaOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabaaOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabaaOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabaaOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabaaOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabaaOdd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabaaOdd12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B16aabaaOdd13

/-!
# Mixed Odd (Final) for `[0.5165,0.51675]x[1.28,1.280625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [43..46]` for `m8b_16aabaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_16aabaa_od43_0 :
    m8b_16aabaa_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od43_1 :
    m8b_16aabaa_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od43_2 :
    m8b_16aabaa_odBoxOk 43
      ⟨90, 91, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od43_3 :
    m8b_16aabaa_odBoxOk 43
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od43_4 :
    m8b_16aabaa_odBoxOk 43
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od43_5 :
    m8b_16aabaa_odBoxOk 43
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 43
      48 1 44 1 m8b_16aabaa_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od43_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od43_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabaa_od44_0 :
    m8b_16aabaa_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od44_1 :
    m8b_16aabaa_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od44_2 :
    m8b_16aabaa_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od44_3 :
    m8b_16aabaa_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 44
      48 1 45 1 m8b_16aabaa_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabaa_od45_0 :
    m8b_16aabaa_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od45_1 :
    m8b_16aabaa_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od45_2 :
    m8b_16aabaa_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 45
      48 1 46 1 m8b_16aabaa_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabaa_od46_0 :
    m8b_16aabaa_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od46_1 :
    m8b_16aabaa_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_16aabaa_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000 46
      48 1 47 1 m8b_16aabaa_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_16aabaa_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_16aabaa_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      m8b_16aabaa_pPos m8b_16aabaa_pNeg m8b_16aabaa_pPosCol m8b_16aabaa_pNegCol
      4132 4134 10240 10245 8000
      48 1 m8b_16aabaa_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m8b_16aabaa_od0_ok
  | 1 => exact m8b_16aabaa_od1_ok
  | 2 => exact m8b_16aabaa_od2_ok
  | 3 => exact m8b_16aabaa_od3_ok
  | 4 => exact m8b_16aabaa_od4_ok
  | 5 => exact m8b_16aabaa_od5_ok
  | 6 => exact m8b_16aabaa_od6_ok
  | 7 => exact m8b_16aabaa_od7_ok
  | 8 => exact m8b_16aabaa_od8_ok
  | 9 => exact m8b_16aabaa_od9_ok
  | 10 => exact m8b_16aabaa_od10_ok
  | 11 => exact m8b_16aabaa_od11_ok
  | 12 => exact m8b_16aabaa_od12_ok
  | 13 => exact m8b_16aabaa_od13_ok
  | 14 => exact m8b_16aabaa_od14_ok
  | 15 => exact m8b_16aabaa_od15_ok
  | 16 => exact m8b_16aabaa_od16_ok
  | 17 => exact m8b_16aabaa_od17_ok
  | 18 => exact m8b_16aabaa_od18_ok
  | 19 => exact m8b_16aabaa_od19_ok
  | 20 => exact m8b_16aabaa_od20_ok
  | 21 => exact m8b_16aabaa_od21_ok
  | 22 => exact m8b_16aabaa_od22_ok
  | 23 => exact m8b_16aabaa_od23_ok
  | 24 => exact m8b_16aabaa_od24_ok
  | 25 => exact m8b_16aabaa_od25_ok
  | 26 => exact m8b_16aabaa_od26_ok
  | 27 => exact m8b_16aabaa_od27_ok
  | 28 => exact m8b_16aabaa_od28_ok
  | 29 => exact m8b_16aabaa_od29_ok
  | 30 => exact m8b_16aabaa_od30_ok
  | 31 => exact m8b_16aabaa_od31_ok
  | 32 => exact m8b_16aabaa_od32_ok
  | 33 => exact m8b_16aabaa_od33_ok
  | 34 => exact m8b_16aabaa_od34_ok
  | 35 => exact m8b_16aabaa_od35_ok
  | 36 => exact m8b_16aabaa_od36_ok
  | 37 => exact m8b_16aabaa_od37_ok
  | 38 => exact m8b_16aabaa_od38_ok
  | 39 => exact m8b_16aabaa_od39_ok
  | 40 => exact m8b_16aabaa_od40_ok
  | 41 => exact m8b_16aabaa_od41_ok
  | 42 => exact m8b_16aabaa_od42_ok
  | 43 => exact m8b_16aabaa_od43_ok
  | 44 => exact m8b_16aabaa_od44_ok
  | 45 => exact m8b_16aabaa_od45_ok
  | 46 => exact m8b_16aabaa_od46_ok
  | _ + 47 => simp [m8b_16aabaa_oddSpins] at hℓ

theorem m8b_16aabaa_excluded.{u, v} {ds de : ℝ}
    (hs0 : (4132 : ℝ) / 8000 ≤ ds) (hs1 : ds ≤ (4134 : ℝ) / 8000)
    (he0 : (10240 : ℝ) / 8000 ≤ de) (he1 : de ≤ (10245 : ℝ) / 8000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m8b_16aabaa_excluded_of_parts
    m8b_16aabaa_coneE_ok m8b_16aabaa_coneP_ok m8b_16aabaa_coneN_ok
    m8b_16aabaa_even_ok
    m8b_16aabaa_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
