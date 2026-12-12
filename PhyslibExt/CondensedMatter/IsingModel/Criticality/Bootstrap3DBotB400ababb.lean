/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbOdd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbOdd12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400ababbOdd13

/-!
# Mixed Odd (Final) for `[0.51805,0.5184]x[1.320625,1.32125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [40..46]` for `b4_00ababb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00ababb_od40_0 :
    b4_00ababb_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od40_1 :
    b4_00ababb_odBoxOk 40
      ⟨83, 84, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od40_2 :
    b4_00ababb_odBoxOk 40
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od40_3 :
    b4_00ababb_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od40_4 :
    b4_00ababb_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od40_5 :
    b4_00ababb_odBoxOk 40
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od40_6 :
    b4_00ababb_odBoxOk 40
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 40
      48 1 41 1 b4_00ababb_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od40_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od40_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od41_0 :
    b4_00ababb_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od41_1 :
    b4_00ababb_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od41_2 :
    b4_00ababb_odBoxOk 41
      ⟨86, 87, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od41_3 :
    b4_00ababb_odBoxOk 41
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od41_4 :
    b4_00ababb_odBoxOk 41
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od41_5 :
    b4_00ababb_odBoxOk 41
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od41_6 :
    b4_00ababb_odBoxOk 41
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od41_7 :
    b4_00ababb_odBoxOk 41
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 41
      48 1 42 1 b4_00ababb_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od41_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od41_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od42_0 :
    b4_00ababb_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od42_1 :
    b4_00ababb_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od42_2 :
    b4_00ababb_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od42_3 :
    b4_00ababb_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od42_4 :
    b4_00ababb_odBoxOk 42
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od42_5 :
    b4_00ababb_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 42
      48 1 43 1 b4_00ababb_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od42_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od42_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od43_0 :
    b4_00ababb_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od43_1 :
    b4_00ababb_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od43_2 :
    b4_00ababb_odBoxOk 43
      ⟨90, 91, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od43_3 :
    b4_00ababb_odBoxOk 43
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od43_4 :
    b4_00ababb_odBoxOk 43
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od43_5 :
    b4_00ababb_odBoxOk 43
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 43
      48 1 44 1 b4_00ababb_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od43_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od43_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od44_0 :
    b4_00ababb_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od44_1 :
    b4_00ababb_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od44_2 :
    b4_00ababb_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od44_3 :
    b4_00ababb_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 44
      48 1 45 1 b4_00ababb_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od45_0 :
    b4_00ababb_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od45_1 :
    b4_00ababb_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od45_2 :
    b4_00ababb_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 45
      48 1 46 1 b4_00ababb_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_od46_0 :
    b4_00ababb_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od46_1 :
    b4_00ababb_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00ababb_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000 46
      48 1 47 1 b4_00ababb_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00ababb_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_00ababb_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      b4_00ababb_pPos b4_00ababb_pNeg b4_00ababb_pPosCol b4_00ababb_pNegCol
      20722 20736 52825 52850 40000
      48 1 b4_00ababb_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact b4_00ababb_od0_ok
  | 1 => exact b4_00ababb_od1_ok
  | 2 => exact b4_00ababb_od2_ok
  | 3 => exact b4_00ababb_od3_ok
  | 4 => exact b4_00ababb_od4_ok
  | 5 => exact b4_00ababb_od5_ok
  | 6 => exact b4_00ababb_od6_ok
  | 7 => exact b4_00ababb_od7_ok
  | 8 => exact b4_00ababb_od8_ok
  | 9 => exact b4_00ababb_od9_ok
  | 10 => exact b4_00ababb_od10_ok
  | 11 => exact b4_00ababb_od11_ok
  | 12 => exact b4_00ababb_od12_ok
  | 13 => exact b4_00ababb_od13_ok
  | 14 => exact b4_00ababb_od14_ok
  | 15 => exact b4_00ababb_od15_ok
  | 16 => exact b4_00ababb_od16_ok
  | 17 => exact b4_00ababb_od17_ok
  | 18 => exact b4_00ababb_od18_ok
  | 19 => exact b4_00ababb_od19_ok
  | 20 => exact b4_00ababb_od20_ok
  | 21 => exact b4_00ababb_od21_ok
  | 22 => exact b4_00ababb_od22_ok
  | 23 => exact b4_00ababb_od23_ok
  | 24 => exact b4_00ababb_od24_ok
  | 25 => exact b4_00ababb_od25_ok
  | 26 => exact b4_00ababb_od26_ok
  | 27 => exact b4_00ababb_od27_ok
  | 28 => exact b4_00ababb_od28_ok
  | 29 => exact b4_00ababb_od29_ok
  | 30 => exact b4_00ababb_od30_ok
  | 31 => exact b4_00ababb_od31_ok
  | 32 => exact b4_00ababb_od32_ok
  | 33 => exact b4_00ababb_od33_ok
  | 34 => exact b4_00ababb_od34_ok
  | 35 => exact b4_00ababb_od35_ok
  | 36 => exact b4_00ababb_od36_ok
  | 37 => exact b4_00ababb_od37_ok
  | 38 => exact b4_00ababb_od38_ok
  | 39 => exact b4_00ababb_od39_ok
  | 40 => exact b4_00ababb_od40_ok
  | 41 => exact b4_00ababb_od41_ok
  | 42 => exact b4_00ababb_od42_ok
  | 43 => exact b4_00ababb_od43_ok
  | 44 => exact b4_00ababb_od44_ok
  | 45 => exact b4_00ababb_od45_ok
  | 46 => exact b4_00ababb_od46_ok
  | _ + 47 => simp [b4_00ababb_oddSpins] at hℓ

theorem b4_00ababb_excluded.{u, v} {ds de : ℝ}
    (hs0 : (20722 : ℝ) / 40000 ≤ ds) (hs1 : ds ≤ (20736 : ℝ) / 40000)
    (he0 : (52825 : ℝ) / 40000 ≤ de) (he1 : de ≤ (52850 : ℝ) / 40000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b4_00ababb_excluded_of_parts
    b4_00ababb_coneE_ok b4_00ababb_coneP_ok b4_00ababb_coneN_ok
    b4_00ababb_even_ok
    b4_00ababb_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
