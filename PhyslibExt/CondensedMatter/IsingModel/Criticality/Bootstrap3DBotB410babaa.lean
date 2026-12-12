/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babaaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babaaCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babaaEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babaaOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babaaOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babaaOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babaaOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babaaOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babaaOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babaaOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babaaOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babaaOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babaaOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babaaOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babaaOdd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babaaOdd12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babaaOdd13

/-!
# Mixed Odd (Final) for `[0.517,0.51735]x[1.37375,1.374375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [39..46]` for `b4_10babaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10babaa_od39_0 :
    b4_10babaa_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od39_1 :
    b4_10babaa_odBoxOk 39
      ⟨162, 163, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od39_2 :
    b4_10babaa_odBoxOk 39
      ⟨163, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od39_3 :
    b4_10babaa_odBoxOk 39
      ⟨165, 169, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od39_4 :
    b4_10babaa_odBoxOk 39
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od39_5 :
    b4_10babaa_odBoxOk 39
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od39_6 :
    b4_10babaa_odBoxOk 39
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od39_7 :
    b4_10babaa_odBoxOk 39
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od39_8 :
    b4_10babaa_odBoxOk 39
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od39_9 :
    b4_10babaa_odBoxOk 39
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babaa_pPos b4_10babaa_pNeg b4_10babaa_pPosCol b4_10babaa_pNegCol
      20680 20694 54950 54975 40000 39
      48 1 40 1 b4_10babaa_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od39_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od39_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_10babaa_od40_0 :
    b4_10babaa_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od40_1 :
    b4_10babaa_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od40_2 :
    b4_10babaa_odBoxOk 40
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od40_3 :
    b4_10babaa_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od40_4 :
    b4_10babaa_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od40_5 :
    b4_10babaa_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od40_6 :
    b4_10babaa_odBoxOk 40
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babaa_pPos b4_10babaa_pNeg b4_10babaa_pPosCol b4_10babaa_pNegCol
      20680 20694 54950 54975 40000 40
      48 1 41 1 b4_10babaa_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od40_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od40_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_10babaa_od41_0 :
    b4_10babaa_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od41_1 :
    b4_10babaa_odBoxOk 41
      ⟨170, 171, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od41_2 :
    b4_10babaa_odBoxOk 41
      ⟨171, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od41_3 :
    b4_10babaa_odBoxOk 41
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od41_4 :
    b4_10babaa_odBoxOk 41
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od41_5 :
    b4_10babaa_odBoxOk 41
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od41_6 :
    b4_10babaa_odBoxOk 41
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od41_7 :
    b4_10babaa_odBoxOk 41
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babaa_pPos b4_10babaa_pNeg b4_10babaa_pPosCol b4_10babaa_pNegCol
      20680 20694 54950 54975 40000 41
      48 1 42 1 b4_10babaa_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od41_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od41_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_10babaa_od42_0 :
    b4_10babaa_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od42_1 :
    b4_10babaa_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od42_2 :
    b4_10babaa_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od42_3 :
    b4_10babaa_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od42_4 :
    b4_10babaa_odBoxOk 42
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od42_5 :
    b4_10babaa_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babaa_pPos b4_10babaa_pNeg b4_10babaa_pPosCol b4_10babaa_pNegCol
      20680 20694 54950 54975 40000 42
      48 1 43 1 b4_10babaa_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od42_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od42_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_10babaa_od43_0 :
    b4_10babaa_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od43_1 :
    b4_10babaa_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od43_2 :
    b4_10babaa_odBoxOk 43
      ⟨90, 91, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od43_3 :
    b4_10babaa_odBoxOk 43
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od43_4 :
    b4_10babaa_odBoxOk 43
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od43_5 :
    b4_10babaa_odBoxOk 43
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babaa_pPos b4_10babaa_pNeg b4_10babaa_pPosCol b4_10babaa_pNegCol
      20680 20694 54950 54975 40000 43
      48 1 44 1 b4_10babaa_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od43_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od43_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_10babaa_od44_0 :
    b4_10babaa_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od44_1 :
    b4_10babaa_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od44_2 :
    b4_10babaa_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od44_3 :
    b4_10babaa_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babaa_pPos b4_10babaa_pNeg b4_10babaa_pPosCol b4_10babaa_pNegCol
      20680 20694 54950 54975 40000 44
      48 1 45 1 b4_10babaa_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_10babaa_od45_0 :
    b4_10babaa_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od45_1 :
    b4_10babaa_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od45_2 :
    b4_10babaa_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babaa_pPos b4_10babaa_pNeg b4_10babaa_pPosCol b4_10babaa_pNegCol
      20680 20694 54950 54975 40000 45
      48 1 46 1 b4_10babaa_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_10babaa_od46_0 :
    b4_10babaa_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od46_1 :
    b4_10babaa_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babaa_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babaa_pPos b4_10babaa_pNeg b4_10babaa_pPosCol b4_10babaa_pNegCol
      20680 20694 54950 54975 40000 46
      48 1 47 1 b4_10babaa_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babaa_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_10babaa_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      b4_10babaa_pPos b4_10babaa_pNeg b4_10babaa_pPosCol b4_10babaa_pNegCol
      20680 20694 54950 54975 40000
      48 1 b4_10babaa_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact b4_10babaa_od0_ok
  | 1 => exact b4_10babaa_od1_ok
  | 2 => exact b4_10babaa_od2_ok
  | 3 => exact b4_10babaa_od3_ok
  | 4 => exact b4_10babaa_od4_ok
  | 5 => exact b4_10babaa_od5_ok
  | 6 => exact b4_10babaa_od6_ok
  | 7 => exact b4_10babaa_od7_ok
  | 8 => exact b4_10babaa_od8_ok
  | 9 => exact b4_10babaa_od9_ok
  | 10 => exact b4_10babaa_od10_ok
  | 11 => exact b4_10babaa_od11_ok
  | 12 => exact b4_10babaa_od12_ok
  | 13 => exact b4_10babaa_od13_ok
  | 14 => exact b4_10babaa_od14_ok
  | 15 => exact b4_10babaa_od15_ok
  | 16 => exact b4_10babaa_od16_ok
  | 17 => exact b4_10babaa_od17_ok
  | 18 => exact b4_10babaa_od18_ok
  | 19 => exact b4_10babaa_od19_ok
  | 20 => exact b4_10babaa_od20_ok
  | 21 => exact b4_10babaa_od21_ok
  | 22 => exact b4_10babaa_od22_ok
  | 23 => exact b4_10babaa_od23_ok
  | 24 => exact b4_10babaa_od24_ok
  | 25 => exact b4_10babaa_od25_ok
  | 26 => exact b4_10babaa_od26_ok
  | 27 => exact b4_10babaa_od27_ok
  | 28 => exact b4_10babaa_od28_ok
  | 29 => exact b4_10babaa_od29_ok
  | 30 => exact b4_10babaa_od30_ok
  | 31 => exact b4_10babaa_od31_ok
  | 32 => exact b4_10babaa_od32_ok
  | 33 => exact b4_10babaa_od33_ok
  | 34 => exact b4_10babaa_od34_ok
  | 35 => exact b4_10babaa_od35_ok
  | 36 => exact b4_10babaa_od36_ok
  | 37 => exact b4_10babaa_od37_ok
  | 38 => exact b4_10babaa_od38_ok
  | 39 => exact b4_10babaa_od39_ok
  | 40 => exact b4_10babaa_od40_ok
  | 41 => exact b4_10babaa_od41_ok
  | 42 => exact b4_10babaa_od42_ok
  | 43 => exact b4_10babaa_od43_ok
  | 44 => exact b4_10babaa_od44_ok
  | 45 => exact b4_10babaa_od45_ok
  | 46 => exact b4_10babaa_od46_ok
  | _ + 47 => simp [b4_10babaa_oddSpins] at hℓ

theorem b4_10babaa_excluded.{u, v} {ds de : ℝ}
    (hs0 : (20680 : ℝ) / 40000 ≤ ds) (hs1 : ds ≤ (20694 : ℝ) / 40000)
    (he0 : (54950 : ℝ) / 40000 ≤ de) (he1 : de ≤ (54975 : ℝ) / 40000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b4_10babaa_excluded_of_parts
    b4_10babaa_coneE_ok b4_10babaa_coneP_ok b4_10babaa_coneN_ok
    b4_10babaa_even_ok
    b4_10babaa_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
