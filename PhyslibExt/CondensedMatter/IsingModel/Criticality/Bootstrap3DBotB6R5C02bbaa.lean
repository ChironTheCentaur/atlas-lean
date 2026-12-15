/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C02bbaaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C02bbaaCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C02bbaaEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C02bbaaOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C02bbaaOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C02bbaaOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C02bbaaOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C02bbaaOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C02bbaaOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C02bbaaOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C02bbaaOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C02bbaaOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C02bbaaOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C02bbaaOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C02bbaaOdd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C02bbaaOdd12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5C02bbaaOdd13

/-!
# Mixed Odd (Final) for `[0.517613,0.517656]x[1.399,1.3991]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [40..46]` for `b6r5c_02bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r5c_02bbaa_od40_0 :
    b6r5c_02bbaa_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od40_1 :
    b6r5c_02bbaa_odBoxOk 40
      ⟨83, 84, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od40_2 :
    b6r5c_02bbaa_odBoxOk 40
      ⟨84, 85, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od40_3 :
    b6r5c_02bbaa_odBoxOk 40
      ⟨85, 86, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od40_4 :
    b6r5c_02bbaa_odBoxOk 40
      ⟨86, 87, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od40_5 :
    b6r5c_02bbaa_odBoxOk 40
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od40_6 :
    b6r5c_02bbaa_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od40_7 :
    b6r5c_02bbaa_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od40_8 :
    b6r5c_02bbaa_odBoxOk 40
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od40_9 :
    b6r5c_02bbaa_odBoxOk 40
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 40
      48 1 41 1 b6r5c_02bbaa_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od40_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od40_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od40_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od40_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od40_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_02bbaa_od41_0 :
    b6r5c_02bbaa_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od41_1 :
    b6r5c_02bbaa_odBoxOk 41
      ⟨170, 171, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od41_2 :
    b6r5c_02bbaa_odBoxOk 41
      ⟨171, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od41_3 :
    b6r5c_02bbaa_odBoxOk 41
      ⟨173, 175, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od41_4 :
    b6r5c_02bbaa_odBoxOk 41
      ⟨175, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od41_5 :
    b6r5c_02bbaa_odBoxOk 41
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od41_6 :
    b6r5c_02bbaa_odBoxOk 41
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od41_7 :
    b6r5c_02bbaa_odBoxOk 41
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od41_8 :
    b6r5c_02bbaa_odBoxOk 41
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 41
      48 1 42 1 b6r5c_02bbaa_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od41_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od41_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od41_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_02bbaa_od42_0 :
    b6r5c_02bbaa_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od42_1 :
    b6r5c_02bbaa_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od42_2 :
    b6r5c_02bbaa_odBoxOk 42
      ⟨88, 89, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od42_3 :
    b6r5c_02bbaa_odBoxOk 42
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od42_4 :
    b6r5c_02bbaa_odBoxOk 42
      ⟨90, 91, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od42_5 :
    b6r5c_02bbaa_odBoxOk 42
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od42_6 :
    b6r5c_02bbaa_odBoxOk 42
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od42_7 :
    b6r5c_02bbaa_odBoxOk 42
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 42
      48 1 43 1 b6r5c_02bbaa_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od42_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od42_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od42_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od42_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_02bbaa_od43_0 :
    b6r5c_02bbaa_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od43_1 :
    b6r5c_02bbaa_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od43_2 :
    b6r5c_02bbaa_odBoxOk 43
      ⟨90, 91, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od43_3 :
    b6r5c_02bbaa_odBoxOk 43
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od43_4 :
    b6r5c_02bbaa_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od43_5 :
    b6r5c_02bbaa_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 43
      48 1 44 1 b6r5c_02bbaa_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od43_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od43_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_02bbaa_od44_0 :
    b6r5c_02bbaa_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od44_1 :
    b6r5c_02bbaa_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od44_2 :
    b6r5c_02bbaa_odBoxOk 44
      ⟨92, 93, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od44_3 :
    b6r5c_02bbaa_odBoxOk 44
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od44_4 :
    b6r5c_02bbaa_odBoxOk 44
      ⟨94, 95, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od44_5 :
    b6r5c_02bbaa_odBoxOk 44
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 44
      48 1 45 1 b6r5c_02bbaa_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od44_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od44_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od44_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_02bbaa_od45_0 :
    b6r5c_02bbaa_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od45_1 :
    b6r5c_02bbaa_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od45_2 :
    b6r5c_02bbaa_odBoxOk 45
      ⟨94, 95, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od45_3 :
    b6r5c_02bbaa_odBoxOk 45
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 45
      48 1 46 1 b6r5c_02bbaa_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od45_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od45_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_02bbaa_od46_0 :
    b6r5c_02bbaa_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od46_1 :
    b6r5c_02bbaa_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5c_02bbaa_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000 46
      48 1 47 1 b6r5c_02bbaa_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5c_02bbaa_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r5c_02bbaa_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      b6r5c_02bbaa_pPos b6r5c_02bbaa_pNeg b6r5c_02bbaa_pPosCol b6r5c_02bbaa_pNegCol
      82818 82825 223840 223856 160000
      48 1 b6r5c_02bbaa_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact b6r5c_02bbaa_od0_ok
  | 1 => exact b6r5c_02bbaa_od1_ok
  | 2 => exact b6r5c_02bbaa_od2_ok
  | 3 => exact b6r5c_02bbaa_od3_ok
  | 4 => exact b6r5c_02bbaa_od4_ok
  | 5 => exact b6r5c_02bbaa_od5_ok
  | 6 => exact b6r5c_02bbaa_od6_ok
  | 7 => exact b6r5c_02bbaa_od7_ok
  | 8 => exact b6r5c_02bbaa_od8_ok
  | 9 => exact b6r5c_02bbaa_od9_ok
  | 10 => exact b6r5c_02bbaa_od10_ok
  | 11 => exact b6r5c_02bbaa_od11_ok
  | 12 => exact b6r5c_02bbaa_od12_ok
  | 13 => exact b6r5c_02bbaa_od13_ok
  | 14 => exact b6r5c_02bbaa_od14_ok
  | 15 => exact b6r5c_02bbaa_od15_ok
  | 16 => exact b6r5c_02bbaa_od16_ok
  | 17 => exact b6r5c_02bbaa_od17_ok
  | 18 => exact b6r5c_02bbaa_od18_ok
  | 19 => exact b6r5c_02bbaa_od19_ok
  | 20 => exact b6r5c_02bbaa_od20_ok
  | 21 => exact b6r5c_02bbaa_od21_ok
  | 22 => exact b6r5c_02bbaa_od22_ok
  | 23 => exact b6r5c_02bbaa_od23_ok
  | 24 => exact b6r5c_02bbaa_od24_ok
  | 25 => exact b6r5c_02bbaa_od25_ok
  | 26 => exact b6r5c_02bbaa_od26_ok
  | 27 => exact b6r5c_02bbaa_od27_ok
  | 28 => exact b6r5c_02bbaa_od28_ok
  | 29 => exact b6r5c_02bbaa_od29_ok
  | 30 => exact b6r5c_02bbaa_od30_ok
  | 31 => exact b6r5c_02bbaa_od31_ok
  | 32 => exact b6r5c_02bbaa_od32_ok
  | 33 => exact b6r5c_02bbaa_od33_ok
  | 34 => exact b6r5c_02bbaa_od34_ok
  | 35 => exact b6r5c_02bbaa_od35_ok
  | 36 => exact b6r5c_02bbaa_od36_ok
  | 37 => exact b6r5c_02bbaa_od37_ok
  | 38 => exact b6r5c_02bbaa_od38_ok
  | 39 => exact b6r5c_02bbaa_od39_ok
  | 40 => exact b6r5c_02bbaa_od40_ok
  | 41 => exact b6r5c_02bbaa_od41_ok
  | 42 => exact b6r5c_02bbaa_od42_ok
  | 43 => exact b6r5c_02bbaa_od43_ok
  | 44 => exact b6r5c_02bbaa_od44_ok
  | 45 => exact b6r5c_02bbaa_od45_ok
  | 46 => exact b6r5c_02bbaa_od46_ok
  | _ + 47 => simp [b6r5c_02bbaa_oddSpins] at hℓ

theorem b6r5c_02bbaa_excluded.{u, v} {ds de : ℝ}
    (hs0 : (82818 : ℝ) / 160000 ≤ ds) (hs1 : ds ≤ (82825 : ℝ) / 160000)
    (he0 : (223840 : ℝ) / 160000 ≤ de) (he1 : de ≤ (223856 : ℝ) / 160000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b6r5c_02bbaa_excluded_of_parts
    b6r5c_02bbaa_coneE_ok b6r5c_02bbaa_coneP_ok b6r5c_02bbaa_coneN_ok
    b6r5c_02bbaa_even_ok
    b6r5c_02bbaa_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
