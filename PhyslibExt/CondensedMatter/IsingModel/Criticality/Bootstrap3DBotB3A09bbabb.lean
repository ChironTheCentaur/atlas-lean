/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbabbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbabbEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbabbOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbabbOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbabbOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbabbOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbabbOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbabbOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbabbOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbabbOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbabbOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbabbOdd9

/-!
# Mixed Odd (Final) for `[0.51735,0.5177]x[1.25925,1.26]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [37..46]` for `b3a_09bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_09bbabb_od37_0 :
    b3a_09bbabb_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od37_1 :
    b3a_09bbabb_odBoxOk 37
      ⟨77, 78, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od37_2 :
    b3a_09bbabb_odBoxOk 37
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od37_3 :
    b3a_09bbabb_odBoxOk 37
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od37_4 :
    b3a_09bbabb_odBoxOk 37
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od37_5 :
    b3a_09bbabb_odBoxOk 37
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od37_6 :
    b3a_09bbabb_odBoxOk 37
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 37
      48 1 38 1 b3a_09bbabb_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od37_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbabb_od38_0 :
    b3a_09bbabb_odBoxOk 38
      ⟨78, 79, 2, 9, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od38_1 :
    b3a_09bbabb_odBoxOk 38
      ⟨79, 80, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od38_2 :
    b3a_09bbabb_odBoxOk 38
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od38_3 :
    b3a_09bbabb_odBoxOk 38
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od38_4 :
    b3a_09bbabb_odBoxOk 38
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od38_5 :
    b3a_09bbabb_odBoxOk 38
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 38
      48 1 39 1 b3a_09bbabb_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od38_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbabb_od39_0 :
    b3a_09bbabb_odBoxOk 39
      ⟨80, 81, 2, 8, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od39_1 :
    b3a_09bbabb_odBoxOk 39
      ⟨81, 82, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od39_2 :
    b3a_09bbabb_odBoxOk 39
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od39_3 :
    b3a_09bbabb_odBoxOk 39
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od39_4 :
    b3a_09bbabb_odBoxOk 39
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od39_5 :
    b3a_09bbabb_odBoxOk 39
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 39
      48 1 40 1 b3a_09bbabb_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od39_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbabb_od40_0 :
    b3a_09bbabb_odBoxOk 40
      ⟨82, 83, 2, 7, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od40_1 :
    b3a_09bbabb_odBoxOk 40
      ⟨83, 84, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od40_2 :
    b3a_09bbabb_odBoxOk 40
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od40_3 :
    b3a_09bbabb_odBoxOk 40
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od40_4 :
    b3a_09bbabb_odBoxOk 40
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od40_5 :
    b3a_09bbabb_odBoxOk 40
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 40
      48 1 41 1 b3a_09bbabb_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od40_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbabb_od41_0 :
    b3a_09bbabb_odBoxOk 41
      ⟨84, 85, 2, 6, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od41_1 :
    b3a_09bbabb_odBoxOk 41
      ⟨85, 86, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od41_2 :
    b3a_09bbabb_odBoxOk 41
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od41_3 :
    b3a_09bbabb_odBoxOk 41
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od41_4 :
    b3a_09bbabb_odBoxOk 41
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 41
      48 1 42 1 b3a_09bbabb_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od41_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbabb_od42_0 :
    b3a_09bbabb_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od42_1 :
    b3a_09bbabb_odBoxOk 42
      ⟨87, 88, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od42_2 :
    b3a_09bbabb_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od42_3 :
    b3a_09bbabb_odBoxOk 42
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od42_4 :
    b3a_09bbabb_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 42
      48 1 43 1 b3a_09bbabb_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od42_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbabb_od43_0 :
    b3a_09bbabb_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od43_1 :
    b3a_09bbabb_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od43_2 :
    b3a_09bbabb_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od43_3 :
    b3a_09bbabb_odBoxOk 43
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 43
      48 1 44 1 b3a_09bbabb_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od43_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbabb_od44_0 :
    b3a_09bbabb_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od44_1 :
    b3a_09bbabb_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od44_2 :
    b3a_09bbabb_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od44_3 :
    b3a_09bbabb_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 44
      48 1 45 1 b3a_09bbabb_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbabb_od45_0 :
    b3a_09bbabb_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od45_1 :
    b3a_09bbabb_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od45_2 :
    b3a_09bbabb_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 45
      48 1 46 1 b3a_09bbabb_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbabb_od46_0 :
    b3a_09bbabb_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od46_1 :
    b3a_09bbabb_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbabb_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000 46
      48 1 47 1 b3a_09bbabb_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbabb_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbabb_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      b3a_09bbabb_pPos b3a_09bbabb_pNeg b3a_09bbabb_pPosCol b3a_09bbabb_pNegCol
      10347 10354 25185 25200 20000
      48 1 b3a_09bbabb_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact b3a_09bbabb_od0_ok
  | 1 => exact b3a_09bbabb_od1_ok
  | 2 => exact b3a_09bbabb_od2_ok
  | 3 => exact b3a_09bbabb_od3_ok
  | 4 => exact b3a_09bbabb_od4_ok
  | 5 => exact b3a_09bbabb_od5_ok
  | 6 => exact b3a_09bbabb_od6_ok
  | 7 => exact b3a_09bbabb_od7_ok
  | 8 => exact b3a_09bbabb_od8_ok
  | 9 => exact b3a_09bbabb_od9_ok
  | 10 => exact b3a_09bbabb_od10_ok
  | 11 => exact b3a_09bbabb_od11_ok
  | 12 => exact b3a_09bbabb_od12_ok
  | 13 => exact b3a_09bbabb_od13_ok
  | 14 => exact b3a_09bbabb_od14_ok
  | 15 => exact b3a_09bbabb_od15_ok
  | 16 => exact b3a_09bbabb_od16_ok
  | 17 => exact b3a_09bbabb_od17_ok
  | 18 => exact b3a_09bbabb_od18_ok
  | 19 => exact b3a_09bbabb_od19_ok
  | 20 => exact b3a_09bbabb_od20_ok
  | 21 => exact b3a_09bbabb_od21_ok
  | 22 => exact b3a_09bbabb_od22_ok
  | 23 => exact b3a_09bbabb_od23_ok
  | 24 => exact b3a_09bbabb_od24_ok
  | 25 => exact b3a_09bbabb_od25_ok
  | 26 => exact b3a_09bbabb_od26_ok
  | 27 => exact b3a_09bbabb_od27_ok
  | 28 => exact b3a_09bbabb_od28_ok
  | 29 => exact b3a_09bbabb_od29_ok
  | 30 => exact b3a_09bbabb_od30_ok
  | 31 => exact b3a_09bbabb_od31_ok
  | 32 => exact b3a_09bbabb_od32_ok
  | 33 => exact b3a_09bbabb_od33_ok
  | 34 => exact b3a_09bbabb_od34_ok
  | 35 => exact b3a_09bbabb_od35_ok
  | 36 => exact b3a_09bbabb_od36_ok
  | 37 => exact b3a_09bbabb_od37_ok
  | 38 => exact b3a_09bbabb_od38_ok
  | 39 => exact b3a_09bbabb_od39_ok
  | 40 => exact b3a_09bbabb_od40_ok
  | 41 => exact b3a_09bbabb_od41_ok
  | 42 => exact b3a_09bbabb_od42_ok
  | 43 => exact b3a_09bbabb_od43_ok
  | 44 => exact b3a_09bbabb_od44_ok
  | 45 => exact b3a_09bbabb_od45_ok
  | 46 => exact b3a_09bbabb_od46_ok
  | _ + 47 => simp [b3a_09bbabb_oddSpins] at hℓ

theorem b3a_09bbabb_excluded.{u, v} {ds de : ℝ}
    (hs0 : (10347 : ℝ) / 20000 ≤ ds) (hs1 : ds ≤ (10354 : ℝ) / 20000)
    (he0 : (25185 : ℝ) / 20000 ≤ de) (he1 : de ≤ (25200 : ℝ) / 20000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b3a_09bbabb_excluded_of_cont
    b3a_09bbabb_even_ok
    b3a_09bbabb_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
