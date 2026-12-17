/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Even
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Odd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Odd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Odd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Odd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Odd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Odd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Odd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Odd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Odd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Odd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Odd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Odd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Odd12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9A3R00Odd13

/-!
# Mixed Odd (Final) for `[0.5155,0.516]x[1.364688,1.36625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [38..46]` for `m9a3r_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9a3r_00_od38_0 :
    m9a3r_00_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od38_1 :
    m9a3r_00_odBoxOk 38
      ⟨79, 80, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od38_2 :
    m9a3r_00_odBoxOk 38
      ⟨40, 41, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od38_3 :
    m9a3r_00_odBoxOk 38
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od38_4 :
    m9a3r_00_odBoxOk 38
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od38_5 :
    m9a3r_00_odBoxOk 38
      ⟨43, 45, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od38_6 :
    m9a3r_00_odBoxOk 38
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od38_7 :
    m9a3r_00_odBoxOk 38
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a3r_00_pPos m9a3r_00_pNeg m9a3r_00_pPosCol m9a3r_00_pNegCol
      8248 8256 21835 21860 16000 38
      48 1 39 1 m9a3r_00_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od38_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od38_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9a3r_00_od39_0 :
    m9a3r_00_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od39_1 :
    m9a3r_00_odBoxOk 39
      ⟨162, 163, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od39_2 :
    m9a3r_00_odBoxOk 39
      ⟨163, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od39_3 :
    m9a3r_00_odBoxOk 39
      ⟨165, 169, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od39_4 :
    m9a3r_00_odBoxOk 39
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od39_5 :
    m9a3r_00_odBoxOk 39
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od39_6 :
    m9a3r_00_odBoxOk 39
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od39_7 :
    m9a3r_00_odBoxOk 39
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od39_8 :
    m9a3r_00_odBoxOk 39
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a3r_00_pPos m9a3r_00_pNeg m9a3r_00_pPosCol m9a3r_00_pNegCol
      8248 8256 21835 21860 16000 39
      48 1 40 1 m9a3r_00_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od39_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9a3r_00_od40_0 :
    m9a3r_00_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od40_1 :
    m9a3r_00_odBoxOk 40
      ⟨83, 84, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od40_2 :
    m9a3r_00_odBoxOk 40
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od40_3 :
    m9a3r_00_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od40_4 :
    m9a3r_00_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od40_5 :
    m9a3r_00_odBoxOk 40
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od40_6 :
    m9a3r_00_odBoxOk 40
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a3r_00_pPos m9a3r_00_pNeg m9a3r_00_pPosCol m9a3r_00_pNegCol
      8248 8256 21835 21860 16000 40
      48 1 41 1 m9a3r_00_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od40_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od40_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9a3r_00_od41_0 :
    m9a3r_00_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od41_1 :
    m9a3r_00_odBoxOk 41
      ⟨170, 171, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od41_2 :
    m9a3r_00_odBoxOk 41
      ⟨171, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od41_3 :
    m9a3r_00_odBoxOk 41
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od41_4 :
    m9a3r_00_odBoxOk 41
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od41_5 :
    m9a3r_00_odBoxOk 41
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od41_6 :
    m9a3r_00_odBoxOk 41
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a3r_00_pPos m9a3r_00_pNeg m9a3r_00_pPosCol m9a3r_00_pNegCol
      8248 8256 21835 21860 16000 41
      48 1 42 1 m9a3r_00_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od41_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9a3r_00_od42_0 :
    m9a3r_00_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od42_1 :
    m9a3r_00_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od42_2 :
    m9a3r_00_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od42_3 :
    m9a3r_00_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od42_4 :
    m9a3r_00_odBoxOk 42
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a3r_00_pPos m9a3r_00_pNeg m9a3r_00_pPosCol m9a3r_00_pNegCol
      8248 8256 21835 21860 16000 42
      48 1 43 1 m9a3r_00_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od42_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9a3r_00_od43_0 :
    m9a3r_00_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od43_1 :
    m9a3r_00_odBoxOk 43
      ⟨178, 179, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od43_2 :
    m9a3r_00_odBoxOk 43
      ⟨179, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od43_3 :
    m9a3r_00_odBoxOk 43
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od43_4 :
    m9a3r_00_odBoxOk 43
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od43_5 :
    m9a3r_00_odBoxOk 43
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a3r_00_pPos m9a3r_00_pNeg m9a3r_00_pPosCol m9a3r_00_pNegCol
      8248 8256 21835 21860 16000 43
      48 1 44 1 m9a3r_00_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od43_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od43_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9a3r_00_od44_0 :
    m9a3r_00_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od44_1 :
    m9a3r_00_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od44_2 :
    m9a3r_00_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od44_3 :
    m9a3r_00_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a3r_00_pPos m9a3r_00_pNeg m9a3r_00_pPosCol m9a3r_00_pNegCol
      8248 8256 21835 21860 16000 44
      48 1 45 1 m9a3r_00_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9a3r_00_od45_0 :
    m9a3r_00_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od45_1 :
    m9a3r_00_odBoxOk 45
      ⟨186, 187, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od45_2 :
    m9a3r_00_odBoxOk 45
      ⟨187, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od45_3 :
    m9a3r_00_odBoxOk 45
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a3r_00_pPos m9a3r_00_pNeg m9a3r_00_pPosCol m9a3r_00_pNegCol
      8248 8256 21835 21860 16000 45
      48 1 46 1 m9a3r_00_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od45_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od45_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9a3r_00_od46_0 :
    m9a3r_00_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od46_1 :
    m9a3r_00_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9a3r_00_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9a3r_00_pPos m9a3r_00_pNeg m9a3r_00_pPosCol m9a3r_00_pNegCol
      8248 8256 21835 21860 16000 46
      48 1 47 1 m9a3r_00_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9a3r_00_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9a3r_00_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      m9a3r_00_pPos m9a3r_00_pNeg m9a3r_00_pPosCol m9a3r_00_pNegCol
      8248 8256 21835 21860 16000
      48 1 m9a3r_00_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m9a3r_00_od0_ok
  | 1 => exact m9a3r_00_od1_ok
  | 2 => exact m9a3r_00_od2_ok
  | 3 => exact m9a3r_00_od3_ok
  | 4 => exact m9a3r_00_od4_ok
  | 5 => exact m9a3r_00_od5_ok
  | 6 => exact m9a3r_00_od6_ok
  | 7 => exact m9a3r_00_od7_ok
  | 8 => exact m9a3r_00_od8_ok
  | 9 => exact m9a3r_00_od9_ok
  | 10 => exact m9a3r_00_od10_ok
  | 11 => exact m9a3r_00_od11_ok
  | 12 => exact m9a3r_00_od12_ok
  | 13 => exact m9a3r_00_od13_ok
  | 14 => exact m9a3r_00_od14_ok
  | 15 => exact m9a3r_00_od15_ok
  | 16 => exact m9a3r_00_od16_ok
  | 17 => exact m9a3r_00_od17_ok
  | 18 => exact m9a3r_00_od18_ok
  | 19 => exact m9a3r_00_od19_ok
  | 20 => exact m9a3r_00_od20_ok
  | 21 => exact m9a3r_00_od21_ok
  | 22 => exact m9a3r_00_od22_ok
  | 23 => exact m9a3r_00_od23_ok
  | 24 => exact m9a3r_00_od24_ok
  | 25 => exact m9a3r_00_od25_ok
  | 26 => exact m9a3r_00_od26_ok
  | 27 => exact m9a3r_00_od27_ok
  | 28 => exact m9a3r_00_od28_ok
  | 29 => exact m9a3r_00_od29_ok
  | 30 => exact m9a3r_00_od30_ok
  | 31 => exact m9a3r_00_od31_ok
  | 32 => exact m9a3r_00_od32_ok
  | 33 => exact m9a3r_00_od33_ok
  | 34 => exact m9a3r_00_od34_ok
  | 35 => exact m9a3r_00_od35_ok
  | 36 => exact m9a3r_00_od36_ok
  | 37 => exact m9a3r_00_od37_ok
  | 38 => exact m9a3r_00_od38_ok
  | 39 => exact m9a3r_00_od39_ok
  | 40 => exact m9a3r_00_od40_ok
  | 41 => exact m9a3r_00_od41_ok
  | 42 => exact m9a3r_00_od42_ok
  | 43 => exact m9a3r_00_od43_ok
  | 44 => exact m9a3r_00_od44_ok
  | 45 => exact m9a3r_00_od45_ok
  | 46 => exact m9a3r_00_od46_ok
  | _ + 47 => simp [m9a3r_00_oddSpins] at hℓ

theorem m9a3r_00_excluded.{u, v} {ds de : ℝ}
    (hs0 : (8248 : ℝ) / 16000 ≤ ds) (hs1 : ds ≤ (8256 : ℝ) / 16000)
    (he0 : (21835 : ℝ) / 16000 ≤ de) (he1 : de ≤ (21860 : ℝ) / 16000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m9a3r_00_excluded_of_cont
    m9a3r_00_even_ok
    m9a3r_00_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
