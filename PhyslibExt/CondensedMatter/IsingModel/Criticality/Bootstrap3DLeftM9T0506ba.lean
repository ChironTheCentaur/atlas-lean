/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0506baCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0506baCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0506baEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0506baOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0506baOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0506baOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0506baOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0506baOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0506baOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0506baOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0506baOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0506baOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0506baOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0506baOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0506baOdd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0506baOdd12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0506baOdd13

/-!
# Mixed Odd (Final) for `[0.5165,0.51675]x[1.393,1.3935]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [37..46]` for `m9t05_06ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05_06ba_od37_0 :
    m9t05_06ba_odBoxOk 37
      ⟨76, 77, 2, 10, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od37_1 :
    m9t05_06ba_odBoxOk 37
      ⟨77, 78, 2, 10, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od37_2 :
    m9t05_06ba_odBoxOk 37
      ⟨78, 79, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od37_3 :
    m9t05_06ba_odBoxOk 37
      ⟨79, 81, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od37_4 :
    m9t05_06ba_odBoxOk 37
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od37_5 :
    m9t05_06ba_odBoxOk 37
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od37_6 :
    m9t05_06ba_odBoxOk 37
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od37_7 :
    m9t05_06ba_odBoxOk 37
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od37_8 :
    m9t05_06ba_odBoxOk 37
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od37_9 :
    m9t05_06ba_odBoxOk 37
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 37
      48 1 38 1 m9t05_06ba_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od37_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_06ba_od38_0 :
    m9t05_06ba_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od38_1 :
    m9t05_06ba_odBoxOk 38
      ⟨79, 80, 2, 9, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od38_2 :
    m9t05_06ba_odBoxOk 38
      ⟨80, 81, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od38_3 :
    m9t05_06ba_odBoxOk 38
      ⟨81, 83, 2, 8, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od38_4 :
    m9t05_06ba_odBoxOk 38
      ⟨83, 85, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od38_5 :
    m9t05_06ba_odBoxOk 38
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od38_6 :
    m9t05_06ba_odBoxOk 38
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od38_7 :
    m9t05_06ba_odBoxOk 38
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od38_8 :
    m9t05_06ba_odBoxOk 38
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od38_9 :
    m9t05_06ba_odBoxOk 38
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 38
      48 1 39 1 m9t05_06ba_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od38_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od38_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od38_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od38_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_06ba_od39_0 :
    m9t05_06ba_odBoxOk 39
      ⟨80, 81, 2, 8, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od39_1 :
    m9t05_06ba_odBoxOk 39
      ⟨81, 82, 2, 8, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od39_2 :
    m9t05_06ba_odBoxOk 39
      ⟨82, 83, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od39_3 :
    m9t05_06ba_odBoxOk 39
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od39_4 :
    m9t05_06ba_odBoxOk 39
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od39_5 :
    m9t05_06ba_odBoxOk 39
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od39_6 :
    m9t05_06ba_odBoxOk 39
      ⟨89, 93, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od39_7 :
    m9t05_06ba_odBoxOk 39
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 39
      48 1 40 1 m9t05_06ba_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od39_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_06ba_od40_0 :
    m9t05_06ba_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od40_1 :
    m9t05_06ba_odBoxOk 40
      ⟨83, 84, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od40_2 :
    m9t05_06ba_odBoxOk 40
      ⟨84, 85, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od40_3 :
    m9t05_06ba_odBoxOk 40
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od40_4 :
    m9t05_06ba_odBoxOk 40
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od40_5 :
    m9t05_06ba_odBoxOk 40
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od40_6 :
    m9t05_06ba_odBoxOk 40
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od40_7 :
    m9t05_06ba_odBoxOk 40
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od40_8 :
    m9t05_06ba_odBoxOk 40
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 40
      48 1 41 1 m9t05_06ba_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od40_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od40_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od40_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od40_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_06ba_od41_0 :
    m9t05_06ba_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od41_1 :
    m9t05_06ba_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od41_2 :
    m9t05_06ba_odBoxOk 41
      ⟨86, 87, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od41_3 :
    m9t05_06ba_odBoxOk 41
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od41_4 :
    m9t05_06ba_odBoxOk 41
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od41_5 :
    m9t05_06ba_odBoxOk 41
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od41_6 :
    m9t05_06ba_odBoxOk 41
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 41
      48 1 42 1 m9t05_06ba_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od41_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_06ba_od42_0 :
    m9t05_06ba_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od42_1 :
    m9t05_06ba_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od42_2 :
    m9t05_06ba_odBoxOk 42
      ⟨88, 89, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od42_3 :
    m9t05_06ba_odBoxOk 42
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od42_4 :
    m9t05_06ba_odBoxOk 42
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od42_5 :
    m9t05_06ba_odBoxOk 42
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od42_6 :
    m9t05_06ba_odBoxOk 42
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 42
      48 1 43 1 m9t05_06ba_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od42_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od42_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od42_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_06ba_od43_0 :
    m9t05_06ba_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od43_1 :
    m9t05_06ba_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od43_2 :
    m9t05_06ba_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od43_3 :
    m9t05_06ba_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od43_4 :
    m9t05_06ba_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 43
      48 1 44 1 m9t05_06ba_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od43_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_06ba_od44_0 :
    m9t05_06ba_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od44_1 :
    m9t05_06ba_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od44_2 :
    m9t05_06ba_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od44_3 :
    m9t05_06ba_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 44
      48 1 45 1 m9t05_06ba_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_06ba_od45_0 :
    m9t05_06ba_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od45_1 :
    m9t05_06ba_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od45_2 :
    m9t05_06ba_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 45
      48 1 46 1 m9t05_06ba_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_06ba_od46_0 :
    m9t05_06ba_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od46_1 :
    m9t05_06ba_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t05_06ba_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000 46
      48 1 47 1 m9t05_06ba_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t05_06ba_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t05_06ba_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      m9t05_06ba_pPos m9t05_06ba_pNeg m9t05_06ba_pPosCol m9t05_06ba_pNegCol
      2066 2067 5572 5574 4000
      48 1 m9t05_06ba_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m9t05_06ba_od0_ok
  | 1 => exact m9t05_06ba_od1_ok
  | 2 => exact m9t05_06ba_od2_ok
  | 3 => exact m9t05_06ba_od3_ok
  | 4 => exact m9t05_06ba_od4_ok
  | 5 => exact m9t05_06ba_od5_ok
  | 6 => exact m9t05_06ba_od6_ok
  | 7 => exact m9t05_06ba_od7_ok
  | 8 => exact m9t05_06ba_od8_ok
  | 9 => exact m9t05_06ba_od9_ok
  | 10 => exact m9t05_06ba_od10_ok
  | 11 => exact m9t05_06ba_od11_ok
  | 12 => exact m9t05_06ba_od12_ok
  | 13 => exact m9t05_06ba_od13_ok
  | 14 => exact m9t05_06ba_od14_ok
  | 15 => exact m9t05_06ba_od15_ok
  | 16 => exact m9t05_06ba_od16_ok
  | 17 => exact m9t05_06ba_od17_ok
  | 18 => exact m9t05_06ba_od18_ok
  | 19 => exact m9t05_06ba_od19_ok
  | 20 => exact m9t05_06ba_od20_ok
  | 21 => exact m9t05_06ba_od21_ok
  | 22 => exact m9t05_06ba_od22_ok
  | 23 => exact m9t05_06ba_od23_ok
  | 24 => exact m9t05_06ba_od24_ok
  | 25 => exact m9t05_06ba_od25_ok
  | 26 => exact m9t05_06ba_od26_ok
  | 27 => exact m9t05_06ba_od27_ok
  | 28 => exact m9t05_06ba_od28_ok
  | 29 => exact m9t05_06ba_od29_ok
  | 30 => exact m9t05_06ba_od30_ok
  | 31 => exact m9t05_06ba_od31_ok
  | 32 => exact m9t05_06ba_od32_ok
  | 33 => exact m9t05_06ba_od33_ok
  | 34 => exact m9t05_06ba_od34_ok
  | 35 => exact m9t05_06ba_od35_ok
  | 36 => exact m9t05_06ba_od36_ok
  | 37 => exact m9t05_06ba_od37_ok
  | 38 => exact m9t05_06ba_od38_ok
  | 39 => exact m9t05_06ba_od39_ok
  | 40 => exact m9t05_06ba_od40_ok
  | 41 => exact m9t05_06ba_od41_ok
  | 42 => exact m9t05_06ba_od42_ok
  | 43 => exact m9t05_06ba_od43_ok
  | 44 => exact m9t05_06ba_od44_ok
  | 45 => exact m9t05_06ba_od45_ok
  | 46 => exact m9t05_06ba_od46_ok
  | _ + 47 => simp [m9t05_06ba_oddSpins] at hℓ

theorem m9t05_06ba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2066 : ℝ) / 4000 ≤ ds) (hs1 : ds ≤ (2067 : ℝ) / 4000)
    (he0 : (5572 : ℝ) / 4000 ≤ de) (he1 : de ≤ (5574 : ℝ) / 4000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m9t05_06ba_excluded_of_parts
    m9t05_06ba_coneE_ok m9t05_06ba_coneP_ok m9t05_06ba_coneN_ok
    m9t05_06ba_even_ok
    m9t05_06ba_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
