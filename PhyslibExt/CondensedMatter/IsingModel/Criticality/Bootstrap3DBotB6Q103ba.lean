/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baOdd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baOdd12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103baOdd13

/-!
# Mixed Odd (Final) for `[0.51805,0.518225]x[1.396,1.3965]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [35..46]` for `b6q1_03ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6q1_03ba_od35_0 :
    b6q1_03ba_odBoxOk 35
      ⟨72, 73, 2, 12, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od35_1 :
    b6q1_03ba_odBoxOk 35
      ⟨73, 74, 2, 12, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od35_2 :
    b6q1_03ba_odBoxOk 35
      ⟨74, 75, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od35_3 :
    b6q1_03ba_odBoxOk 35
      ⟨75, 77, 2, 11, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od35_4 :
    b6q1_03ba_odBoxOk 35
      ⟨77, 79, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od35_5 :
    b6q1_03ba_odBoxOk 35
      ⟨79, 81, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od35_6 :
    b6q1_03ba_odBoxOk 35
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od35_7 :
    b6q1_03ba_odBoxOk 35
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od35_8 :
    b6q1_03ba_odBoxOk 35
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od35_9 :
    b6q1_03ba_odBoxOk 35
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od35_10 :
    b6q1_03ba_odBoxOk 35
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od35_11 :
    b6q1_03ba_odBoxOk 35
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od35_12 :
    b6q1_03ba_odBoxOk 35
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_pPos b6q1_03ba_pNeg b6q1_03ba_pPosCol b6q1_03ba_pNegCol
      20722 20729 55840 55860 40000 35
      48 1 36 1 b6q1_03ba_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od35_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od35_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od35_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03ba_od36_0 :
    b6q1_03ba_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od36_1 :
    b6q1_03ba_odBoxOk 36
      ⟨75, 76, 2, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od36_2 :
    b6q1_03ba_odBoxOk 36
      ⟨76, 77, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od36_3 :
    b6q1_03ba_odBoxOk 36
      ⟨77, 79, 2, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od36_4 :
    b6q1_03ba_odBoxOk 36
      ⟨79, 81, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od36_5 :
    b6q1_03ba_odBoxOk 36
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od36_6 :
    b6q1_03ba_odBoxOk 36
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od36_7 :
    b6q1_03ba_odBoxOk 36
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od36_8 :
    b6q1_03ba_odBoxOk 36
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od36_9 :
    b6q1_03ba_odBoxOk 36
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od36_10 :
    b6q1_03ba_odBoxOk 36
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od36_11 :
    b6q1_03ba_odBoxOk 36
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_pPos b6q1_03ba_pNeg b6q1_03ba_pPosCol b6q1_03ba_pNegCol
      20722 20729 55840 55860 40000 36
      48 1 37 1 b6q1_03ba_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od36_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od36_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od36_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od36_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od36_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03ba_od37_0 :
    b6q1_03ba_odBoxOk 37
      ⟨76, 77, 2, 10, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od37_1 :
    b6q1_03ba_odBoxOk 37
      ⟨77, 78, 2, 10, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od37_2 :
    b6q1_03ba_odBoxOk 37
      ⟨78, 79, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od37_3 :
    b6q1_03ba_odBoxOk 37
      ⟨79, 81, 2, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od37_4 :
    b6q1_03ba_odBoxOk 37
      ⟨81, 83, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od37_5 :
    b6q1_03ba_odBoxOk 37
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od37_6 :
    b6q1_03ba_odBoxOk 37
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od37_7 :
    b6q1_03ba_odBoxOk 37
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od37_8 :
    b6q1_03ba_odBoxOk 37
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od37_9 :
    b6q1_03ba_odBoxOk 37
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od37_10 :
    b6q1_03ba_odBoxOk 37
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_pPos b6q1_03ba_pNeg b6q1_03ba_pPosCol b6q1_03ba_pNegCol
      20722 20729 55840 55860 40000 37
      48 1 38 1 b6q1_03ba_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od37_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03ba_od38_0 :
    b6q1_03ba_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od38_1 :
    b6q1_03ba_odBoxOk 38
      ⟨79, 80, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od38_2 :
    b6q1_03ba_odBoxOk 38
      ⟨80, 81, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od38_3 :
    b6q1_03ba_odBoxOk 38
      ⟨81, 83, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od38_4 :
    b6q1_03ba_odBoxOk 38
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od38_5 :
    b6q1_03ba_odBoxOk 38
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od38_6 :
    b6q1_03ba_odBoxOk 38
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od38_7 :
    b6q1_03ba_odBoxOk 38
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od38_8 :
    b6q1_03ba_odBoxOk 38
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od38_9 :
    b6q1_03ba_odBoxOk 38
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_pPos b6q1_03ba_pNeg b6q1_03ba_pPosCol b6q1_03ba_pNegCol
      20722 20729 55840 55860 40000 38
      48 1 39 1 b6q1_03ba_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od38_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od38_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od38_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od38_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03ba_od39_0 :
    b6q1_03ba_odBoxOk 39
      ⟨80, 81, 2, 8, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od39_1 :
    b6q1_03ba_odBoxOk 39
      ⟨81, 82, 2, 8, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od39_2 :
    b6q1_03ba_odBoxOk 39
      ⟨82, 83, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od39_3 :
    b6q1_03ba_odBoxOk 39
      ⟨83, 85, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od39_4 :
    b6q1_03ba_odBoxOk 39
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od39_5 :
    b6q1_03ba_odBoxOk 39
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od39_6 :
    b6q1_03ba_odBoxOk 39
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od39_7 :
    b6q1_03ba_odBoxOk 39
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od39_8 :
    b6q1_03ba_odBoxOk 39
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od39_9 :
    b6q1_03ba_odBoxOk 39
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_pPos b6q1_03ba_pNeg b6q1_03ba_pPosCol b6q1_03ba_pNegCol
      20722 20729 55840 55860 40000 39
      48 1 40 1 b6q1_03ba_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od39_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od39_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03ba_od40_0 :
    b6q1_03ba_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od40_1 :
    b6q1_03ba_odBoxOk 40
      ⟨83, 84, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od40_2 :
    b6q1_03ba_odBoxOk 40
      ⟨84, 85, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od40_3 :
    b6q1_03ba_odBoxOk 40
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od40_4 :
    b6q1_03ba_odBoxOk 40
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od40_5 :
    b6q1_03ba_odBoxOk 40
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od40_6 :
    b6q1_03ba_odBoxOk 40
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od40_7 :
    b6q1_03ba_odBoxOk 40
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_pPos b6q1_03ba_pNeg b6q1_03ba_pPosCol b6q1_03ba_pNegCol
      20722 20729 55840 55860 40000 40
      48 1 41 1 b6q1_03ba_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od40_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od40_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od40_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03ba_od41_0 :
    b6q1_03ba_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od41_1 :
    b6q1_03ba_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od41_2 :
    b6q1_03ba_odBoxOk 41
      ⟨86, 87, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od41_3 :
    b6q1_03ba_odBoxOk 41
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od41_4 :
    b6q1_03ba_odBoxOk 41
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od41_5 :
    b6q1_03ba_odBoxOk 41
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od41_6 :
    b6q1_03ba_odBoxOk 41
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od41_7 :
    b6q1_03ba_odBoxOk 41
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_pPos b6q1_03ba_pNeg b6q1_03ba_pPosCol b6q1_03ba_pNegCol
      20722 20729 55840 55860 40000 41
      48 1 42 1 b6q1_03ba_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od41_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od41_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03ba_od42_0 :
    b6q1_03ba_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od42_1 :
    b6q1_03ba_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od42_2 :
    b6q1_03ba_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od42_3 :
    b6q1_03ba_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od42_4 :
    b6q1_03ba_odBoxOk 42
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od42_5 :
    b6q1_03ba_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_pPos b6q1_03ba_pNeg b6q1_03ba_pPosCol b6q1_03ba_pNegCol
      20722 20729 55840 55860 40000 42
      48 1 43 1 b6q1_03ba_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od42_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od42_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03ba_od43_0 :
    b6q1_03ba_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od43_1 :
    b6q1_03ba_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od43_2 :
    b6q1_03ba_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od43_3 :
    b6q1_03ba_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od43_4 :
    b6q1_03ba_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_pPos b6q1_03ba_pNeg b6q1_03ba_pPosCol b6q1_03ba_pNegCol
      20722 20729 55840 55860 40000 43
      48 1 44 1 b6q1_03ba_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od43_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03ba_od44_0 :
    b6q1_03ba_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od44_1 :
    b6q1_03ba_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od44_2 :
    b6q1_03ba_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od44_3 :
    b6q1_03ba_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_pPos b6q1_03ba_pNeg b6q1_03ba_pPosCol b6q1_03ba_pNegCol
      20722 20729 55840 55860 40000 44
      48 1 45 1 b6q1_03ba_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03ba_od45_0 :
    b6q1_03ba_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od45_1 :
    b6q1_03ba_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od45_2 :
    b6q1_03ba_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_pPos b6q1_03ba_pNeg b6q1_03ba_pPosCol b6q1_03ba_pNegCol
      20722 20729 55840 55860 40000 45
      48 1 46 1 b6q1_03ba_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03ba_od46_0 :
    b6q1_03ba_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od46_1 :
    b6q1_03ba_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03ba_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_pPos b6q1_03ba_pNeg b6q1_03ba_pPosCol b6q1_03ba_pNegCol
      20722 20729 55840 55860 40000 46
      48 1 47 1 b6q1_03ba_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03ba_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03ba_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      b6q1_03ba_pPos b6q1_03ba_pNeg b6q1_03ba_pPosCol b6q1_03ba_pNegCol
      20722 20729 55840 55860 40000
      48 1 b6q1_03ba_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact b6q1_03ba_od0_ok
  | 1 => exact b6q1_03ba_od1_ok
  | 2 => exact b6q1_03ba_od2_ok
  | 3 => exact b6q1_03ba_od3_ok
  | 4 => exact b6q1_03ba_od4_ok
  | 5 => exact b6q1_03ba_od5_ok
  | 6 => exact b6q1_03ba_od6_ok
  | 7 => exact b6q1_03ba_od7_ok
  | 8 => exact b6q1_03ba_od8_ok
  | 9 => exact b6q1_03ba_od9_ok
  | 10 => exact b6q1_03ba_od10_ok
  | 11 => exact b6q1_03ba_od11_ok
  | 12 => exact b6q1_03ba_od12_ok
  | 13 => exact b6q1_03ba_od13_ok
  | 14 => exact b6q1_03ba_od14_ok
  | 15 => exact b6q1_03ba_od15_ok
  | 16 => exact b6q1_03ba_od16_ok
  | 17 => exact b6q1_03ba_od17_ok
  | 18 => exact b6q1_03ba_od18_ok
  | 19 => exact b6q1_03ba_od19_ok
  | 20 => exact b6q1_03ba_od20_ok
  | 21 => exact b6q1_03ba_od21_ok
  | 22 => exact b6q1_03ba_od22_ok
  | 23 => exact b6q1_03ba_od23_ok
  | 24 => exact b6q1_03ba_od24_ok
  | 25 => exact b6q1_03ba_od25_ok
  | 26 => exact b6q1_03ba_od26_ok
  | 27 => exact b6q1_03ba_od27_ok
  | 28 => exact b6q1_03ba_od28_ok
  | 29 => exact b6q1_03ba_od29_ok
  | 30 => exact b6q1_03ba_od30_ok
  | 31 => exact b6q1_03ba_od31_ok
  | 32 => exact b6q1_03ba_od32_ok
  | 33 => exact b6q1_03ba_od33_ok
  | 34 => exact b6q1_03ba_od34_ok
  | 35 => exact b6q1_03ba_od35_ok
  | 36 => exact b6q1_03ba_od36_ok
  | 37 => exact b6q1_03ba_od37_ok
  | 38 => exact b6q1_03ba_od38_ok
  | 39 => exact b6q1_03ba_od39_ok
  | 40 => exact b6q1_03ba_od40_ok
  | 41 => exact b6q1_03ba_od41_ok
  | 42 => exact b6q1_03ba_od42_ok
  | 43 => exact b6q1_03ba_od43_ok
  | 44 => exact b6q1_03ba_od44_ok
  | 45 => exact b6q1_03ba_od45_ok
  | 46 => exact b6q1_03ba_od46_ok
  | _ + 47 => simp [b6q1_03ba_oddSpins] at hℓ

theorem b6q1_03ba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (20722 : ℝ) / 40000 ≤ ds) (hs1 : ds ≤ (20729 : ℝ) / 40000)
    (he0 : (55840 : ℝ) / 40000 ≤ de) (he1 : de ≤ (55860 : ℝ) / 40000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b6q1_03ba_excluded_of_parts
    b6q1_03ba_coneE_ok b6q1_03ba_coneP_ok b6q1_03ba_coneN_ok
    b6q1_03ba_even_ok
    b6q1_03ba_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
