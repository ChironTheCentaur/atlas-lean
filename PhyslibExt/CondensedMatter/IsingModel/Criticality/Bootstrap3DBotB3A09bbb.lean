/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbbEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbbOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbbOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbbOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbbOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbbOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbbOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbbOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbbOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbbOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A09bbbOdd9

/-!
# Mixed Odd (Final) for `[0.5177,0.5184]x[1.2585,1.26]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [16..46]` for `b3a_09bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_09bbb_od16_0 :
    b3a_09bbb_odBoxOk 16
      ⟨34, 35, 2, 31, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od16_1 :
    b3a_09bbb_odBoxOk 16
      ⟨70, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od16_2 :
    b3a_09bbb_odBoxOk 16
      ⟨71, 73, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od16_3 :
    b3a_09bbb_odBoxOk 16
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od16_4 :
    b3a_09bbb_odBoxOk 16
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od16_5 :
    b3a_09bbb_odBoxOk 16
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od16_6 :
    b3a_09bbb_odBoxOk 16
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od16_7 :
    b3a_09bbb_odBoxOk 16
      ⟨81, 85, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od16_8 :
    b3a_09bbb_odBoxOk 16
      ⟨85, 89, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od16_9 :
    b3a_09bbb_odBoxOk 16
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od16_10 :
    b3a_09bbb_odBoxOk 16
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od16_11 :
    b3a_09bbb_odBoxOk 16
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od16_12 :
    b3a_09bbb_odBoxOk 16
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od16_13 :
    b3a_09bbb_odBoxOk 16
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od16_14 :
    b3a_09bbb_odBoxOk 16
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od16_15 :
    b3a_09bbb_odBoxOk 16
      ⟨113, 117, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od16_16 :
    b3a_09bbb_odBoxOk 16
      ⟨117, 125, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od16_17 :
    b3a_09bbb_odBoxOk 16
      ⟨125, 133, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od16_18 :
    b3a_09bbb_odBoxOk 16
      ⟨133, 141, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od16_19 :
    b3a_09bbb_odBoxOk 16
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od16_20 :
    b3a_09bbb_odBoxOk 16
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od16_21 :
    b3a_09bbb_odBoxOk 16
      ⟨157, 165, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od16_22 :
    b3a_09bbb_odBoxOk 16
      ⟨165, 173, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od16_23 :
    b3a_09bbb_odBoxOk 16
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od16_24 :
    b3a_09bbb_odBoxOk 16
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 16
      48 1 17 1 b3a_09bbb_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od16_24 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od17_0 :
    b3a_09bbb_odBoxOk 17
      ⟨36, 37, 2, 30, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od17_1 :
    b3a_09bbb_odBoxOk 17
      ⟨37, 38, 2, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od17_2 :
    b3a_09bbb_odBoxOk 17
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od17_3 :
    b3a_09bbb_odBoxOk 17
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od17_4 :
    b3a_09bbb_odBoxOk 17
      ⟨20, 21, 1, 28, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od17_5 :
    b3a_09bbb_odBoxOk 17
      ⟨21, 22, 1, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od17_6 :
    b3a_09bbb_odBoxOk 17
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od17_7 :
    b3a_09bbb_odBoxOk 17
      ⟨23, 24, 1, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od17_8 :
    b3a_09bbb_odBoxOk 17
      ⟨24, 25, 1, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od17_9 :
    b3a_09bbb_odBoxOk 17
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od17_10 :
    b3a_09bbb_odBoxOk 17
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od17_11 :
    b3a_09bbb_odBoxOk 17
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od17_12 :
    b3a_09bbb_odBoxOk 17
      ⟨28, 29, 1, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od17_13 :
    b3a_09bbb_odBoxOk 17
      ⟨29, 30, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od17_14 :
    b3a_09bbb_odBoxOk 17
      ⟨30, 31, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od17_15 :
    b3a_09bbb_odBoxOk 17
      ⟨31, 33, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od17_16 :
    b3a_09bbb_odBoxOk 17
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od17_17 :
    b3a_09bbb_odBoxOk 17
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od17_18 :
    b3a_09bbb_odBoxOk 17
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od17_19 :
    b3a_09bbb_odBoxOk 17
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od17_20 :
    b3a_09bbb_odBoxOk 17
      ⟨41, 43, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od17_21 :
    b3a_09bbb_odBoxOk 17
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od17_22 :
    b3a_09bbb_odBoxOk 17
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od17_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 17
      48 1 18 1 b3a_09bbb_od17_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od17_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od17_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od17_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od17_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od17_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od17_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od17_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od17_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od17_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od17_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od17_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od17_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od17_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od17_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od17_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od17_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od17_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od17_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od17_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od17_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od17_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od17_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od17_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od18_0 :
    b3a_09bbb_odBoxOk 18
      ⟨38, 39, 2, 29, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od18_1 :
    b3a_09bbb_odBoxOk 18
      ⟨39, 40, 2, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od18_2 :
    b3a_09bbb_odBoxOk 18
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od18_3 :
    b3a_09bbb_odBoxOk 18
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od18_4 :
    b3a_09bbb_odBoxOk 18
      ⟨21, 22, 1, 27, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od18_5 :
    b3a_09bbb_odBoxOk 18
      ⟨22, 23, 1, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od18_6 :
    b3a_09bbb_odBoxOk 18
      ⟨23, 24, 1, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od18_7 :
    b3a_09bbb_odBoxOk 18
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od18_8 :
    b3a_09bbb_odBoxOk 18
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od18_9 :
    b3a_09bbb_odBoxOk 18
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od18_10 :
    b3a_09bbb_odBoxOk 18
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od18_11 :
    b3a_09bbb_odBoxOk 18
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od18_12 :
    b3a_09bbb_odBoxOk 18
      ⟨29, 30, 1, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od18_13 :
    b3a_09bbb_odBoxOk 18
      ⟨30, 32, 1, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od18_14 :
    b3a_09bbb_odBoxOk 18
      ⟨32, 34, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od18_15 :
    b3a_09bbb_odBoxOk 18
      ⟨34, 36, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od18_16 :
    b3a_09bbb_odBoxOk 18
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od18_17 :
    b3a_09bbb_odBoxOk 18
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od18_18 :
    b3a_09bbb_odBoxOk 18
      ⟨40, 42, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od18_19 :
    b3a_09bbb_odBoxOk 18
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od18_20 :
    b3a_09bbb_odBoxOk 18
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od18_21 :
    b3a_09bbb_odBoxOk 18
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od18_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 18
      48 1 19 1 b3a_09bbb_od18_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od18_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od18_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od18_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od18_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od18_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od18_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od18_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od18_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od18_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od18_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od18_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od18_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od18_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od18_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od18_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od18_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od18_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od18_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od18_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od18_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od18_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od18_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od19_0 :
    b3a_09bbb_odBoxOk 19
      ⟨40, 41, 2, 28, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od19_1 :
    b3a_09bbb_odBoxOk 19
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od19_2 :
    b3a_09bbb_odBoxOk 19
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od19_3 :
    b3a_09bbb_odBoxOk 19
      ⟨43, 45, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od19_4 :
    b3a_09bbb_odBoxOk 19
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od19_5 :
    b3a_09bbb_odBoxOk 19
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od19_6 :
    b3a_09bbb_odBoxOk 19
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od19_7 :
    b3a_09bbb_odBoxOk 19
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od19_8 :
    b3a_09bbb_odBoxOk 19
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od19_9 :
    b3a_09bbb_odBoxOk 19
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od19_10 :
    b3a_09bbb_odBoxOk 19
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od19_11 :
    b3a_09bbb_odBoxOk 19
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od19_12 :
    b3a_09bbb_odBoxOk 19
      ⟨61, 63, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od19_13 :
    b3a_09bbb_odBoxOk 19
      ⟨63, 67, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od19_14 :
    b3a_09bbb_odBoxOk 19
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od19_15 :
    b3a_09bbb_odBoxOk 19
      ⟨71, 75, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od19_16 :
    b3a_09bbb_odBoxOk 19
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od19_17 :
    b3a_09bbb_odBoxOk 19
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od19_18 :
    b3a_09bbb_odBoxOk 19
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od19_19 :
    b3a_09bbb_odBoxOk 19
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od19_20 :
    b3a_09bbb_odBoxOk 19
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od19_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 19
      48 1 20 1 b3a_09bbb_od19_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od19_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od19_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od19_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od19_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od19_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od19_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od19_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od19_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od19_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od19_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od19_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od19_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od19_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od19_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od19_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od19_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od19_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od19_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od19_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od19_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od19_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od20_0 :
    b3a_09bbb_odBoxOk 20
      ⟨42, 43, 2, 27, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od20_1 :
    b3a_09bbb_odBoxOk 20
      ⟨43, 44, 2, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od20_2 :
    b3a_09bbb_odBoxOk 20
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od20_3 :
    b3a_09bbb_odBoxOk 20
      ⟨45, 47, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od20_4 :
    b3a_09bbb_odBoxOk 20
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od20_5 :
    b3a_09bbb_odBoxOk 20
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od20_6 :
    b3a_09bbb_odBoxOk 20
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od20_7 :
    b3a_09bbb_odBoxOk 20
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od20_8 :
    b3a_09bbb_odBoxOk 20
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od20_9 :
    b3a_09bbb_odBoxOk 20
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od20_10 :
    b3a_09bbb_odBoxOk 20
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od20_11 :
    b3a_09bbb_odBoxOk 20
      ⟨61, 65, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od20_12 :
    b3a_09bbb_odBoxOk 20
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od20_13 :
    b3a_09bbb_odBoxOk 20
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od20_14 :
    b3a_09bbb_odBoxOk 20
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od20_15 :
    b3a_09bbb_odBoxOk 20
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od20_16 :
    b3a_09bbb_odBoxOk 20
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od20_17 :
    b3a_09bbb_odBoxOk 20
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od20_18 :
    b3a_09bbb_odBoxOk 20
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od20_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 20
      48 1 21 1 b3a_09bbb_od20_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od20_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od20_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od20_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od20_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od20_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od20_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od20_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od20_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od20_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od20_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od20_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od20_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od20_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od20_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od20_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od20_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od20_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od20_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od20_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od21_0 :
    b3a_09bbb_odBoxOk 21
      ⟨44, 45, 2, 26, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od21_1 :
    b3a_09bbb_odBoxOk 21
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od21_2 :
    b3a_09bbb_odBoxOk 21
      ⟨23, 24, 1, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od21_3 :
    b3a_09bbb_odBoxOk 21
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od21_4 :
    b3a_09bbb_odBoxOk 21
      ⟨25, 26, 1, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od21_5 :
    b3a_09bbb_odBoxOk 21
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od21_6 :
    b3a_09bbb_odBoxOk 21
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od21_7 :
    b3a_09bbb_odBoxOk 21
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od21_8 :
    b3a_09bbb_odBoxOk 21
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od21_9 :
    b3a_09bbb_odBoxOk 21
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od21_10 :
    b3a_09bbb_odBoxOk 21
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od21_11 :
    b3a_09bbb_odBoxOk 21
      ⟨32, 34, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od21_12 :
    b3a_09bbb_odBoxOk 21
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od21_13 :
    b3a_09bbb_odBoxOk 21
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od21_14 :
    b3a_09bbb_odBoxOk 21
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od21_15 :
    b3a_09bbb_odBoxOk 21
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od21_16 :
    b3a_09bbb_odBoxOk 21
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od21_17 :
    b3a_09bbb_odBoxOk 21
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od21_18 :
    b3a_09bbb_odBoxOk 21
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od21_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 21
      48 1 22 1 b3a_09bbb_od21_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od21_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od21_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od21_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od21_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od21_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od21_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od21_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od21_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od21_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od21_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od21_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od21_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od21_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od21_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od21_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od21_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od21_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od21_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od21_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od22_0 :
    b3a_09bbb_odBoxOk 22
      ⟨46, 47, 2, 25, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od22_1 :
    b3a_09bbb_odBoxOk 22
      ⟨47, 48, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od22_2 :
    b3a_09bbb_odBoxOk 22
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od22_3 :
    b3a_09bbb_odBoxOk 22
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od22_4 :
    b3a_09bbb_odBoxOk 22
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od22_5 :
    b3a_09bbb_odBoxOk 22
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od22_6 :
    b3a_09bbb_odBoxOk 22
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od22_7 :
    b3a_09bbb_odBoxOk 22
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od22_8 :
    b3a_09bbb_odBoxOk 22
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od22_9 :
    b3a_09bbb_odBoxOk 22
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od22_10 :
    b3a_09bbb_odBoxOk 22
      ⟨63, 67, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od22_11 :
    b3a_09bbb_odBoxOk 22
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od22_12 :
    b3a_09bbb_odBoxOk 22
      ⟨71, 75, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od22_13 :
    b3a_09bbb_odBoxOk 22
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od22_14 :
    b3a_09bbb_odBoxOk 22
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od22_15 :
    b3a_09bbb_odBoxOk 22
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od22_16 :
    b3a_09bbb_odBoxOk 22
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od22_17 :
    b3a_09bbb_odBoxOk 22
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od22_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 22
      48 1 23 1 b3a_09bbb_od22_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od22_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od22_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od22_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od22_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od22_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od22_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od22_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od22_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od22_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od22_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od22_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od22_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od22_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od22_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od22_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od22_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od22_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od22_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od23_0 :
    b3a_09bbb_odBoxOk 23
      ⟨48, 49, 2, 24, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od23_1 :
    b3a_09bbb_odBoxOk 23
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od23_2 :
    b3a_09bbb_odBoxOk 23
      ⟨25, 26, 1, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od23_3 :
    b3a_09bbb_odBoxOk 23
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od23_4 :
    b3a_09bbb_odBoxOk 23
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od23_5 :
    b3a_09bbb_odBoxOk 23
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od23_6 :
    b3a_09bbb_odBoxOk 23
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od23_7 :
    b3a_09bbb_odBoxOk 23
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od23_8 :
    b3a_09bbb_odBoxOk 23
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od23_9 :
    b3a_09bbb_odBoxOk 23
      ⟨32, 34, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od23_10 :
    b3a_09bbb_odBoxOk 23
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od23_11 :
    b3a_09bbb_odBoxOk 23
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od23_12 :
    b3a_09bbb_odBoxOk 23
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od23_13 :
    b3a_09bbb_odBoxOk 23
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od23_14 :
    b3a_09bbb_odBoxOk 23
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od23_15 :
    b3a_09bbb_odBoxOk 23
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od23_16 :
    b3a_09bbb_odBoxOk 23
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od23_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 23
      48 1 24 1 b3a_09bbb_od23_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od23_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od23_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od23_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od23_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od23_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od23_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od23_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od23_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od23_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od23_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od23_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od23_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od23_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od23_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od23_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od23_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od23_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od24_0 :
    b3a_09bbb_odBoxOk 24
      ⟨50, 51, 2, 23, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od24_1 :
    b3a_09bbb_odBoxOk 24
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od24_2 :
    b3a_09bbb_odBoxOk 24
      ⟨26, 27, 1, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od24_3 :
    b3a_09bbb_odBoxOk 24
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od24_4 :
    b3a_09bbb_odBoxOk 24
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od24_5 :
    b3a_09bbb_odBoxOk 24
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od24_6 :
    b3a_09bbb_odBoxOk 24
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od24_7 :
    b3a_09bbb_odBoxOk 24
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od24_8 :
    b3a_09bbb_odBoxOk 24
      ⟨32, 34, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od24_9 :
    b3a_09bbb_odBoxOk 24
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od24_10 :
    b3a_09bbb_odBoxOk 24
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od24_11 :
    b3a_09bbb_odBoxOk 24
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od24_12 :
    b3a_09bbb_odBoxOk 24
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od24_13 :
    b3a_09bbb_odBoxOk 24
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od24_14 :
    b3a_09bbb_odBoxOk 24
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od24_15 :
    b3a_09bbb_odBoxOk 24
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 24
      48 1 25 1 b3a_09bbb_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od24_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od25_0 :
    b3a_09bbb_odBoxOk 25
      ⟨52, 53, 2, 22, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od25_1 :
    b3a_09bbb_odBoxOk 25
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od25_2 :
    b3a_09bbb_odBoxOk 25
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od25_3 :
    b3a_09bbb_odBoxOk 25
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od25_4 :
    b3a_09bbb_odBoxOk 25
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od25_5 :
    b3a_09bbb_odBoxOk 25
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od25_6 :
    b3a_09bbb_odBoxOk 25
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od25_7 :
    b3a_09bbb_odBoxOk 25
      ⟨32, 34, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od25_8 :
    b3a_09bbb_odBoxOk 25
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od25_9 :
    b3a_09bbb_odBoxOk 25
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od25_10 :
    b3a_09bbb_odBoxOk 25
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od25_11 :
    b3a_09bbb_odBoxOk 25
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od25_12 :
    b3a_09bbb_odBoxOk 25
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od25_13 :
    b3a_09bbb_odBoxOk 25
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od25_14 :
    b3a_09bbb_odBoxOk 25
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 25
      48 1 26 1 b3a_09bbb_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od25_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od26_0 :
    b3a_09bbb_odBoxOk 26
      ⟨54, 55, 2, 21, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od26_1 :
    b3a_09bbb_odBoxOk 26
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od26_2 :
    b3a_09bbb_odBoxOk 26
      ⟨28, 29, 1, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od26_3 :
    b3a_09bbb_odBoxOk 26
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od26_4 :
    b3a_09bbb_odBoxOk 26
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od26_5 :
    b3a_09bbb_odBoxOk 26
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od26_6 :
    b3a_09bbb_odBoxOk 26
      ⟨32, 34, 1, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od26_7 :
    b3a_09bbb_odBoxOk 26
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od26_8 :
    b3a_09bbb_odBoxOk 26
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od26_9 :
    b3a_09bbb_odBoxOk 26
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od26_10 :
    b3a_09bbb_odBoxOk 26
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od26_11 :
    b3a_09bbb_odBoxOk 26
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od26_12 :
    b3a_09bbb_odBoxOk 26
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od26_13 :
    b3a_09bbb_odBoxOk 26
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 26
      48 1 27 1 b3a_09bbb_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od26_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od27_0 :
    b3a_09bbb_odBoxOk 27
      ⟨56, 57, 2, 20, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od27_1 :
    b3a_09bbb_odBoxOk 27
      ⟨57, 58, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od27_2 :
    b3a_09bbb_odBoxOk 27
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od27_3 :
    b3a_09bbb_odBoxOk 27
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od27_4 :
    b3a_09bbb_odBoxOk 27
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od27_5 :
    b3a_09bbb_odBoxOk 27
      ⟨32, 34, 1, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od27_6 :
    b3a_09bbb_odBoxOk 27
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od27_7 :
    b3a_09bbb_odBoxOk 27
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od27_8 :
    b3a_09bbb_odBoxOk 27
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od27_9 :
    b3a_09bbb_odBoxOk 27
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od27_10 :
    b3a_09bbb_odBoxOk 27
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od27_11 :
    b3a_09bbb_odBoxOk 27
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od27_12 :
    b3a_09bbb_odBoxOk 27
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 27
      48 1 28 1 b3a_09bbb_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od27_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od28_0 :
    b3a_09bbb_odBoxOk 28
      ⟨58, 59, 2, 19, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od28_1 :
    b3a_09bbb_odBoxOk 28
      ⟨59, 60, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od28_2 :
    b3a_09bbb_odBoxOk 28
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od28_3 :
    b3a_09bbb_odBoxOk 28
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od28_4 :
    b3a_09bbb_odBoxOk 28
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od28_5 :
    b3a_09bbb_odBoxOk 28
      ⟨33, 35, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od28_6 :
    b3a_09bbb_odBoxOk 28
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od28_7 :
    b3a_09bbb_odBoxOk 28
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od28_8 :
    b3a_09bbb_odBoxOk 28
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od28_9 :
    b3a_09bbb_odBoxOk 28
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od28_10 :
    b3a_09bbb_odBoxOk 28
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od28_11 :
    b3a_09bbb_odBoxOk 28
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 28
      48 1 29 1 b3a_09bbb_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od28_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od29_0 :
    b3a_09bbb_odBoxOk 29
      ⟨60, 61, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od29_1 :
    b3a_09bbb_odBoxOk 29
      ⟨61, 62, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od29_2 :
    b3a_09bbb_odBoxOk 29
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od29_3 :
    b3a_09bbb_odBoxOk 29
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od29_4 :
    b3a_09bbb_odBoxOk 29
      ⟨33, 35, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od29_5 :
    b3a_09bbb_odBoxOk 29
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od29_6 :
    b3a_09bbb_odBoxOk 29
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od29_7 :
    b3a_09bbb_odBoxOk 29
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od29_8 :
    b3a_09bbb_odBoxOk 29
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od29_9 :
    b3a_09bbb_odBoxOk 29
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od29_10 :
    b3a_09bbb_odBoxOk 29
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 29
      48 1 30 1 b3a_09bbb_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od29_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od30_0 :
    b3a_09bbb_odBoxOk 30
      ⟨62, 63, 2, 17, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od30_1 :
    b3a_09bbb_odBoxOk 30
      ⟨63, 64, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od30_2 :
    b3a_09bbb_odBoxOk 30
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od30_3 :
    b3a_09bbb_odBoxOk 30
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od30_4 :
    b3a_09bbb_odBoxOk 30
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od30_5 :
    b3a_09bbb_odBoxOk 30
      ⟨35, 37, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od30_6 :
    b3a_09bbb_odBoxOk 30
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od30_7 :
    b3a_09bbb_odBoxOk 30
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od30_8 :
    b3a_09bbb_odBoxOk 30
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od30_9 :
    b3a_09bbb_odBoxOk 30
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od30_10 :
    b3a_09bbb_odBoxOk 30
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 30
      48 1 31 1 b3a_09bbb_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od30_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od31_0 :
    b3a_09bbb_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od31_1 :
    b3a_09bbb_odBoxOk 31
      ⟨65, 66, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od31_2 :
    b3a_09bbb_odBoxOk 31
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od31_3 :
    b3a_09bbb_odBoxOk 31
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od31_4 :
    b3a_09bbb_odBoxOk 31
      ⟨35, 37, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od31_5 :
    b3a_09bbb_odBoxOk 31
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od31_6 :
    b3a_09bbb_odBoxOk 31
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od31_7 :
    b3a_09bbb_odBoxOk 31
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od31_8 :
    b3a_09bbb_odBoxOk 31
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od31_9 :
    b3a_09bbb_odBoxOk 31
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 31
      48 1 32 1 b3a_09bbb_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od31_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od32_0 :
    b3a_09bbb_odBoxOk 32
      ⟨66, 67, 2, 15, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od32_1 :
    b3a_09bbb_odBoxOk 32
      ⟨67, 68, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od32_2 :
    b3a_09bbb_odBoxOk 32
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od32_3 :
    b3a_09bbb_odBoxOk 32
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od32_4 :
    b3a_09bbb_odBoxOk 32
      ⟨36, 38, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od32_5 :
    b3a_09bbb_odBoxOk 32
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od32_6 :
    b3a_09bbb_odBoxOk 32
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od32_7 :
    b3a_09bbb_odBoxOk 32
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od32_8 :
    b3a_09bbb_odBoxOk 32
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od32_9 :
    b3a_09bbb_odBoxOk 32
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 32
      48 1 33 1 b3a_09bbb_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od32_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od33_0 :
    b3a_09bbb_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od33_1 :
    b3a_09bbb_odBoxOk 33
      ⟨69, 70, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od33_2 :
    b3a_09bbb_odBoxOk 33
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od33_3 :
    b3a_09bbb_odBoxOk 33
      ⟨36, 38, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od33_4 :
    b3a_09bbb_odBoxOk 33
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od33_5 :
    b3a_09bbb_odBoxOk 33
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od33_6 :
    b3a_09bbb_odBoxOk 33
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od33_7 :
    b3a_09bbb_odBoxOk 33
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od33_8 :
    b3a_09bbb_odBoxOk 33
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 33
      48 1 34 1 b3a_09bbb_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od33_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od34_0 :
    b3a_09bbb_odBoxOk 34
      ⟨70, 71, 2, 13, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od34_1 :
    b3a_09bbb_odBoxOk 34
      ⟨71, 72, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od34_2 :
    b3a_09bbb_odBoxOk 34
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od34_3 :
    b3a_09bbb_odBoxOk 34
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od34_4 :
    b3a_09bbb_odBoxOk 34
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od34_5 :
    b3a_09bbb_odBoxOk 34
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od34_6 :
    b3a_09bbb_odBoxOk 34
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od34_7 :
    b3a_09bbb_odBoxOk 34
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od34_8 :
    b3a_09bbb_odBoxOk 34
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 34
      48 1 35 1 b3a_09bbb_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od34_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od35_0 :
    b3a_09bbb_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od35_1 :
    b3a_09bbb_odBoxOk 35
      ⟨73, 74, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od35_2 :
    b3a_09bbb_odBoxOk 35
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od35_3 :
    b3a_09bbb_odBoxOk 35
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od35_4 :
    b3a_09bbb_odBoxOk 35
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od35_5 :
    b3a_09bbb_odBoxOk 35
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od35_6 :
    b3a_09bbb_odBoxOk 35
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od35_7 :
    b3a_09bbb_odBoxOk 35
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 35
      48 1 36 1 b3a_09bbb_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od35_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od36_0 :
    b3a_09bbb_odBoxOk 36
      ⟨74, 75, 2, 11, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od36_1 :
    b3a_09bbb_odBoxOk 36
      ⟨75, 76, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od36_2 :
    b3a_09bbb_odBoxOk 36
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od36_3 :
    b3a_09bbb_odBoxOk 36
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od36_4 :
    b3a_09bbb_odBoxOk 36
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od36_5 :
    b3a_09bbb_odBoxOk 36
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od36_6 :
    b3a_09bbb_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od36_7 :
    b3a_09bbb_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 36
      48 1 37 1 b3a_09bbb_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od36_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od37_0 :
    b3a_09bbb_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od37_1 :
    b3a_09bbb_odBoxOk 37
      ⟨77, 78, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od37_2 :
    b3a_09bbb_odBoxOk 37
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od37_3 :
    b3a_09bbb_odBoxOk 37
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od37_4 :
    b3a_09bbb_odBoxOk 37
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od37_5 :
    b3a_09bbb_odBoxOk 37
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od37_6 :
    b3a_09bbb_odBoxOk 37
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 37
      48 1 38 1 b3a_09bbb_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od37_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od38_0 :
    b3a_09bbb_odBoxOk 38
      ⟨78, 79, 2, 9, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od38_1 :
    b3a_09bbb_odBoxOk 38
      ⟨79, 80, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od38_2 :
    b3a_09bbb_odBoxOk 38
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od38_3 :
    b3a_09bbb_odBoxOk 38
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od38_4 :
    b3a_09bbb_odBoxOk 38
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od38_5 :
    b3a_09bbb_odBoxOk 38
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 38
      48 1 39 1 b3a_09bbb_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od38_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od39_0 :
    b3a_09bbb_odBoxOk 39
      ⟨80, 81, 2, 8, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od39_1 :
    b3a_09bbb_odBoxOk 39
      ⟨81, 82, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od39_2 :
    b3a_09bbb_odBoxOk 39
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od39_3 :
    b3a_09bbb_odBoxOk 39
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od39_4 :
    b3a_09bbb_odBoxOk 39
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od39_5 :
    b3a_09bbb_odBoxOk 39
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 39
      48 1 40 1 b3a_09bbb_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od39_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od40_0 :
    b3a_09bbb_odBoxOk 40
      ⟨82, 83, 2, 7, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od40_1 :
    b3a_09bbb_odBoxOk 40
      ⟨83, 84, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od40_2 :
    b3a_09bbb_odBoxOk 40
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od40_3 :
    b3a_09bbb_odBoxOk 40
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od40_4 :
    b3a_09bbb_odBoxOk 40
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od40_5 :
    b3a_09bbb_odBoxOk 40
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 40
      48 1 41 1 b3a_09bbb_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od40_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od41_0 :
    b3a_09bbb_odBoxOk 41
      ⟨84, 85, 2, 6, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od41_1 :
    b3a_09bbb_odBoxOk 41
      ⟨85, 86, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od41_2 :
    b3a_09bbb_odBoxOk 41
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od41_3 :
    b3a_09bbb_odBoxOk 41
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od41_4 :
    b3a_09bbb_odBoxOk 41
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 41
      48 1 42 1 b3a_09bbb_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od41_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od42_0 :
    b3a_09bbb_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od42_1 :
    b3a_09bbb_odBoxOk 42
      ⟨87, 88, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od42_2 :
    b3a_09bbb_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od42_3 :
    b3a_09bbb_odBoxOk 42
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od42_4 :
    b3a_09bbb_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 42
      48 1 43 1 b3a_09bbb_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od42_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od43_0 :
    b3a_09bbb_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od43_1 :
    b3a_09bbb_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od43_2 :
    b3a_09bbb_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od43_3 :
    b3a_09bbb_odBoxOk 43
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 43
      48 1 44 1 b3a_09bbb_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od43_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od44_0 :
    b3a_09bbb_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od44_1 :
    b3a_09bbb_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od44_2 :
    b3a_09bbb_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od44_3 :
    b3a_09bbb_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 44
      48 1 45 1 b3a_09bbb_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od45_0 :
    b3a_09bbb_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od45_1 :
    b3a_09bbb_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od45_2 :
    b3a_09bbb_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 45
      48 1 46 1 b3a_09bbb_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_od46_0 :
    b3a_09bbb_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od46_1 :
    b3a_09bbb_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_09bbb_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000 46
      48 1 47 1 b3a_09bbb_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_09bbb_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b3a_09bbb_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      b3a_09bbb_pPos b3a_09bbb_pNeg b3a_09bbb_pPosCol b3a_09bbb_pNegCol
      5177 5184 12585 12600 10000
      48 1 b3a_09bbb_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact b3a_09bbb_od0_ok
  | 1 => exact b3a_09bbb_od1_ok
  | 2 => exact b3a_09bbb_od2_ok
  | 3 => exact b3a_09bbb_od3_ok
  | 4 => exact b3a_09bbb_od4_ok
  | 5 => exact b3a_09bbb_od5_ok
  | 6 => exact b3a_09bbb_od6_ok
  | 7 => exact b3a_09bbb_od7_ok
  | 8 => exact b3a_09bbb_od8_ok
  | 9 => exact b3a_09bbb_od9_ok
  | 10 => exact b3a_09bbb_od10_ok
  | 11 => exact b3a_09bbb_od11_ok
  | 12 => exact b3a_09bbb_od12_ok
  | 13 => exact b3a_09bbb_od13_ok
  | 14 => exact b3a_09bbb_od14_ok
  | 15 => exact b3a_09bbb_od15_ok
  | 16 => exact b3a_09bbb_od16_ok
  | 17 => exact b3a_09bbb_od17_ok
  | 18 => exact b3a_09bbb_od18_ok
  | 19 => exact b3a_09bbb_od19_ok
  | 20 => exact b3a_09bbb_od20_ok
  | 21 => exact b3a_09bbb_od21_ok
  | 22 => exact b3a_09bbb_od22_ok
  | 23 => exact b3a_09bbb_od23_ok
  | 24 => exact b3a_09bbb_od24_ok
  | 25 => exact b3a_09bbb_od25_ok
  | 26 => exact b3a_09bbb_od26_ok
  | 27 => exact b3a_09bbb_od27_ok
  | 28 => exact b3a_09bbb_od28_ok
  | 29 => exact b3a_09bbb_od29_ok
  | 30 => exact b3a_09bbb_od30_ok
  | 31 => exact b3a_09bbb_od31_ok
  | 32 => exact b3a_09bbb_od32_ok
  | 33 => exact b3a_09bbb_od33_ok
  | 34 => exact b3a_09bbb_od34_ok
  | 35 => exact b3a_09bbb_od35_ok
  | 36 => exact b3a_09bbb_od36_ok
  | 37 => exact b3a_09bbb_od37_ok
  | 38 => exact b3a_09bbb_od38_ok
  | 39 => exact b3a_09bbb_od39_ok
  | 40 => exact b3a_09bbb_od40_ok
  | 41 => exact b3a_09bbb_od41_ok
  | 42 => exact b3a_09bbb_od42_ok
  | 43 => exact b3a_09bbb_od43_ok
  | 44 => exact b3a_09bbb_od44_ok
  | 45 => exact b3a_09bbb_od45_ok
  | 46 => exact b3a_09bbb_od46_ok
  | _ + 47 => simp [b3a_09bbb_oddSpins] at hℓ

theorem b3a_09bbb_excluded.{u, v} {ds de : ℝ}
    (hs0 : (5177 : ℝ) / 10000 ≤ ds) (hs1 : ds ≤ (5184 : ℝ) / 10000)
    (he0 : (12585 : ℝ) / 10000 ≤ de) (he1 : de ≤ (12600 : ℝ) / 10000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b3a_09bbb_excluded_of_cont
    b3a_09bbb_even_ok
    b3a_09bbb_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
