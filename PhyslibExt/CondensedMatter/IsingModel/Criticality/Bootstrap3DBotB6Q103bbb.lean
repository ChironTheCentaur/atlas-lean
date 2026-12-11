/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbbCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbbEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbbOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbbOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbbOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbbOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbbOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbbOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbbOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbbOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbbOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbbOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbbOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbbOdd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6Q103bbbOdd12

/-!
# Mixed Odd (Final) for `[0.518225,0.5184]x[1.39625,1.3965]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [25..46]` for `b6q1_03bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6q1_03bbb_od25_0 :
    b6q1_03bbb_odBoxOk 25
      ⟨52, 53, 2, 22, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_1 :
    b6q1_03bbb_odBoxOk 25
      ⟨106, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_2 :
    b6q1_03bbb_odBoxOk 25
      ⟨107, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_3 :
    b6q1_03bbb_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_4 :
    b6q1_03bbb_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_5 :
    b6q1_03bbb_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_6 :
    b6q1_03bbb_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_7 :
    b6q1_03bbb_odBoxOk 25
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_8 :
    b6q1_03bbb_odBoxOk 25
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_9 :
    b6q1_03bbb_odBoxOk 25
      ⟨121, 125, 4, 18, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_10 :
    b6q1_03bbb_odBoxOk 25
      ⟨125, 129, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_11 :
    b6q1_03bbb_odBoxOk 25
      ⟨129, 133, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_12 :
    b6q1_03bbb_odBoxOk 25
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_13 :
    b6q1_03bbb_odBoxOk 25
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_14 :
    b6q1_03bbb_odBoxOk 25
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_15 :
    b6q1_03bbb_odBoxOk 25
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_16 :
    b6q1_03bbb_odBoxOk 25
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_17 :
    b6q1_03bbb_odBoxOk 25
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_18 :
    b6q1_03bbb_odBoxOk 25
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_19 :
    b6q1_03bbb_odBoxOk 25
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_20 :
    b6q1_03bbb_odBoxOk 25
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_21 :
    b6q1_03bbb_odBoxOk 25
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_22 :
    b6q1_03bbb_odBoxOk 25
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_23 :
    b6q1_03bbb_odBoxOk 25
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_24 :
    b6q1_03bbb_odBoxOk 25
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_25 :
    b6q1_03bbb_odBoxOk 25
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 25
      48 1 26 1 b6q1_03bbb_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od25_25 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bbb_od26_0 :
    b6q1_03bbb_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od26_1 :
    b6q1_03bbb_odBoxOk 26
      ⟨110, 111, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od26_2 :
    b6q1_03bbb_odBoxOk 26
      ⟨111, 113, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od26_3 :
    b6q1_03bbb_odBoxOk 26
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od26_4 :
    b6q1_03bbb_odBoxOk 26
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od26_5 :
    b6q1_03bbb_odBoxOk 26
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od26_6 :
    b6q1_03bbb_odBoxOk 26
      ⟨119, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od26_7 :
    b6q1_03bbb_odBoxOk 26
      ⟨121, 123, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od26_8 :
    b6q1_03bbb_odBoxOk 26
      ⟨123, 127, 4, 18, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od26_9 :
    b6q1_03bbb_odBoxOk 26
      ⟨127, 131, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od26_10 :
    b6q1_03bbb_odBoxOk 26
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od26_11 :
    b6q1_03bbb_odBoxOk 26
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od26_12 :
    b6q1_03bbb_odBoxOk 26
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od26_13 :
    b6q1_03bbb_odBoxOk 26
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od26_14 :
    b6q1_03bbb_odBoxOk 26
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od26_15 :
    b6q1_03bbb_odBoxOk 26
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od26_16 :
    b6q1_03bbb_odBoxOk 26
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od26_17 :
    b6q1_03bbb_odBoxOk 26
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od26_18 :
    b6q1_03bbb_odBoxOk 26
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od26_19 :
    b6q1_03bbb_odBoxOk 26
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od26_20 :
    b6q1_03bbb_odBoxOk 26
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od26_21 :
    b6q1_03bbb_odBoxOk 26
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 26
      48 1 27 1 b6q1_03bbb_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od26_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od26_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od26_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od26_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od26_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od26_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od26_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od26_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od26_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bbb_od27_0 :
    b6q1_03bbb_odBoxOk 27
      ⟨56, 57, 2, 20, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od27_1 :
    b6q1_03bbb_odBoxOk 27
      ⟨114, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od27_2 :
    b6q1_03bbb_odBoxOk 27
      ⟨115, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od27_3 :
    b6q1_03bbb_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od27_4 :
    b6q1_03bbb_odBoxOk 27
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od27_5 :
    b6q1_03bbb_odBoxOk 27
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od27_6 :
    b6q1_03bbb_odBoxOk 27
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od27_7 :
    b6q1_03bbb_odBoxOk 27
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od27_8 :
    b6q1_03bbb_odBoxOk 27
      ⟨127, 131, 4, 17, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od27_9 :
    b6q1_03bbb_odBoxOk 27
      ⟨131, 135, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od27_10 :
    b6q1_03bbb_odBoxOk 27
      ⟨135, 139, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od27_11 :
    b6q1_03bbb_odBoxOk 27
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od27_12 :
    b6q1_03bbb_odBoxOk 27
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od27_13 :
    b6q1_03bbb_odBoxOk 27
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od27_14 :
    b6q1_03bbb_odBoxOk 27
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od27_15 :
    b6q1_03bbb_odBoxOk 27
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od27_16 :
    b6q1_03bbb_odBoxOk 27
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od27_17 :
    b6q1_03bbb_odBoxOk 27
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od27_18 :
    b6q1_03bbb_odBoxOk 27
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od27_19 :
    b6q1_03bbb_odBoxOk 27
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od27_20 :
    b6q1_03bbb_odBoxOk 27
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od27_21 :
    b6q1_03bbb_odBoxOk 27
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od27_22 :
    b6q1_03bbb_odBoxOk 27
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od27_23 :
    b6q1_03bbb_odBoxOk 27
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 27
      48 1 28 1 b6q1_03bbb_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od27_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od27_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od27_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od27_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od27_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od27_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od27_23 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bbb_od28_0 :
    b6q1_03bbb_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od28_1 :
    b6q1_03bbb_odBoxOk 28
      ⟨59, 60, 2, 19, 15, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od28_2 :
    b6q1_03bbb_odBoxOk 28
      ⟨60, 61, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od28_3 :
    b6q1_03bbb_odBoxOk 28
      ⟨61, 62, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od28_4 :
    b6q1_03bbb_odBoxOk 28
      ⟨62, 63, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od28_5 :
    b6q1_03bbb_odBoxOk 28
      ⟨63, 64, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od28_6 :
    b6q1_03bbb_odBoxOk 28
      ⟨32, 33, 1, 16, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od28_7 :
    b6q1_03bbb_odBoxOk 28
      ⟨33, 34, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od28_8 :
    b6q1_03bbb_odBoxOk 28
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od28_9 :
    b6q1_03bbb_odBoxOk 28
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od28_10 :
    b6q1_03bbb_odBoxOk 28
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od28_11 :
    b6q1_03bbb_odBoxOk 28
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od28_12 :
    b6q1_03bbb_odBoxOk 28
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od28_13 :
    b6q1_03bbb_odBoxOk 28
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od28_14 :
    b6q1_03bbb_odBoxOk 28
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od28_15 :
    b6q1_03bbb_odBoxOk 28
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od28_16 :
    b6q1_03bbb_odBoxOk 28
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od28_17 :
    b6q1_03bbb_odBoxOk 28
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od28_18 :
    b6q1_03bbb_odBoxOk 28
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 28
      48 1 29 1 b6q1_03bbb_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od28_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od28_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od28_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od28_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od28_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od28_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od28_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bbb_od29_0 :
    b6q1_03bbb_odBoxOk 29
      ⟨60, 61, 2, 18, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od29_1 :
    b6q1_03bbb_odBoxOk 29
      ⟨122, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od29_2 :
    b6q1_03bbb_odBoxOk 29
      ⟨123, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od29_3 :
    b6q1_03bbb_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od29_4 :
    b6q1_03bbb_odBoxOk 29
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od29_5 :
    b6q1_03bbb_odBoxOk 29
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od29_6 :
    b6q1_03bbb_odBoxOk 29
      ⟨131, 135, 4, 16, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od29_7 :
    b6q1_03bbb_odBoxOk 29
      ⟨135, 139, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od29_8 :
    b6q1_03bbb_odBoxOk 29
      ⟨139, 143, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od29_9 :
    b6q1_03bbb_odBoxOk 29
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od29_10 :
    b6q1_03bbb_odBoxOk 29
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od29_11 :
    b6q1_03bbb_odBoxOk 29
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od29_12 :
    b6q1_03bbb_odBoxOk 29
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od29_13 :
    b6q1_03bbb_odBoxOk 29
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od29_14 :
    b6q1_03bbb_odBoxOk 29
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od29_15 :
    b6q1_03bbb_odBoxOk 29
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od29_16 :
    b6q1_03bbb_odBoxOk 29
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od29_17 :
    b6q1_03bbb_odBoxOk 29
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od29_18 :
    b6q1_03bbb_odBoxOk 29
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od29_19 :
    b6q1_03bbb_odBoxOk 29
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od29_20 :
    b6q1_03bbb_odBoxOk 29
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 29
      48 1 30 1 b6q1_03bbb_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od29_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od29_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od29_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od29_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od29_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od29_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od29_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od29_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bbb_od30_0 :
    b6q1_03bbb_odBoxOk 30
      ⟨62, 63, 2, 17, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od30_1 :
    b6q1_03bbb_odBoxOk 30
      ⟨63, 64, 2, 17, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od30_2 :
    b6q1_03bbb_odBoxOk 30
      ⟨64, 65, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od30_3 :
    b6q1_03bbb_odBoxOk 30
      ⟨65, 66, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od30_4 :
    b6q1_03bbb_odBoxOk 30
      ⟨66, 67, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od30_5 :
    b6q1_03bbb_odBoxOk 30
      ⟨67, 69, 2, 15, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od30_6 :
    b6q1_03bbb_odBoxOk 30
      ⟨69, 71, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od30_7 :
    b6q1_03bbb_odBoxOk 30
      ⟨71, 73, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od30_8 :
    b6q1_03bbb_odBoxOk 30
      ⟨73, 75, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od30_9 :
    b6q1_03bbb_odBoxOk 30
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od30_10 :
    b6q1_03bbb_odBoxOk 30
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od30_11 :
    b6q1_03bbb_odBoxOk 30
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od30_12 :
    b6q1_03bbb_odBoxOk 30
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od30_13 :
    b6q1_03bbb_odBoxOk 30
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od30_14 :
    b6q1_03bbb_odBoxOk 30
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od30_15 :
    b6q1_03bbb_odBoxOk 30
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od30_16 :
    b6q1_03bbb_odBoxOk 30
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od30_17 :
    b6q1_03bbb_odBoxOk 30
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 30
      48 1 31 1 b6q1_03bbb_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od30_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od30_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od30_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od30_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od30_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od30_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od30_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od30_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bbb_od31_0 :
    b6q1_03bbb_odBoxOk 31
      ⟨64, 65, 2, 16, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od31_1 :
    b6q1_03bbb_odBoxOk 31
      ⟨130, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od31_2 :
    b6q1_03bbb_odBoxOk 31
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od31_3 :
    b6q1_03bbb_odBoxOk 31
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od31_4 :
    b6q1_03bbb_odBoxOk 31
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od31_5 :
    b6q1_03bbb_odBoxOk 31
      ⟨137, 141, 4, 14, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od31_6 :
    b6q1_03bbb_odBoxOk 31
      ⟨141, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od31_7 :
    b6q1_03bbb_odBoxOk 31
      ⟨145, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od31_8 :
    b6q1_03bbb_odBoxOk 31
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od31_9 :
    b6q1_03bbb_odBoxOk 31
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od31_10 :
    b6q1_03bbb_odBoxOk 31
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od31_11 :
    b6q1_03bbb_odBoxOk 31
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od31_12 :
    b6q1_03bbb_odBoxOk 31
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od31_13 :
    b6q1_03bbb_odBoxOk 31
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od31_14 :
    b6q1_03bbb_odBoxOk 31
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od31_15 :
    b6q1_03bbb_odBoxOk 31
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od31_16 :
    b6q1_03bbb_odBoxOk 31
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od31_17 :
    b6q1_03bbb_odBoxOk 31
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od31_18 :
    b6q1_03bbb_odBoxOk 31
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 31
      48 1 32 1 b6q1_03bbb_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od31_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od31_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od31_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od31_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od31_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od31_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od31_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od31_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bbb_od32_0 :
    b6q1_03bbb_odBoxOk 32
      ⟨66, 67, 2, 15, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od32_1 :
    b6q1_03bbb_odBoxOk 32
      ⟨67, 68, 2, 15, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od32_2 :
    b6q1_03bbb_odBoxOk 32
      ⟨68, 69, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od32_3 :
    b6q1_03bbb_odBoxOk 32
      ⟨69, 70, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od32_4 :
    b6q1_03bbb_odBoxOk 32
      ⟨35, 36, 1, 13, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od32_5 :
    b6q1_03bbb_odBoxOk 32
      ⟨36, 37, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od32_6 :
    b6q1_03bbb_odBoxOk 32
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od32_7 :
    b6q1_03bbb_odBoxOk 32
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od32_8 :
    b6q1_03bbb_odBoxOk 32
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od32_9 :
    b6q1_03bbb_odBoxOk 32
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od32_10 :
    b6q1_03bbb_odBoxOk 32
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od32_11 :
    b6q1_03bbb_odBoxOk 32
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od32_12 :
    b6q1_03bbb_odBoxOk 32
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od32_13 :
    b6q1_03bbb_odBoxOk 32
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od32_14 :
    b6q1_03bbb_odBoxOk 32
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 32
      48 1 33 1 b6q1_03bbb_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od32_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od32_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od32_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od32_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od32_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od32_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bbb_od33_0 :
    b6q1_03bbb_odBoxOk 33
      ⟨68, 69, 2, 14, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od33_1 :
    b6q1_03bbb_odBoxOk 33
      ⟨69, 70, 2, 14, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od33_2 :
    b6q1_03bbb_odBoxOk 33
      ⟨70, 71, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od33_3 :
    b6q1_03bbb_odBoxOk 33
      ⟨71, 72, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od33_4 :
    b6q1_03bbb_odBoxOk 33
      ⟨36, 37, 1, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od33_5 :
    b6q1_03bbb_odBoxOk 33
      ⟨37, 38, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od33_6 :
    b6q1_03bbb_odBoxOk 33
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od33_7 :
    b6q1_03bbb_odBoxOk 33
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od33_8 :
    b6q1_03bbb_odBoxOk 33
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od33_9 :
    b6q1_03bbb_odBoxOk 33
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od33_10 :
    b6q1_03bbb_odBoxOk 33
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od33_11 :
    b6q1_03bbb_odBoxOk 33
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od33_12 :
    b6q1_03bbb_odBoxOk 33
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od33_13 :
    b6q1_03bbb_odBoxOk 33
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od33_14 :
    b6q1_03bbb_odBoxOk 33
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od33_15 :
    b6q1_03bbb_odBoxOk 33
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 33
      48 1 34 1 b6q1_03bbb_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od33_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od33_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od33_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od33_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od33_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od33_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od33_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bbb_od34_0 :
    b6q1_03bbb_odBoxOk 34
      ⟨70, 71, 2, 13, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od34_1 :
    b6q1_03bbb_odBoxOk 34
      ⟨71, 72, 2, 13, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od34_2 :
    b6q1_03bbb_odBoxOk 34
      ⟨72, 73, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od34_3 :
    b6q1_03bbb_odBoxOk 34
      ⟨73, 75, 2, 12, 12, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od34_4 :
    b6q1_03bbb_odBoxOk 34
      ⟨75, 77, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od34_5 :
    b6q1_03bbb_odBoxOk 34
      ⟨77, 79, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od34_6 :
    b6q1_03bbb_odBoxOk 34
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od34_7 :
    b6q1_03bbb_odBoxOk 34
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od34_8 :
    b6q1_03bbb_odBoxOk 34
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od34_9 :
    b6q1_03bbb_odBoxOk 34
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od34_10 :
    b6q1_03bbb_odBoxOk 34
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od34_11 :
    b6q1_03bbb_odBoxOk 34
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od34_12 :
    b6q1_03bbb_odBoxOk 34
      ⟨91, 95, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od34_13 :
    b6q1_03bbb_odBoxOk 34
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 34
      48 1 35 1 b6q1_03bbb_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od34_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od34_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od34_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od34_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od34_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od34_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bbb_od35_0 :
    b6q1_03bbb_odBoxOk 35
      ⟨72, 73, 2, 12, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od35_1 :
    b6q1_03bbb_odBoxOk 35
      ⟨73, 74, 2, 12, 12, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od35_2 :
    b6q1_03bbb_odBoxOk 35
      ⟨74, 75, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od35_3 :
    b6q1_03bbb_odBoxOk 35
      ⟨75, 77, 2, 11, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od35_4 :
    b6q1_03bbb_odBoxOk 35
      ⟨77, 79, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od35_5 :
    b6q1_03bbb_odBoxOk 35
      ⟨79, 81, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od35_6 :
    b6q1_03bbb_odBoxOk 35
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od35_7 :
    b6q1_03bbb_odBoxOk 35
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od35_8 :
    b6q1_03bbb_odBoxOk 35
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od35_9 :
    b6q1_03bbb_odBoxOk 35
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od35_10 :
    b6q1_03bbb_odBoxOk 35
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od35_11 :
    b6q1_03bbb_odBoxOk 35
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od35_12 :
    b6q1_03bbb_odBoxOk 35
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 35
      48 1 36 1 b6q1_03bbb_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od35_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od35_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od35_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bbb_od36_0 :
    b6q1_03bbb_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od36_1 :
    b6q1_03bbb_odBoxOk 36
      ⟨75, 76, 2, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od36_2 :
    b6q1_03bbb_odBoxOk 36
      ⟨76, 77, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od36_3 :
    b6q1_03bbb_odBoxOk 36
      ⟨77, 79, 2, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od36_4 :
    b6q1_03bbb_odBoxOk 36
      ⟨79, 81, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od36_5 :
    b6q1_03bbb_odBoxOk 36
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od36_6 :
    b6q1_03bbb_odBoxOk 36
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od36_7 :
    b6q1_03bbb_odBoxOk 36
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od36_8 :
    b6q1_03bbb_odBoxOk 36
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od36_9 :
    b6q1_03bbb_odBoxOk 36
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od36_10 :
    b6q1_03bbb_odBoxOk 36
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od36_11 :
    b6q1_03bbb_odBoxOk 36
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 36
      48 1 37 1 b6q1_03bbb_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od36_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od36_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od36_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od36_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od36_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bbb_od37_0 :
    b6q1_03bbb_odBoxOk 37
      ⟨76, 77, 2, 10, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od37_1 :
    b6q1_03bbb_odBoxOk 37
      ⟨77, 78, 2, 10, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od37_2 :
    b6q1_03bbb_odBoxOk 37
      ⟨78, 79, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od37_3 :
    b6q1_03bbb_odBoxOk 37
      ⟨79, 81, 2, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od37_4 :
    b6q1_03bbb_odBoxOk 37
      ⟨81, 83, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od37_5 :
    b6q1_03bbb_odBoxOk 37
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od37_6 :
    b6q1_03bbb_odBoxOk 37
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od37_7 :
    b6q1_03bbb_odBoxOk 37
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od37_8 :
    b6q1_03bbb_odBoxOk 37
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od37_9 :
    b6q1_03bbb_odBoxOk 37
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od37_10 :
    b6q1_03bbb_odBoxOk 37
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 37
      48 1 38 1 b6q1_03bbb_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od37_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bbb_od38_0 :
    b6q1_03bbb_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od38_1 :
    b6q1_03bbb_odBoxOk 38
      ⟨79, 80, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od38_2 :
    b6q1_03bbb_odBoxOk 38
      ⟨80, 81, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od38_3 :
    b6q1_03bbb_odBoxOk 38
      ⟨81, 83, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od38_4 :
    b6q1_03bbb_odBoxOk 38
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od38_5 :
    b6q1_03bbb_odBoxOk 38
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od38_6 :
    b6q1_03bbb_odBoxOk 38
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od38_7 :
    b6q1_03bbb_odBoxOk 38
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od38_8 :
    b6q1_03bbb_odBoxOk 38
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od38_9 :
    b6q1_03bbb_odBoxOk 38
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 38
      48 1 39 1 b6q1_03bbb_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od38_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od38_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od38_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od38_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bbb_od39_0 :
    b6q1_03bbb_odBoxOk 39
      ⟨80, 81, 2, 8, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od39_1 :
    b6q1_03bbb_odBoxOk 39
      ⟨81, 82, 2, 8, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od39_2 :
    b6q1_03bbb_odBoxOk 39
      ⟨82, 83, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od39_3 :
    b6q1_03bbb_odBoxOk 39
      ⟨83, 85, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od39_4 :
    b6q1_03bbb_odBoxOk 39
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od39_5 :
    b6q1_03bbb_odBoxOk 39
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od39_6 :
    b6q1_03bbb_odBoxOk 39
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od39_7 :
    b6q1_03bbb_odBoxOk 39
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od39_8 :
    b6q1_03bbb_odBoxOk 39
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od39_9 :
    b6q1_03bbb_odBoxOk 39
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 39
      48 1 40 1 b6q1_03bbb_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od39_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od39_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bbb_od40_0 :
    b6q1_03bbb_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od40_1 :
    b6q1_03bbb_odBoxOk 40
      ⟨83, 84, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od40_2 :
    b6q1_03bbb_odBoxOk 40
      ⟨84, 85, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od40_3 :
    b6q1_03bbb_odBoxOk 40
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od40_4 :
    b6q1_03bbb_odBoxOk 40
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od40_5 :
    b6q1_03bbb_odBoxOk 40
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od40_6 :
    b6q1_03bbb_odBoxOk 40
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od40_7 :
    b6q1_03bbb_odBoxOk 40
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 40
      48 1 41 1 b6q1_03bbb_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od40_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od40_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od40_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bbb_od41_0 :
    b6q1_03bbb_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od41_1 :
    b6q1_03bbb_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od41_2 :
    b6q1_03bbb_odBoxOk 41
      ⟨86, 87, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od41_3 :
    b6q1_03bbb_odBoxOk 41
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od41_4 :
    b6q1_03bbb_odBoxOk 41
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od41_5 :
    b6q1_03bbb_odBoxOk 41
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od41_6 :
    b6q1_03bbb_odBoxOk 41
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od41_7 :
    b6q1_03bbb_odBoxOk 41
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 41
      48 1 42 1 b6q1_03bbb_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od41_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od41_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bbb_od42_0 :
    b6q1_03bbb_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od42_1 :
    b6q1_03bbb_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od42_2 :
    b6q1_03bbb_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od42_3 :
    b6q1_03bbb_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od42_4 :
    b6q1_03bbb_odBoxOk 42
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od42_5 :
    b6q1_03bbb_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 42
      48 1 43 1 b6q1_03bbb_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od42_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od42_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bbb_od43_0 :
    b6q1_03bbb_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od43_1 :
    b6q1_03bbb_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od43_2 :
    b6q1_03bbb_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od43_3 :
    b6q1_03bbb_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od43_4 :
    b6q1_03bbb_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 43
      48 1 44 1 b6q1_03bbb_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od43_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bbb_od44_0 :
    b6q1_03bbb_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od44_1 :
    b6q1_03bbb_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od44_2 :
    b6q1_03bbb_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od44_3 :
    b6q1_03bbb_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 44
      48 1 45 1 b6q1_03bbb_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bbb_od45_0 :
    b6q1_03bbb_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od45_1 :
    b6q1_03bbb_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od45_2 :
    b6q1_03bbb_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 45
      48 1 46 1 b6q1_03bbb_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bbb_od46_0 :
    b6q1_03bbb_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od46_1 :
    b6q1_03bbb_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b6q1_03bbb_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000 46
      48 1 47 1 b6q1_03bbb_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6q1_03bbb_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6q1_03bbb_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      b6q1_03bbb_pPos b6q1_03bbb_pNeg b6q1_03bbb_pPosCol b6q1_03bbb_pNegCol
      20729 20736 55850 55860 40000
      48 1 b6q1_03bbb_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact b6q1_03bbb_od0_ok
  | 1 => exact b6q1_03bbb_od1_ok
  | 2 => exact b6q1_03bbb_od2_ok
  | 3 => exact b6q1_03bbb_od3_ok
  | 4 => exact b6q1_03bbb_od4_ok
  | 5 => exact b6q1_03bbb_od5_ok
  | 6 => exact b6q1_03bbb_od6_ok
  | 7 => exact b6q1_03bbb_od7_ok
  | 8 => exact b6q1_03bbb_od8_ok
  | 9 => exact b6q1_03bbb_od9_ok
  | 10 => exact b6q1_03bbb_od10_ok
  | 11 => exact b6q1_03bbb_od11_ok
  | 12 => exact b6q1_03bbb_od12_ok
  | 13 => exact b6q1_03bbb_od13_ok
  | 14 => exact b6q1_03bbb_od14_ok
  | 15 => exact b6q1_03bbb_od15_ok
  | 16 => exact b6q1_03bbb_od16_ok
  | 17 => exact b6q1_03bbb_od17_ok
  | 18 => exact b6q1_03bbb_od18_ok
  | 19 => exact b6q1_03bbb_od19_ok
  | 20 => exact b6q1_03bbb_od20_ok
  | 21 => exact b6q1_03bbb_od21_ok
  | 22 => exact b6q1_03bbb_od22_ok
  | 23 => exact b6q1_03bbb_od23_ok
  | 24 => exact b6q1_03bbb_od24_ok
  | 25 => exact b6q1_03bbb_od25_ok
  | 26 => exact b6q1_03bbb_od26_ok
  | 27 => exact b6q1_03bbb_od27_ok
  | 28 => exact b6q1_03bbb_od28_ok
  | 29 => exact b6q1_03bbb_od29_ok
  | 30 => exact b6q1_03bbb_od30_ok
  | 31 => exact b6q1_03bbb_od31_ok
  | 32 => exact b6q1_03bbb_od32_ok
  | 33 => exact b6q1_03bbb_od33_ok
  | 34 => exact b6q1_03bbb_od34_ok
  | 35 => exact b6q1_03bbb_od35_ok
  | 36 => exact b6q1_03bbb_od36_ok
  | 37 => exact b6q1_03bbb_od37_ok
  | 38 => exact b6q1_03bbb_od38_ok
  | 39 => exact b6q1_03bbb_od39_ok
  | 40 => exact b6q1_03bbb_od40_ok
  | 41 => exact b6q1_03bbb_od41_ok
  | 42 => exact b6q1_03bbb_od42_ok
  | 43 => exact b6q1_03bbb_od43_ok
  | 44 => exact b6q1_03bbb_od44_ok
  | 45 => exact b6q1_03bbb_od45_ok
  | 46 => exact b6q1_03bbb_od46_ok
  | _ + 47 => simp [b6q1_03bbb_oddSpins] at hℓ

theorem b6q1_03bbb_excluded.{u, v} {ds de : ℝ}
    (hs0 : (20729 : ℝ) / 40000 ≤ ds) (hs1 : ds ≤ (20736 : ℝ) / 40000)
    (he0 : (55850 : ℝ) / 40000 ≤ de) (he1 : de ≤ (55860 : ℝ) / 40000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b6q1_03bbb_excluded_of_parts
    b6q1_03bbb_coneE_ok b6q1_03bbb_coneP_ok b6q1_03bbb_coneN_ok
    b6q1_03bbb_even_ok
    b6q1_03bbb_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
