/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Cone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Even
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Odd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Odd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Odd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Odd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Odd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Odd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Odd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Odd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Odd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Odd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Odd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Odd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Odd12

/-!
# Mixed Odd (Final) for `[0.51425,0.5145]x[1.368,1.3695]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [24..46]` for `hr1l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr1l_00_od24_0 :
    hr1l_00_odBoxOk 24
      ⟨50, 51, 2, 23, 7, 3, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od24_1 :
    hr1l_00_odBoxOk 24
      ⟨51, 52, 2, 23, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od24_2 :
    hr1l_00_odBoxOk 24
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od24_3 :
    hr1l_00_odBoxOk 24
      ⟨53, 55, 2, 22, 9, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od24_4 :
    hr1l_00_odBoxOk 24
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od24_5 :
    hr1l_00_odBoxOk 24
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od24_6 :
    hr1l_00_odBoxOk 24
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od24_7 :
    hr1l_00_odBoxOk 24
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od24_8 :
    hr1l_00_odBoxOk 24
      ⟨63, 67, 2, 17, 9, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od24_9 :
    hr1l_00_odBoxOk 24
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od24_10 :
    hr1l_00_odBoxOk 24
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od24_11 :
    hr1l_00_odBoxOk 24
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od24_12 :
    hr1l_00_odBoxOk 24
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od24_13 :
    hr1l_00_odBoxOk 24
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od24_14 :
    hr1l_00_odBoxOk 24
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od24_15 :
    hr1l_00_odBoxOk 24
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od24_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 24
      48 1 25 1 hr1l_00_od24_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od24_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od24_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od24_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od24_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od24_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od24_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od24_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od24_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od24_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od24_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od24_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od24_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od24_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od24_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od24_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od24_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr1l_00_od25_0 :
    hr1l_00_odBoxOk 25
      ⟨52, 53, 2, 22, 6, 0, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od25_1 :
    hr1l_00_odBoxOk 25
      ⟨106, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od25_2 :
    hr1l_00_odBoxOk 25
      ⟨107, 109, 4, 22, 8, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od25_3 :
    hr1l_00_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od25_4 :
    hr1l_00_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od25_5 :
    hr1l_00_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od25_6 :
    hr1l_00_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od25_7 :
    hr1l_00_odBoxOk 25
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od25_8 :
    hr1l_00_odBoxOk 25
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od25_9 :
    hr1l_00_odBoxOk 25
      ⟨121, 123, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od25_10 :
    hr1l_00_odBoxOk 25
      ⟨123, 127, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od25_11 :
    hr1l_00_odBoxOk 25
      ⟨127, 131, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od25_12 :
    hr1l_00_odBoxOk 25
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od25_13 :
    hr1l_00_odBoxOk 25
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od25_14 :
    hr1l_00_odBoxOk 25
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od25_15 :
    hr1l_00_odBoxOk 25
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od25_16 :
    hr1l_00_odBoxOk 25
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od25_17 :
    hr1l_00_odBoxOk 25
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od25_18 :
    hr1l_00_odBoxOk 25
      ⟨155, 163, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od25_19 :
    hr1l_00_odBoxOk 25
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od25_20 :
    hr1l_00_odBoxOk 25
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od25_21 :
    hr1l_00_odBoxOk 25
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od25_22 :
    hr1l_00_odBoxOk 25
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od25_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 25
      48 1 26 1 hr1l_00_od25_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od25_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od25_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od25_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od25_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od25_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od25_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od25_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od25_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od25_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od25_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od25_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od25_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od25_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od25_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od25_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od25_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od25_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od25_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od25_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od25_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od25_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od25_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od25_22 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr1l_00_od26_0 :
    hr1l_00_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 3, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od26_1 :
    hr1l_00_odBoxOk 26
      ⟨55, 56, 2, 21, 13, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od26_2 :
    hr1l_00_odBoxOk 26
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od26_3 :
    hr1l_00_odBoxOk 26
      ⟨57, 59, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od26_4 :
    hr1l_00_odBoxOk 26
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od26_5 :
    hr1l_00_odBoxOk 26
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od26_6 :
    hr1l_00_odBoxOk 26
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od26_7 :
    hr1l_00_odBoxOk 26
      ⟨65, 69, 2, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od26_8 :
    hr1l_00_odBoxOk 26
      ⟨69, 73, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od26_9 :
    hr1l_00_odBoxOk 26
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od26_10 :
    hr1l_00_odBoxOk 26
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od26_11 :
    hr1l_00_odBoxOk 26
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od26_12 :
    hr1l_00_odBoxOk 26
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od26_13 :
    hr1l_00_odBoxOk 26
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od26_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 26
      48 1 27 1 hr1l_00_od26_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od26_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od26_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od26_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od26_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od26_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od26_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od26_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od26_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od26_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od26_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od26_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od26_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od26_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od26_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr1l_00_od27_0 :
    hr1l_00_odBoxOk 27
      ⟨56, 57, 2, 20, 6, 0, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od27_1 :
    hr1l_00_odBoxOk 27
      ⟨114, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od27_2 :
    hr1l_00_odBoxOk 27
      ⟨115, 117, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od27_3 :
    hr1l_00_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od27_4 :
    hr1l_00_odBoxOk 27
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od27_5 :
    hr1l_00_odBoxOk 27
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od27_6 :
    hr1l_00_odBoxOk 27
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od27_7 :
    hr1l_00_odBoxOk 27
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od27_8 :
    hr1l_00_odBoxOk 27
      ⟨127, 131, 4, 17, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od27_9 :
    hr1l_00_odBoxOk 27
      ⟨131, 135, 4, 16, 9, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od27_10 :
    hr1l_00_odBoxOk 27
      ⟨135, 139, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od27_11 :
    hr1l_00_odBoxOk 27
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od27_12 :
    hr1l_00_odBoxOk 27
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od27_13 :
    hr1l_00_odBoxOk 27
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od27_14 :
    hr1l_00_odBoxOk 27
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od27_15 :
    hr1l_00_odBoxOk 27
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od27_16 :
    hr1l_00_odBoxOk 27
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od27_17 :
    hr1l_00_odBoxOk 27
      ⟨163, 171, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od27_18 :
    hr1l_00_odBoxOk 27
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od27_19 :
    hr1l_00_odBoxOk 27
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od27_20 :
    hr1l_00_odBoxOk 27
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od27_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 27
      48 1 28 1 hr1l_00_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od27_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od27_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od27_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od27_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od27_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od27_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od27_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od27_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od27_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od27_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od27_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od27_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od27_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od27_20 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr1l_00_od28_0 :
    hr1l_00_odBoxOk 28
      ⟨58, 59, 2, 19, 8, 0, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od28_1 :
    hr1l_00_odBoxOk 28
      ⟨59, 60, 2, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od28_2 :
    hr1l_00_odBoxOk 28
      ⟨30, 31, 1, 18, 12, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od28_3 :
    hr1l_00_odBoxOk 28
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od28_4 :
    hr1l_00_odBoxOk 28
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od28_5 :
    hr1l_00_odBoxOk 28
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od28_6 :
    hr1l_00_odBoxOk 28
      ⟨34, 36, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od28_7 :
    hr1l_00_odBoxOk 28
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od28_8 :
    hr1l_00_odBoxOk 28
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od28_9 :
    hr1l_00_odBoxOk 28
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od28_10 :
    hr1l_00_odBoxOk 28
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od28_11 :
    hr1l_00_odBoxOk 28
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od28_12 :
    hr1l_00_odBoxOk 28
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od28_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 28
      48 1 29 1 hr1l_00_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od28_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od28_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od28_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr1l_00_od29_0 :
    hr1l_00_odBoxOk 29
      ⟨60, 61, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od29_1 :
    hr1l_00_odBoxOk 29
      ⟨122, 123, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od29_2 :
    hr1l_00_odBoxOk 29
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od29_3 :
    hr1l_00_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od29_4 :
    hr1l_00_odBoxOk 29
      ⟨127, 131, 4, 17, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od29_5 :
    hr1l_00_odBoxOk 29
      ⟨131, 135, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od29_6 :
    hr1l_00_odBoxOk 29
      ⟨135, 139, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od29_7 :
    hr1l_00_odBoxOk 29
      ⟨139, 143, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od29_8 :
    hr1l_00_odBoxOk 29
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od29_9 :
    hr1l_00_odBoxOk 29
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od29_10 :
    hr1l_00_odBoxOk 29
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od29_11 :
    hr1l_00_odBoxOk 29
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od29_12 :
    hr1l_00_odBoxOk 29
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od29_13 :
    hr1l_00_odBoxOk 29
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od29_14 :
    hr1l_00_odBoxOk 29
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od29_15 :
    hr1l_00_odBoxOk 29
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od29_16 :
    hr1l_00_odBoxOk 29
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od29_17 :
    hr1l_00_odBoxOk 29
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 29
      48 1 30 1 hr1l_00_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od29_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od29_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od29_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od29_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od29_17 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr1l_00_od30_0 :
    hr1l_00_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 0, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od30_1 :
    hr1l_00_odBoxOk 30
      ⟨63, 64, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od30_2 :
    hr1l_00_odBoxOk 30
      ⟨32, 33, 1, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od30_3 :
    hr1l_00_odBoxOk 30
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od30_4 :
    hr1l_00_odBoxOk 30
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od30_5 :
    hr1l_00_odBoxOk 30
      ⟨35, 37, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od30_6 :
    hr1l_00_odBoxOk 30
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od30_7 :
    hr1l_00_odBoxOk 30
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od30_8 :
    hr1l_00_odBoxOk 30
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od30_9 :
    hr1l_00_odBoxOk 30
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od30_10 :
    hr1l_00_odBoxOk 30
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 30
      48 1 31 1 hr1l_00_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od30_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr1l_00_od31_0 :
    hr1l_00_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od31_1 :
    hr1l_00_odBoxOk 31
      ⟨130, 131, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od31_2 :
    hr1l_00_odBoxOk 31
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od31_3 :
    hr1l_00_odBoxOk 31
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od31_4 :
    hr1l_00_odBoxOk 31
      ⟨135, 139, 4, 15, 9, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od31_5 :
    hr1l_00_odBoxOk 31
      ⟨139, 143, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od31_6 :
    hr1l_00_odBoxOk 31
      ⟨143, 147, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od31_7 :
    hr1l_00_odBoxOk 31
      ⟨147, 151, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od31_8 :
    hr1l_00_odBoxOk 31
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od31_9 :
    hr1l_00_odBoxOk 31
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od31_10 :
    hr1l_00_odBoxOk 31
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od31_11 :
    hr1l_00_odBoxOk 31
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od31_12 :
    hr1l_00_odBoxOk 31
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od31_13 :
    hr1l_00_odBoxOk 31
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od31_14 :
    hr1l_00_odBoxOk 31
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od31_15 :
    hr1l_00_odBoxOk 31
      ⟨179, 187, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od31_16 :
    hr1l_00_odBoxOk 31
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 31
      48 1 32 1 hr1l_00_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od31_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od31_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od31_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od31_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od31_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od31_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr1l_00_od32_0 :
    hr1l_00_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 0, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od32_1 :
    hr1l_00_odBoxOk 32
      ⟨67, 68, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od32_2 :
    hr1l_00_odBoxOk 32
      ⟨34, 35, 1, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od32_3 :
    hr1l_00_odBoxOk 32
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od32_4 :
    hr1l_00_odBoxOk 32
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od32_5 :
    hr1l_00_odBoxOk 32
      ⟨37, 39, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od32_6 :
    hr1l_00_odBoxOk 32
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od32_7 :
    hr1l_00_odBoxOk 32
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od32_8 :
    hr1l_00_odBoxOk 32
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od32_9 :
    hr1l_00_odBoxOk 32
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 32
      48 1 33 1 hr1l_00_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od32_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr1l_00_od33_0 :
    hr1l_00_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od33_1 :
    hr1l_00_odBoxOk 33
      ⟨138, 139, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od33_2 :
    hr1l_00_odBoxOk 33
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od33_3 :
    hr1l_00_odBoxOk 33
      ⟨141, 143, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od33_4 :
    hr1l_00_odBoxOk 33
      ⟨143, 147, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od33_5 :
    hr1l_00_odBoxOk 33
      ⟨147, 151, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od33_6 :
    hr1l_00_odBoxOk 33
      ⟨151, 155, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od33_7 :
    hr1l_00_odBoxOk 33
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od33_8 :
    hr1l_00_odBoxOk 33
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od33_9 :
    hr1l_00_odBoxOk 33
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od33_10 :
    hr1l_00_odBoxOk 33
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od33_11 :
    hr1l_00_odBoxOk 33
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od33_12 :
    hr1l_00_odBoxOk 33
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od33_13 :
    hr1l_00_odBoxOk 33
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od33_14 :
    hr1l_00_odBoxOk 33
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od33_15 :
    hr1l_00_odBoxOk 33
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 33
      48 1 34 1 hr1l_00_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od33_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od33_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od33_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od33_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od33_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od33_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od33_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr1l_00_od34_0 :
    hr1l_00_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 0, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od34_1 :
    hr1l_00_odBoxOk 34
      ⟨71, 72, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od34_2 :
    hr1l_00_odBoxOk 34
      ⟨36, 37, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od34_3 :
    hr1l_00_odBoxOk 34
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od34_4 :
    hr1l_00_odBoxOk 34
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od34_5 :
    hr1l_00_odBoxOk 34
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od34_6 :
    hr1l_00_odBoxOk 34
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od34_7 :
    hr1l_00_odBoxOk 34
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od34_8 :
    hr1l_00_odBoxOk 34
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 34
      48 1 35 1 hr1l_00_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od34_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr1l_00_od35_0 :
    hr1l_00_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od35_1 :
    hr1l_00_odBoxOk 35
      ⟨146, 147, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od35_2 :
    hr1l_00_odBoxOk 35
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od35_3 :
    hr1l_00_odBoxOk 35
      ⟨149, 153, 4, 11, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od35_4 :
    hr1l_00_odBoxOk 35
      ⟨153, 157, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od35_5 :
    hr1l_00_odBoxOk 35
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od35_6 :
    hr1l_00_odBoxOk 35
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od35_7 :
    hr1l_00_odBoxOk 35
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od35_8 :
    hr1l_00_odBoxOk 35
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od35_9 :
    hr1l_00_odBoxOk 35
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od35_10 :
    hr1l_00_odBoxOk 35
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od35_11 :
    hr1l_00_odBoxOk 35
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od35_12 :
    hr1l_00_odBoxOk 35
      ⟨185, 192, 4, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 35
      48 1 36 1 hr1l_00_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od35_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od35_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od35_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr1l_00_od36_0 :
    hr1l_00_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 0, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od36_1 :
    hr1l_00_odBoxOk 36
      ⟨75, 76, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od36_2 :
    hr1l_00_odBoxOk 36
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od36_3 :
    hr1l_00_odBoxOk 36
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od36_4 :
    hr1l_00_odBoxOk 36
      ⟨40, 42, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od36_5 :
    hr1l_00_odBoxOk 36
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od36_6 :
    hr1l_00_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od36_7 :
    hr1l_00_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 36
      48 1 37 1 hr1l_00_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od36_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr1l_00_od37_0 :
    hr1l_00_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od37_1 :
    hr1l_00_odBoxOk 37
      ⟨154, 155, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od37_2 :
    hr1l_00_odBoxOk 37
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od37_3 :
    hr1l_00_odBoxOk 37
      ⟨157, 161, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od37_4 :
    hr1l_00_odBoxOk 37
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od37_5 :
    hr1l_00_odBoxOk 37
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od37_6 :
    hr1l_00_odBoxOk 37
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od37_7 :
    hr1l_00_odBoxOk 37
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od37_8 :
    hr1l_00_odBoxOk 37
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od37_9 :
    hr1l_00_odBoxOk 37
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od37_10 :
    hr1l_00_odBoxOk 37
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od37_11 :
    hr1l_00_odBoxOk 37
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 37
      48 1 38 1 hr1l_00_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od37_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od37_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr1l_00_od38_0 :
    hr1l_00_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 0, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od38_1 :
    hr1l_00_odBoxOk 38
      ⟨79, 80, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od38_2 :
    hr1l_00_odBoxOk 38
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od38_3 :
    hr1l_00_odBoxOk 38
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od38_4 :
    hr1l_00_odBoxOk 38
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od38_5 :
    hr1l_00_odBoxOk 38
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od38_6 :
    hr1l_00_odBoxOk 38
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 38
      48 1 39 1 hr1l_00_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od38_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr1l_00_od39_0 :
    hr1l_00_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od39_1 :
    hr1l_00_odBoxOk 39
      ⟨162, 163, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od39_2 :
    hr1l_00_odBoxOk 39
      ⟨163, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od39_3 :
    hr1l_00_odBoxOk 39
      ⟨165, 169, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od39_4 :
    hr1l_00_odBoxOk 39
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od39_5 :
    hr1l_00_odBoxOk 39
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od39_6 :
    hr1l_00_odBoxOk 39
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od39_7 :
    hr1l_00_odBoxOk 39
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od39_8 :
    hr1l_00_odBoxOk 39
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od39_9 :
    hr1l_00_odBoxOk 39
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 39
      48 1 40 1 hr1l_00_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od39_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od39_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr1l_00_od40_0 :
    hr1l_00_odBoxOk 40
      ⟨82, 83, 2, 7, 6, 0, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od40_1 :
    hr1l_00_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od40_2 :
    hr1l_00_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od40_3 :
    hr1l_00_odBoxOk 40
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od40_4 :
    hr1l_00_odBoxOk 40
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od40_5 :
    hr1l_00_odBoxOk 40
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 40
      48 1 41 1 hr1l_00_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od40_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr1l_00_od41_0 :
    hr1l_00_odBoxOk 41
      ⟨84, 85, 2, 6, 5, 0, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od41_1 :
    hr1l_00_odBoxOk 41
      ⟨170, 171, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od41_2 :
    hr1l_00_odBoxOk 41
      ⟨171, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od41_3 :
    hr1l_00_odBoxOk 41
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od41_4 :
    hr1l_00_odBoxOk 41
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od41_5 :
    hr1l_00_odBoxOk 41
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od41_6 :
    hr1l_00_odBoxOk 41
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od41_7 :
    hr1l_00_odBoxOk 41
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 41
      48 1 42 1 hr1l_00_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od41_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od41_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr1l_00_od42_0 :
    hr1l_00_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od42_1 :
    hr1l_00_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od42_2 :
    hr1l_00_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od42_3 :
    hr1l_00_odBoxOk 42
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od42_4 :
    hr1l_00_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 42
      48 1 43 1 hr1l_00_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od42_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr1l_00_od43_0 :
    hr1l_00_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od43_1 :
    hr1l_00_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od43_2 :
    hr1l_00_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od43_3 :
    hr1l_00_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od43_4 :
    hr1l_00_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 43
      48 1 44 1 hr1l_00_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od43_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr1l_00_od44_0 :
    hr1l_00_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od44_1 :
    hr1l_00_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od44_2 :
    hr1l_00_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od44_3 :
    hr1l_00_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 44
      48 1 45 1 hr1l_00_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr1l_00_od45_0 :
    hr1l_00_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od45_1 :
    hr1l_00_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od45_2 :
    hr1l_00_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 45
      48 1 46 1 hr1l_00_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr1l_00_od46_0 :
    hr1l_00_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od46_1 :
    hr1l_00_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 46
      48 1 47 1 hr1l_00_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem hr1l_00_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000
      48 1 hr1l_00_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact hr1l_00_od0_ok
  | 1 => exact hr1l_00_od1_ok
  | 2 => exact hr1l_00_od2_ok
  | 3 => exact hr1l_00_od3_ok
  | 4 => exact hr1l_00_od4_ok
  | 5 => exact hr1l_00_od5_ok
  | 6 => exact hr1l_00_od6_ok
  | 7 => exact hr1l_00_od7_ok
  | 8 => exact hr1l_00_od8_ok
  | 9 => exact hr1l_00_od9_ok
  | 10 => exact hr1l_00_od10_ok
  | 11 => exact hr1l_00_od11_ok
  | 12 => exact hr1l_00_od12_ok
  | 13 => exact hr1l_00_od13_ok
  | 14 => exact hr1l_00_od14_ok
  | 15 => exact hr1l_00_od15_ok
  | 16 => exact hr1l_00_od16_ok
  | 17 => exact hr1l_00_od17_ok
  | 18 => exact hr1l_00_od18_ok
  | 19 => exact hr1l_00_od19_ok
  | 20 => exact hr1l_00_od20_ok
  | 21 => exact hr1l_00_od21_ok
  | 22 => exact hr1l_00_od22_ok
  | 23 => exact hr1l_00_od23_ok
  | 24 => exact hr1l_00_od24_ok
  | 25 => exact hr1l_00_od25_ok
  | 26 => exact hr1l_00_od26_ok
  | 27 => exact hr1l_00_od27_ok
  | 28 => exact hr1l_00_od28_ok
  | 29 => exact hr1l_00_od29_ok
  | 30 => exact hr1l_00_od30_ok
  | 31 => exact hr1l_00_od31_ok
  | 32 => exact hr1l_00_od32_ok
  | 33 => exact hr1l_00_od33_ok
  | 34 => exact hr1l_00_od34_ok
  | 35 => exact hr1l_00_od35_ok
  | 36 => exact hr1l_00_od36_ok
  | 37 => exact hr1l_00_od37_ok
  | 38 => exact hr1l_00_od38_ok
  | 39 => exact hr1l_00_od39_ok
  | 40 => exact hr1l_00_od40_ok
  | 41 => exact hr1l_00_od41_ok
  | 42 => exact hr1l_00_od42_ok
  | 43 => exact hr1l_00_od43_ok
  | 44 => exact hr1l_00_od44_ok
  | 45 => exact hr1l_00_od45_ok
  | 46 => exact hr1l_00_od46_ok
  | _ + 47 => simp [hr1l_00_oddSpins] at hℓ

theorem hr1l_00_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2057 : ℝ) / 4000 ≤ ds) (hs1 : ds ≤ (2058 : ℝ) / 4000)
    (he0 : (5472 : ℝ) / 4000 ≤ de) (he1 : de ≤ (5478 : ℝ) / 4000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  hr1l_00_excluded_of_parts
    hr1l_00_coneE_ok hr1l_00_coneP_ok hr1l_00_coneN_ok
    hr1l_00_even_ok
    hr1l_00_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
