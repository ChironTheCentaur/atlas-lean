/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM214Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM214Cone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM214Even
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM214Odd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM214Odd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM214Odd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM214Odd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM214Odd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM214Odd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM214Odd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM214Odd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM214Odd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM214Odd9

/-!
# Mixed Odd Continuum (Final) for `[0.5045, 0.5060] x [1.1400, 1.1525]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [27..38]` for `lm214` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm214_od27_0 :
    lm214_odBoxOk 27 ⟨56, 57, 2, 12, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm214_od27_1 :
    lm214_odBoxOk 27 ⟨57, 58, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od27_2 :
    lm214_odBoxOk 27 ⟨29, 30, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od27_3 :
    lm214_odBoxOk 27 ⟨30, 32, 1, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od27_4 :
    lm214_odBoxOk 27 ⟨32, 34, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od27_5 :
    lm214_odBoxOk 27 ⟨34, 36, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od27_6 :
    lm214_odBoxOk 27 ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od27_7 :
    lm214_odBoxOk 27 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od27_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm214_pPos lm214_pNeg
      lm214_pPosCol lm214_pNegCol 1009 1012 2280 2305 2000 27
      40 1 28 1 lm214_od27_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od27_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od27_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od27_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od27_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od27_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od27_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od27_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od27_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm214_od28_0 :
    lm214_odBoxOk 28 ⟨58, 59, 2, 11, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm214_od28_1 :
    lm214_odBoxOk 28 ⟨59, 60, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od28_2 :
    lm214_odBoxOk 28 ⟨30, 31, 1, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od28_3 :
    lm214_odBoxOk 28 ⟨31, 32, 1, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od28_4 :
    lm214_odBoxOk 28 ⟨32, 33, 1, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od28_5 :
    lm214_odBoxOk 28 ⟨33, 34, 1, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od28_6 :
    lm214_odBoxOk 28 ⟨34, 35, 1, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od28_7 :
    lm214_odBoxOk 28 ⟨35, 36, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od28_8 :
    lm214_odBoxOk 28 ⟨36, 37, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od28_9 :
    lm214_odBoxOk 28 ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od28_10 :
    lm214_odBoxOk 28 ⟨38, 40, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od28_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm214_pPos lm214_pNeg
      lm214_pPosCol lm214_pNegCol 1009 1012 2280 2305 2000 28
      40 1 29 1 lm214_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od28_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od28_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od28_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od28_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm214_od29_0 :
    lm214_odBoxOk 29 ⟨60, 61, 2, 10, 8, 0, true⟩ = true := by
  decide +kernel
private theorem lm214_od29_1 :
    lm214_odBoxOk 29 ⟨61, 62, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od29_2 :
    lm214_odBoxOk 29 ⟨31, 32, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od29_3 :
    lm214_odBoxOk 29 ⟨32, 34, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od29_4 :
    lm214_odBoxOk 29 ⟨34, 36, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od29_5 :
    lm214_odBoxOk 29 ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od29_6 :
    lm214_odBoxOk 29 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od29_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm214_pPos lm214_pNeg
      lm214_pPosCol lm214_pNegCol 1009 1012 2280 2305 2000 29
      40 1 30 1 lm214_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od29_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm214_od30_0 :
    lm214_odBoxOk 30 ⟨62, 63, 2, 9, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm214_od30_1 :
    lm214_odBoxOk 30 ⟨63, 64, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od30_2 :
    lm214_odBoxOk 30 ⟨32, 33, 1, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od30_3 :
    lm214_odBoxOk 30 ⟨33, 34, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od30_4 :
    lm214_odBoxOk 30 ⟨34, 35, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od30_5 :
    lm214_odBoxOk 30 ⟨35, 36, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od30_6 :
    lm214_odBoxOk 30 ⟨36, 37, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm214_od30_7 :
    lm214_odBoxOk 30 ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od30_8 :
    lm214_odBoxOk 30 ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od30_9 :
    lm214_odBoxOk 30 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od30_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm214_pPos lm214_pNeg
      lm214_pPosCol lm214_pNegCol 1009 1012 2280 2305 2000 30
      40 1 31 1 lm214_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od30_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm214_od31_0 :
    lm214_odBoxOk 31 ⟨64, 65, 2, 8, 7, 0, true⟩ = true := by
  decide +kernel
private theorem lm214_od31_1 :
    lm214_odBoxOk 31 ⟨65, 66, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od31_2 :
    lm214_odBoxOk 31 ⟨33, 34, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od31_3 :
    lm214_odBoxOk 31 ⟨34, 36, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od31_4 :
    lm214_odBoxOk 31 ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od31_5 :
    lm214_odBoxOk 31 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od31_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm214_pPos lm214_pNeg
      lm214_pPosCol lm214_pNegCol 1009 1012 2280 2305 2000 31
      40 1 32 1 lm214_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od31_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm214_od32_0 :
    lm214_odBoxOk 32 ⟨66, 67, 2, 7, 5, 0, true⟩ = true := by
  decide +kernel
private theorem lm214_od32_1 :
    lm214_odBoxOk 32 ⟨67, 68, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od32_2 :
    lm214_odBoxOk 32 ⟨34, 35, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od32_3 :
    lm214_odBoxOk 32 ⟨35, 36, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od32_4 :
    lm214_odBoxOk 32 ⟨36, 37, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od32_5 :
    lm214_odBoxOk 32 ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od32_6 :
    lm214_odBoxOk 32 ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od32_7 :
    lm214_odBoxOk 32 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od32_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm214_pPos lm214_pNeg
      lm214_pPosCol lm214_pNegCol 1009 1012 2280 2305 2000 32
      40 1 33 1 lm214_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od32_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm214_od33_0 :
    lm214_odBoxOk 33 ⟨68, 69, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem lm214_od33_1 :
    lm214_odBoxOk 33 ⟨69, 70, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od33_2 :
    lm214_odBoxOk 33 ⟨35, 36, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od33_3 :
    lm214_odBoxOk 33 ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od33_4 :
    lm214_odBoxOk 33 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od33_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm214_pPos lm214_pNeg
      lm214_pPosCol lm214_pNegCol 1009 1012 2280 2305 2000 33
      40 1 34 1 lm214_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od33_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm214_od34_0 :
    lm214_odBoxOk 34 ⟨70, 71, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem lm214_od34_1 :
    lm214_odBoxOk 34 ⟨71, 72, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od34_2 :
    lm214_odBoxOk 34 ⟨36, 37, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od34_3 :
    lm214_odBoxOk 34 ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od34_4 :
    lm214_odBoxOk 34 ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od34_5 :
    lm214_odBoxOk 34 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od34_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm214_pPos lm214_pNeg
      lm214_pPosCol lm214_pNegCol 1009 1012 2280 2305 2000 34
      40 1 35 1 lm214_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od34_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm214_od35_0 :
    lm214_odBoxOk 35 ⟨72, 73, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem lm214_od35_1 :
    lm214_odBoxOk 35 ⟨73, 74, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od35_2 :
    lm214_odBoxOk 35 ⟨37, 38, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od35_3 :
    lm214_odBoxOk 35 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od35_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm214_pPos lm214_pNeg
      lm214_pPosCol lm214_pNegCol 1009 1012 2280 2305 2000 35
      40 1 36 1 lm214_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od35_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm214_od36_0 :
    lm214_odBoxOk 36 ⟨74, 75, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem lm214_od36_1 :
    lm214_odBoxOk 36 ⟨75, 76, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od36_2 :
    lm214_odBoxOk 36 ⟨38, 39, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od36_3 :
    lm214_odBoxOk 36 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od36_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm214_pPos lm214_pNeg
      lm214_pPosCol lm214_pNegCol 1009 1012 2280 2305 2000 36
      40 1 37 1 lm214_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od36_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm214_od37_0 :
    lm214_odBoxOk 37 ⟨76, 77, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem lm214_od37_1 :
    lm214_odBoxOk 37 ⟨77, 78, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od37_2 :
    lm214_odBoxOk 37 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od37_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm214_pPos lm214_pNeg
      lm214_pPosCol lm214_pNegCol 1009 1012 2280 2305 2000 37
      40 1 38 1 lm214_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od37_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm214_od38_0 :
    lm214_odBoxOk 38 ⟨78, 79, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem lm214_od38_1 :
    lm214_odBoxOk 38 ⟨79, 80, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm214_od38_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      lm214_pPos lm214_pNeg
      lm214_pPosCol lm214_pNegCol 1009 1012 2280 2305 2000 38
      40 1 39 1 lm214_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm214_od38_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm214_odd_ok :
    checkOddContinuumFast s25_scale 9 s25_sqrt2I
      lm214_pPos lm214_pNeg
      lm214_pPosCol lm214_pNegCol 1009 1012 2280 2305 2000
      40 1 lm214_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm214_od0_ok
  | 1 => exact lm214_od1_ok
  | 2 => exact lm214_od2_ok
  | 3 => exact lm214_od3_ok
  | 4 => exact lm214_od4_ok
  | 5 => exact lm214_od5_ok
  | 6 => exact lm214_od6_ok
  | 7 => exact lm214_od7_ok
  | 8 => exact lm214_od8_ok
  | 9 => exact lm214_od9_ok
  | 10 => exact lm214_od10_ok
  | 11 => exact lm214_od11_ok
  | 12 => exact lm214_od12_ok
  | 13 => exact lm214_od13_ok
  | 14 => exact lm214_od14_ok
  | 15 => exact lm214_od15_ok
  | 16 => exact lm214_od16_ok
  | 17 => exact lm214_od17_ok
  | 18 => exact lm214_od18_ok
  | 19 => exact lm214_od19_ok
  | 20 => exact lm214_od20_ok
  | 21 => exact lm214_od21_ok
  | 22 => exact lm214_od22_ok
  | 23 => exact lm214_od23_ok
  | 24 => exact lm214_od24_ok
  | 25 => exact lm214_od25_ok
  | 26 => exact lm214_od26_ok
  | 27 => exact lm214_od27_ok
  | 28 => exact lm214_od28_ok
  | 29 => exact lm214_od29_ok
  | 30 => exact lm214_od30_ok
  | 31 => exact lm214_od31_ok
  | 32 => exact lm214_od32_ok
  | 33 => exact lm214_od33_ok
  | 34 => exact lm214_od34_ok
  | 35 => exact lm214_od35_ok
  | 36 => exact lm214_od36_ok
  | 37 => exact lm214_od37_ok
  | 38 => exact lm214_od38_ok
  | _ + 39 => simp [lm214_oddSpins] at hℓ

theorem lm214_excluded.{u, v} {ds de : ℝ}
    (hs0 : (1009 : ℝ) / 2000 ≤ ds) (hs1 : ds ≤ (1012 : ℝ) / 2000)
    (he0 : (2280 : ℝ) / 2000 ≤ de) (he1 : de ≤ (2305 : ℝ) / 2000) :
    ¬ isingMixedODE.{u, v} 9 (by decide) ds de :=
  lm214_excluded_of_parts
    lm214_coneE_ok lm214_coneP_ok lm214_coneN_ok
    lm214_even_ok
    lm214_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
