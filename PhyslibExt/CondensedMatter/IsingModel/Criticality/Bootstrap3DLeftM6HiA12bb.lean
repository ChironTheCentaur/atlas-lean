/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12bbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12bbCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12bbIso
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12bbEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12bbOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM6HiA12bbOdd1

/-!
# Mixed Odd Continuum (Final) for `[0.5145, 0.5170] x [1.0375, 1.0500]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [28..38]` for `lm6HiA12bb` (`Λ = 7`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem lm6HiA12bb_od28_0 :
    lm6HiA12bb_odBoxOk 28 ⟨58, 59, 2, 11, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od28_1 :
    lm6HiA12bb_odBoxOk 28 ⟨59, 60, 2, 11, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od28_2 :
    lm6HiA12bb_odBoxOk 28 ⟨30, 31, 1, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od28_3 :
    lm6HiA12bb_odBoxOk 28 ⟨31, 32, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od28_4 :
    lm6HiA12bb_odBoxOk 28 ⟨32, 34, 1, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od28_5 :
    lm6HiA12bb_odBoxOk 28 ⟨34, 36, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od28_6 :
    lm6HiA12bb_odBoxOk 28 ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od28_7 :
    lm6HiA12bb_odBoxOk 28 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od28_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 28
      40 1 29 1 lm6HiA12bb_od28_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od28_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od28_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od28_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od28_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od28_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od28_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od28_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od28_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od29_0 :
    lm6HiA12bb_odBoxOk 29 ⟨60, 61, 2, 10, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od29_1 :
    lm6HiA12bb_odBoxOk 29 ⟨61, 62, 2, 10, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od29_2 :
    lm6HiA12bb_odBoxOk 29 ⟨31, 32, 1, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od29_3 :
    lm6HiA12bb_odBoxOk 29 ⟨32, 33, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od29_4 :
    lm6HiA12bb_odBoxOk 29 ⟨33, 35, 1, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od29_5 :
    lm6HiA12bb_odBoxOk 29 ⟨35, 37, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od29_6 :
    lm6HiA12bb_odBoxOk 29 ⟨37, 40, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od29_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 29
      40 1 30 1 lm6HiA12bb_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od29_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od30_0 :
    lm6HiA12bb_odBoxOk 30 ⟨62, 63, 2, 9, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od30_1 :
    lm6HiA12bb_odBoxOk 30 ⟨63, 64, 2, 9, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od30_2 :
    lm6HiA12bb_odBoxOk 30 ⟨32, 33, 1, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od30_3 :
    lm6HiA12bb_odBoxOk 30 ⟨33, 34, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od30_4 :
    lm6HiA12bb_odBoxOk 30 ⟨34, 36, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od30_5 :
    lm6HiA12bb_odBoxOk 30 ⟨36, 38, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od30_6 :
    lm6HiA12bb_odBoxOk 30 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od30_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 30
      40 1 31 1 lm6HiA12bb_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od30_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od31_0 :
    lm6HiA12bb_odBoxOk 31 ⟨64, 65, 2, 8, 7, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od31_1 :
    lm6HiA12bb_odBoxOk 31 ⟨65, 66, 2, 8, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od31_2 :
    lm6HiA12bb_odBoxOk 31 ⟨33, 34, 1, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od31_3 :
    lm6HiA12bb_odBoxOk 31 ⟨34, 35, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od31_4 :
    lm6HiA12bb_odBoxOk 31 ⟨35, 37, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od31_5 :
    lm6HiA12bb_odBoxOk 31 ⟨74, 77, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od31_6 :
    lm6HiA12bb_odBoxOk 31 ⟨77, 80, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od31_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 31
      40 1 32 1 lm6HiA12bb_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od31_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od32_0 :
    lm6HiA12bb_odBoxOk 32 ⟨66, 67, 2, 7, 6, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od32_1 :
    lm6HiA12bb_odBoxOk 32 ⟨67, 68, 2, 7, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od32_2 :
    lm6HiA12bb_odBoxOk 32 ⟨34, 35, 1, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od32_3 :
    lm6HiA12bb_odBoxOk 32 ⟨35, 36, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od32_4 :
    lm6HiA12bb_odBoxOk 32 ⟨36, 38, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od32_5 :
    lm6HiA12bb_odBoxOk 32 ⟨38, 40, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od32_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 32
      40 1 33 1 lm6HiA12bb_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od32_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od33_0 :
    lm6HiA12bb_odBoxOk 33 ⟨68, 69, 2, 6, 6, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od33_1 :
    lm6HiA12bb_odBoxOk 33 ⟨69, 70, 2, 6, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od33_2 :
    lm6HiA12bb_odBoxOk 33 ⟨35, 36, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od33_3 :
    lm6HiA12bb_odBoxOk 33 ⟨36, 37, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od33_4 :
    lm6HiA12bb_odBoxOk 33 ⟨37, 39, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od33_5 :
    lm6HiA12bb_odBoxOk 33 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od33_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 33
      40 1 34 1 lm6HiA12bb_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od33_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od34_0 :
    lm6HiA12bb_odBoxOk 34 ⟨70, 71, 2, 5, 5, 3, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od34_1 :
    lm6HiA12bb_odBoxOk 34 ⟨71, 72, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od34_2 :
    lm6HiA12bb_odBoxOk 34 ⟨36, 37, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od34_3 :
    lm6HiA12bb_odBoxOk 34 ⟨37, 39, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od34_4 :
    lm6HiA12bb_odBoxOk 34 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od34_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 34
      40 1 35 1 lm6HiA12bb_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od34_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od35_0 :
    lm6HiA12bb_odBoxOk 35 ⟨72, 73, 2, 4, 4, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od35_1 :
    lm6HiA12bb_odBoxOk 35 ⟨73, 74, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od35_2 :
    lm6HiA12bb_odBoxOk 35 ⟨37, 38, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od35_3 :
    lm6HiA12bb_odBoxOk 35 ⟨38, 40, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od35_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 35
      40 1 36 1 lm6HiA12bb_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od35_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od36_0 :
    lm6HiA12bb_odBoxOk 36 ⟨74, 75, 2, 3, 3, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od36_1 :
    lm6HiA12bb_odBoxOk 36 ⟨75, 76, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od36_2 :
    lm6HiA12bb_odBoxOk 36 ⟨38, 39, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od36_3 :
    lm6HiA12bb_odBoxOk 36 ⟨39, 40, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od36_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 36
      40 1 37 1 lm6HiA12bb_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od36_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od37_0 :
    lm6HiA12bb_odBoxOk 37 ⟨76, 77, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od37_1 :
    lm6HiA12bb_odBoxOk 37 ⟨77, 78, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od37_2 :
    lm6HiA12bb_odBoxOk 37 ⟨39, 40, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od37_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 37
      40 1 38 1 lm6HiA12bb_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od37_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_od38_0 :
    lm6HiA12bb_odBoxOk 38 ⟨78, 79, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od38_1 :
    lm6HiA12bb_odBoxOk 38 ⟨79, 80, 2, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem lm6HiA12bb_od38_ok :
    checkOddSpinBoxesFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000 38
      40 1 39 1 lm6HiA12bb_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) lm6HiA12bb_od38_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem lm6HiA12bb_odd_ok :
    checkOddContinuumFast s20_scale 7 s20_sqrt2I
      lm6HiA12bb_pPos lm6HiA12bb_pNeg
      lm6HiA12bb_pPosCol lm6HiA12bb_pNegCol 1029 1034 2075 2100 2000
      40 1 lm6HiA12bb_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact lm6HiA12bb_od0_ok
  | 1 => exact lm6HiA12bb_od1_ok
  | 2 => exact lm6HiA12bb_od2_ok
  | 3 => exact lm6HiA12bb_od3_ok
  | 4 => exact lm6HiA12bb_od4_ok
  | 5 => exact lm6HiA12bb_od5_ok
  | 6 => exact lm6HiA12bb_od6_ok
  | 7 => exact lm6HiA12bb_od7_ok
  | 8 => exact lm6HiA12bb_od8_ok
  | 9 => exact lm6HiA12bb_od9_ok
  | 10 => exact lm6HiA12bb_od10_ok
  | 11 => exact lm6HiA12bb_od11_ok
  | 12 => exact lm6HiA12bb_od12_ok
  | 13 => exact lm6HiA12bb_od13_ok
  | 14 => exact lm6HiA12bb_od14_ok
  | 15 => exact lm6HiA12bb_od15_ok
  | 16 => exact lm6HiA12bb_od16_ok
  | 17 => exact lm6HiA12bb_od17_ok
  | 18 => exact lm6HiA12bb_od18_ok
  | 19 => exact lm6HiA12bb_od19_ok
  | 20 => exact lm6HiA12bb_od20_ok
  | 21 => exact lm6HiA12bb_od21_ok
  | 22 => exact lm6HiA12bb_od22_ok
  | 23 => exact lm6HiA12bb_od23_ok
  | 24 => exact lm6HiA12bb_od24_ok
  | 25 => exact lm6HiA12bb_od25_ok
  | 26 => exact lm6HiA12bb_od26_ok
  | 27 => exact lm6HiA12bb_od27_ok
  | 28 => exact lm6HiA12bb_od28_ok
  | 29 => exact lm6HiA12bb_od29_ok
  | 30 => exact lm6HiA12bb_od30_ok
  | 31 => exact lm6HiA12bb_od31_ok
  | 32 => exact lm6HiA12bb_od32_ok
  | 33 => exact lm6HiA12bb_od33_ok
  | 34 => exact lm6HiA12bb_od34_ok
  | 35 => exact lm6HiA12bb_od35_ok
  | 36 => exact lm6HiA12bb_od36_ok
  | 37 => exact lm6HiA12bb_od37_ok
  | 38 => exact lm6HiA12bb_od38_ok
  | _ + 39 => simp [lm6HiA12bb_oddSpins] at hℓ

theorem lm6HiA12bb_excluded.{u, v} {ds de : ℝ}
    (hs0 : (1029 : ℝ) / 2000 ≤ ds) (hs1 : ds ≤ (1034 : ℝ) / 2000)
    (he0 : (2075 : ℝ) / 2000 ≤ de) (he1 : de ≤ (2100 : ℝ) / 2000) :
    ¬ isingMixedODE.{u, v} 7 (by decide) ds de :=
  lm6HiA12bb_excluded_of_parts
    lm6HiA12bb_coneE_ok lm6HiA12bb_coneP_ok lm6HiA12bb_coneN_ok
    lm6HiA12bb_iso_ok
    lm6HiA12bb_even_ok
    lm6HiA12bb_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
