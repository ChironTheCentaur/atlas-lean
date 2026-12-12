/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409abbCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409abbCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409abbEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409abbOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409abbOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409abbOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409abbOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409abbOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409abbOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409abbOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409abbOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409abbOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409abbOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409abbOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409abbOdd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409abbOdd12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409abbOdd13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB409abbOdd14

/-!
# Mixed Odd (Final) for `[0.5177,0.5184]x[1.36625,1.3675]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [32..46]` for `b4_09abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_09abb_od32_0 :
    b4_09abb_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 3, true⟩ = true := by
  decide +kernel
private theorem b4_09abb_od32_1 :
    b4_09abb_odBoxOk 32
      ⟨67, 68, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od32_2 :
    b4_09abb_odBoxOk 32
      ⟨34, 35, 1, 14, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od32_3 :
    b4_09abb_odBoxOk 32
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od32_4 :
    b4_09abb_odBoxOk 32
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od32_5 :
    b4_09abb_odBoxOk 32
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od32_6 :
    b4_09abb_odBoxOk 32
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od32_7 :
    b4_09abb_odBoxOk 32
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od32_8 :
    b4_09abb_odBoxOk 32
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od32_9 :
    b4_09abb_odBoxOk 32
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od32_10 :
    b4_09abb_odBoxOk 32
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od32_11 :
    b4_09abb_odBoxOk 32
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od32_12 :
    b4_09abb_odBoxOk 32
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od32_13 :
    b4_09abb_odBoxOk 32
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09abb_pPos b4_09abb_pNeg b4_09abb_pPosCol b4_09abb_pNegCol
      10354 10368 27325 27350 20000 32
      48 1 33 1 b4_09abb_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od32_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od32_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od32_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od32_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od32_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_09abb_od33_0 :
    b4_09abb_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b4_09abb_od33_1 :
    b4_09abb_odBoxOk 33
      ⟨138, 139, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od33_2 :
    b4_09abb_odBoxOk 33
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od33_3 :
    b4_09abb_odBoxOk 33
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od33_4 :
    b4_09abb_odBoxOk 33
      ⟨143, 147, 4, 13, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od33_5 :
    b4_09abb_odBoxOk 33
      ⟨147, 151, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od33_6 :
    b4_09abb_odBoxOk 33
      ⟨151, 155, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od33_7 :
    b4_09abb_odBoxOk 33
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od33_8 :
    b4_09abb_odBoxOk 33
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od33_9 :
    b4_09abb_odBoxOk 33
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od33_10 :
    b4_09abb_odBoxOk 33
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od33_11 :
    b4_09abb_odBoxOk 33
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od33_12 :
    b4_09abb_odBoxOk 33
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od33_13 :
    b4_09abb_odBoxOk 33
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09abb_pPos b4_09abb_pNeg b4_09abb_pPosCol b4_09abb_pNegCol
      10354 10368 27325 27350 20000 33
      48 1 34 1 b4_09abb_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od33_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od33_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od33_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od33_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od33_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_09abb_od34_0 :
    b4_09abb_odBoxOk 34
      ⟨70, 71, 2, 13, 10, 0, true⟩ = true := by
  decide +kernel
private theorem b4_09abb_od34_1 :
    b4_09abb_odBoxOk 34
      ⟨71, 72, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od34_2 :
    b4_09abb_odBoxOk 34
      ⟨36, 37, 1, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od34_3 :
    b4_09abb_odBoxOk 34
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od34_4 :
    b4_09abb_odBoxOk 34
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od34_5 :
    b4_09abb_odBoxOk 34
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od34_6 :
    b4_09abb_odBoxOk 34
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od34_7 :
    b4_09abb_odBoxOk 34
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od34_8 :
    b4_09abb_odBoxOk 34
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od34_9 :
    b4_09abb_odBoxOk 34
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od34_10 :
    b4_09abb_odBoxOk 34
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od34_11 :
    b4_09abb_odBoxOk 34
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09abb_pPos b4_09abb_pNeg b4_09abb_pPosCol b4_09abb_pNegCol
      10354 10368 27325 27350 20000 34
      48 1 35 1 b4_09abb_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od34_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od34_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od34_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od34_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_09abb_od35_0 :
    b4_09abb_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b4_09abb_od35_1 :
    b4_09abb_odBoxOk 35
      ⟨146, 147, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od35_2 :
    b4_09abb_odBoxOk 35
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od35_3 :
    b4_09abb_odBoxOk 35
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od35_4 :
    b4_09abb_odBoxOk 35
      ⟨151, 155, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od35_5 :
    b4_09abb_odBoxOk 35
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od35_6 :
    b4_09abb_odBoxOk 35
      ⟨159, 163, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od35_7 :
    b4_09abb_odBoxOk 35
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od35_8 :
    b4_09abb_odBoxOk 35
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od35_9 :
    b4_09abb_odBoxOk 35
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od35_10 :
    b4_09abb_odBoxOk 35
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od35_11 :
    b4_09abb_odBoxOk 35
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od35_12 :
    b4_09abb_odBoxOk 35
      ⟨183, 191, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od35_13 :
    b4_09abb_odBoxOk 35
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09abb_pPos b4_09abb_pNeg b4_09abb_pPosCol b4_09abb_pNegCol
      10354 10368 27325 27350 20000 35
      48 1 36 1 b4_09abb_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od35_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od35_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od35_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od35_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_09abb_od36_0 :
    b4_09abb_odBoxOk 36
      ⟨74, 75, 2, 11, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b4_09abb_od36_1 :
    b4_09abb_odBoxOk 36
      ⟨75, 76, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od36_2 :
    b4_09abb_odBoxOk 36
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od36_3 :
    b4_09abb_odBoxOk 36
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od36_4 :
    b4_09abb_odBoxOk 36
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od36_5 :
    b4_09abb_odBoxOk 36
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od36_6 :
    b4_09abb_odBoxOk 36
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od36_7 :
    b4_09abb_odBoxOk 36
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od36_8 :
    b4_09abb_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od36_9 :
    b4_09abb_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09abb_pPos b4_09abb_pNeg b4_09abb_pPosCol b4_09abb_pNegCol
      10354 10368 27325 27350 20000 36
      48 1 37 1 b4_09abb_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od36_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od36_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od36_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_09abb_od37_0 :
    b4_09abb_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b4_09abb_od37_1 :
    b4_09abb_odBoxOk 37
      ⟨154, 155, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od37_2 :
    b4_09abb_odBoxOk 37
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od37_3 :
    b4_09abb_odBoxOk 37
      ⟨157, 161, 4, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od37_4 :
    b4_09abb_odBoxOk 37
      ⟨161, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od37_5 :
    b4_09abb_odBoxOk 37
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od37_6 :
    b4_09abb_odBoxOk 37
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od37_7 :
    b4_09abb_odBoxOk 37
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od37_8 :
    b4_09abb_odBoxOk 37
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od37_9 :
    b4_09abb_odBoxOk 37
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od37_10 :
    b4_09abb_odBoxOk 37
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09abb_pPos b4_09abb_pNeg b4_09abb_pPosCol b4_09abb_pNegCol
      10354 10368 27325 27350 20000 37
      48 1 38 1 b4_09abb_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od37_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_09abb_od38_0 :
    b4_09abb_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b4_09abb_od38_1 :
    b4_09abb_odBoxOk 38
      ⟨79, 80, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od38_2 :
    b4_09abb_odBoxOk 38
      ⟨40, 41, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od38_3 :
    b4_09abb_odBoxOk 38
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od38_4 :
    b4_09abb_odBoxOk 38
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od38_5 :
    b4_09abb_odBoxOk 38
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od38_6 :
    b4_09abb_odBoxOk 38
      ⟨44, 46, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od38_7 :
    b4_09abb_odBoxOk 38
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09abb_pPos b4_09abb_pNeg b4_09abb_pPosCol b4_09abb_pNegCol
      10354 10368 27325 27350 20000 38
      48 1 39 1 b4_09abb_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od38_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od38_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_09abb_od39_0 :
    b4_09abb_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b4_09abb_od39_1 :
    b4_09abb_odBoxOk 39
      ⟨162, 163, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od39_2 :
    b4_09abb_odBoxOk 39
      ⟨163, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od39_3 :
    b4_09abb_odBoxOk 39
      ⟨165, 169, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od39_4 :
    b4_09abb_odBoxOk 39
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od39_5 :
    b4_09abb_odBoxOk 39
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od39_6 :
    b4_09abb_odBoxOk 39
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od39_7 :
    b4_09abb_odBoxOk 39
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od39_8 :
    b4_09abb_odBoxOk 39
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od39_9 :
    b4_09abb_odBoxOk 39
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09abb_pPos b4_09abb_pNeg b4_09abb_pPosCol b4_09abb_pNegCol
      10354 10368 27325 27350 20000 39
      48 1 40 1 b4_09abb_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od39_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od39_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_09abb_od40_0 :
    b4_09abb_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b4_09abb_od40_1 :
    b4_09abb_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od40_2 :
    b4_09abb_odBoxOk 40
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od40_3 :
    b4_09abb_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od40_4 :
    b4_09abb_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od40_5 :
    b4_09abb_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od40_6 :
    b4_09abb_odBoxOk 40
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09abb_pPos b4_09abb_pNeg b4_09abb_pPosCol b4_09abb_pNegCol
      10354 10368 27325 27350 20000 40
      48 1 41 1 b4_09abb_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od40_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od40_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_09abb_od41_0 :
    b4_09abb_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem b4_09abb_od41_1 :
    b4_09abb_odBoxOk 41
      ⟨170, 171, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od41_2 :
    b4_09abb_odBoxOk 41
      ⟨171, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od41_3 :
    b4_09abb_odBoxOk 41
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od41_4 :
    b4_09abb_odBoxOk 41
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od41_5 :
    b4_09abb_odBoxOk 41
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od41_6 :
    b4_09abb_odBoxOk 41
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od41_7 :
    b4_09abb_odBoxOk 41
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09abb_pPos b4_09abb_pNeg b4_09abb_pPosCol b4_09abb_pNegCol
      10354 10368 27325 27350 20000 41
      48 1 42 1 b4_09abb_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od41_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od41_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_09abb_od42_0 :
    b4_09abb_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem b4_09abb_od42_1 :
    b4_09abb_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od42_2 :
    b4_09abb_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od42_3 :
    b4_09abb_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od42_4 :
    b4_09abb_odBoxOk 42
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od42_5 :
    b4_09abb_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09abb_pPos b4_09abb_pNeg b4_09abb_pPosCol b4_09abb_pNegCol
      10354 10368 27325 27350 20000 42
      48 1 43 1 b4_09abb_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od42_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od42_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_09abb_od43_0 :
    b4_09abb_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem b4_09abb_od43_1 :
    b4_09abb_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od43_2 :
    b4_09abb_odBoxOk 43
      ⟨90, 91, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od43_3 :
    b4_09abb_odBoxOk 43
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od43_4 :
    b4_09abb_odBoxOk 43
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od43_5 :
    b4_09abb_odBoxOk 43
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09abb_pPos b4_09abb_pNeg b4_09abb_pPosCol b4_09abb_pNegCol
      10354 10368 27325 27350 20000 43
      48 1 44 1 b4_09abb_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od43_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od43_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_09abb_od44_0 :
    b4_09abb_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem b4_09abb_od44_1 :
    b4_09abb_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od44_2 :
    b4_09abb_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od44_3 :
    b4_09abb_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09abb_pPos b4_09abb_pNeg b4_09abb_pPosCol b4_09abb_pNegCol
      10354 10368 27325 27350 20000 44
      48 1 45 1 b4_09abb_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_09abb_od45_0 :
    b4_09abb_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b4_09abb_od45_1 :
    b4_09abb_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od45_2 :
    b4_09abb_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09abb_pPos b4_09abb_pNeg b4_09abb_pPosCol b4_09abb_pNegCol
      10354 10368 27325 27350 20000 45
      48 1 46 1 b4_09abb_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_09abb_od46_0 :
    b4_09abb_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem b4_09abb_od46_1 :
    b4_09abb_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem b4_09abb_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_09abb_pPos b4_09abb_pNeg b4_09abb_pPosCol b4_09abb_pNegCol
      10354 10368 27325 27350 20000 46
      48 1 47 1 b4_09abb_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_09abb_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b4_09abb_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      b4_09abb_pPos b4_09abb_pNeg b4_09abb_pPosCol b4_09abb_pNegCol
      10354 10368 27325 27350 20000
      48 1 b4_09abb_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact b4_09abb_od0_ok
  | 1 => exact b4_09abb_od1_ok
  | 2 => exact b4_09abb_od2_ok
  | 3 => exact b4_09abb_od3_ok
  | 4 => exact b4_09abb_od4_ok
  | 5 => exact b4_09abb_od5_ok
  | 6 => exact b4_09abb_od6_ok
  | 7 => exact b4_09abb_od7_ok
  | 8 => exact b4_09abb_od8_ok
  | 9 => exact b4_09abb_od9_ok
  | 10 => exact b4_09abb_od10_ok
  | 11 => exact b4_09abb_od11_ok
  | 12 => exact b4_09abb_od12_ok
  | 13 => exact b4_09abb_od13_ok
  | 14 => exact b4_09abb_od14_ok
  | 15 => exact b4_09abb_od15_ok
  | 16 => exact b4_09abb_od16_ok
  | 17 => exact b4_09abb_od17_ok
  | 18 => exact b4_09abb_od18_ok
  | 19 => exact b4_09abb_od19_ok
  | 20 => exact b4_09abb_od20_ok
  | 21 => exact b4_09abb_od21_ok
  | 22 => exact b4_09abb_od22_ok
  | 23 => exact b4_09abb_od23_ok
  | 24 => exact b4_09abb_od24_ok
  | 25 => exact b4_09abb_od25_ok
  | 26 => exact b4_09abb_od26_ok
  | 27 => exact b4_09abb_od27_ok
  | 28 => exact b4_09abb_od28_ok
  | 29 => exact b4_09abb_od29_ok
  | 30 => exact b4_09abb_od30_ok
  | 31 => exact b4_09abb_od31_ok
  | 32 => exact b4_09abb_od32_ok
  | 33 => exact b4_09abb_od33_ok
  | 34 => exact b4_09abb_od34_ok
  | 35 => exact b4_09abb_od35_ok
  | 36 => exact b4_09abb_od36_ok
  | 37 => exact b4_09abb_od37_ok
  | 38 => exact b4_09abb_od38_ok
  | 39 => exact b4_09abb_od39_ok
  | 40 => exact b4_09abb_od40_ok
  | 41 => exact b4_09abb_od41_ok
  | 42 => exact b4_09abb_od42_ok
  | 43 => exact b4_09abb_od43_ok
  | 44 => exact b4_09abb_od44_ok
  | 45 => exact b4_09abb_od45_ok
  | 46 => exact b4_09abb_od46_ok
  | _ + 47 => simp [b4_09abb_oddSpins] at hℓ

theorem b4_09abb_excluded.{u, v} {ds de : ℝ}
    (hs0 : (10354 : ℝ) / 20000 ≤ ds) (hs1 : ds ≤ (10368 : ℝ) / 20000)
    (he0 : (27325 : ℝ) / 20000 ≤ de) (he1 : de ≤ (27350 : ℝ) / 20000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  b4_09abb_excluded_of_parts
    b4_09abb_coneE_ok b4_09abb_coneP_ok b4_09abb_coneN_ok
    b4_09abb_even_ok
    b4_09abb_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
