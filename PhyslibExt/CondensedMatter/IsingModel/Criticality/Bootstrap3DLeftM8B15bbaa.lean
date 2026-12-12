/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbaaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbaaCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbaaEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbaaOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbaaOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbaaOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbaaOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbaaOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbaaOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbaaOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbaaOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbaaOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbaaOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbaaOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbaaOdd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbaaOdd12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbaaOdd13

/-!
# Mixed Odd (Final) for `[0.515,0.5155]x[1.35875,1.359375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [32..46]` for `m8b_15bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_15bbaa_od32_0 :
    m8b_15bbaa_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od32_1 :
    m8b_15bbaa_odBoxOk 32
      ⟨67, 68, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od32_2 :
    m8b_15bbaa_odBoxOk 32
      ⟨68, 69, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od32_3 :
    m8b_15bbaa_odBoxOk 32
      ⟨69, 71, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od32_4 :
    m8b_15bbaa_odBoxOk 32
      ⟨71, 73, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od32_5 :
    m8b_15bbaa_odBoxOk 32
      ⟨73, 75, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od32_6 :
    m8b_15bbaa_odBoxOk 32
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od32_7 :
    m8b_15bbaa_odBoxOk 32
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od32_8 :
    m8b_15bbaa_odBoxOk 32
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od32_9 :
    m8b_15bbaa_odBoxOk 32
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od32_10 :
    m8b_15bbaa_odBoxOk 32
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od32_11 :
    m8b_15bbaa_odBoxOk 32
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od32_12 :
    m8b_15bbaa_odBoxOk 32
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od32_13 :
    m8b_15bbaa_odBoxOk 32
      ⟨89, 93, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od32_14 :
    m8b_15bbaa_odBoxOk 32
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaa_pPos m8b_15bbaa_pNeg m8b_15bbaa_pPosCol m8b_15bbaa_pNegCol
      4120 4124 10870 10875 8000 32
      48 1 33 1 m8b_15bbaa_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od32_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od32_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od32_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od32_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od32_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od32_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbaa_od33_0 :
    m8b_15bbaa_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od33_1 :
    m8b_15bbaa_odBoxOk 33
      ⟨138, 139, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od33_2 :
    m8b_15bbaa_odBoxOk 33
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od33_3 :
    m8b_15bbaa_odBoxOk 33
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od33_4 :
    m8b_15bbaa_odBoxOk 33
      ⟨143, 147, 4, 13, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od33_5 :
    m8b_15bbaa_odBoxOk 33
      ⟨147, 151, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od33_6 :
    m8b_15bbaa_odBoxOk 33
      ⟨151, 155, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od33_7 :
    m8b_15bbaa_odBoxOk 33
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od33_8 :
    m8b_15bbaa_odBoxOk 33
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od33_9 :
    m8b_15bbaa_odBoxOk 33
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od33_10 :
    m8b_15bbaa_odBoxOk 33
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od33_11 :
    m8b_15bbaa_odBoxOk 33
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od33_12 :
    m8b_15bbaa_odBoxOk 33
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od33_13 :
    m8b_15bbaa_odBoxOk 33
      ⟨179, 187, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od33_14 :
    m8b_15bbaa_odBoxOk 33
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaa_pPos m8b_15bbaa_pNeg m8b_15bbaa_pPosCol m8b_15bbaa_pNegCol
      4120 4124 10870 10875 8000 33
      48 1 34 1 m8b_15bbaa_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od33_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od33_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od33_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od33_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od33_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od33_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbaa_od34_0 :
    m8b_15bbaa_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od34_1 :
    m8b_15bbaa_odBoxOk 34
      ⟨71, 72, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od34_2 :
    m8b_15bbaa_odBoxOk 34
      ⟨36, 37, 1, 12, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od34_3 :
    m8b_15bbaa_odBoxOk 34
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od34_4 :
    m8b_15bbaa_odBoxOk 34
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od34_5 :
    m8b_15bbaa_odBoxOk 34
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od34_6 :
    m8b_15bbaa_odBoxOk 34
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od34_7 :
    m8b_15bbaa_odBoxOk 34
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od34_8 :
    m8b_15bbaa_odBoxOk 34
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od34_9 :
    m8b_15bbaa_odBoxOk 34
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od34_10 :
    m8b_15bbaa_odBoxOk 34
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od34_11 :
    m8b_15bbaa_odBoxOk 34
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaa_pPos m8b_15bbaa_pNeg m8b_15bbaa_pPosCol m8b_15bbaa_pNegCol
      4120 4124 10870 10875 8000 34
      48 1 35 1 m8b_15bbaa_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od34_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od34_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od34_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od34_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbaa_od35_0 :
    m8b_15bbaa_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od35_1 :
    m8b_15bbaa_odBoxOk 35
      ⟨146, 147, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od35_2 :
    m8b_15bbaa_odBoxOk 35
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od35_3 :
    m8b_15bbaa_odBoxOk 35
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od35_4 :
    m8b_15bbaa_odBoxOk 35
      ⟨151, 155, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od35_5 :
    m8b_15bbaa_odBoxOk 35
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od35_6 :
    m8b_15bbaa_odBoxOk 35
      ⟨159, 163, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od35_7 :
    m8b_15bbaa_odBoxOk 35
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od35_8 :
    m8b_15bbaa_odBoxOk 35
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od35_9 :
    m8b_15bbaa_odBoxOk 35
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od35_10 :
    m8b_15bbaa_odBoxOk 35
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od35_11 :
    m8b_15bbaa_odBoxOk 35
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od35_12 :
    m8b_15bbaa_odBoxOk 35
      ⟨183, 191, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od35_13 :
    m8b_15bbaa_odBoxOk 35
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaa_pPos m8b_15bbaa_pNeg m8b_15bbaa_pPosCol m8b_15bbaa_pNegCol
      4120 4124 10870 10875 8000 35
      48 1 36 1 m8b_15bbaa_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od35_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od35_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od35_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od35_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbaa_od36_0 :
    m8b_15bbaa_odBoxOk 36
      ⟨74, 75, 2, 11, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od36_1 :
    m8b_15bbaa_odBoxOk 36
      ⟨75, 76, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od36_2 :
    m8b_15bbaa_odBoxOk 36
      ⟨38, 39, 1, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od36_3 :
    m8b_15bbaa_odBoxOk 36
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od36_4 :
    m8b_15bbaa_odBoxOk 36
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od36_5 :
    m8b_15bbaa_odBoxOk 36
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od36_6 :
    m8b_15bbaa_odBoxOk 36
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od36_7 :
    m8b_15bbaa_odBoxOk 36
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od36_8 :
    m8b_15bbaa_odBoxOk 36
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od36_9 :
    m8b_15bbaa_odBoxOk 36
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od36_10 :
    m8b_15bbaa_odBoxOk 36
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaa_pPos m8b_15bbaa_pNeg m8b_15bbaa_pPosCol m8b_15bbaa_pNegCol
      4120 4124 10870 10875 8000 36
      48 1 37 1 m8b_15bbaa_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od36_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od36_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od36_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od36_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbaa_od37_0 :
    m8b_15bbaa_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od37_1 :
    m8b_15bbaa_odBoxOk 37
      ⟨154, 155, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od37_2 :
    m8b_15bbaa_odBoxOk 37
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od37_3 :
    m8b_15bbaa_odBoxOk 37
      ⟨157, 159, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od37_4 :
    m8b_15bbaa_odBoxOk 37
      ⟨159, 163, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od37_5 :
    m8b_15bbaa_odBoxOk 37
      ⟨163, 167, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od37_6 :
    m8b_15bbaa_odBoxOk 37
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od37_7 :
    m8b_15bbaa_odBoxOk 37
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od37_8 :
    m8b_15bbaa_odBoxOk 37
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od37_9 :
    m8b_15bbaa_odBoxOk 37
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od37_10 :
    m8b_15bbaa_odBoxOk 37
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od37_11 :
    m8b_15bbaa_odBoxOk 37
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaa_pPos m8b_15bbaa_pNeg m8b_15bbaa_pPosCol m8b_15bbaa_pNegCol
      4120 4124 10870 10875 8000 37
      48 1 38 1 m8b_15bbaa_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od37_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od37_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbaa_od38_0 :
    m8b_15bbaa_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od38_1 :
    m8b_15bbaa_odBoxOk 38
      ⟨79, 80, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od38_2 :
    m8b_15bbaa_odBoxOk 38
      ⟨40, 41, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od38_3 :
    m8b_15bbaa_odBoxOk 38
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od38_4 :
    m8b_15bbaa_odBoxOk 38
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od38_5 :
    m8b_15bbaa_odBoxOk 38
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od38_6 :
    m8b_15bbaa_odBoxOk 38
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od38_7 :
    m8b_15bbaa_odBoxOk 38
      ⟨45, 47, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od38_8 :
    m8b_15bbaa_odBoxOk 38
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaa_pPos m8b_15bbaa_pNeg m8b_15bbaa_pPosCol m8b_15bbaa_pNegCol
      4120 4124 10870 10875 8000 38
      48 1 39 1 m8b_15bbaa_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od38_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od38_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od38_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbaa_od39_0 :
    m8b_15bbaa_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od39_1 :
    m8b_15bbaa_odBoxOk 39
      ⟨162, 163, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od39_2 :
    m8b_15bbaa_odBoxOk 39
      ⟨163, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od39_3 :
    m8b_15bbaa_odBoxOk 39
      ⟨165, 169, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od39_4 :
    m8b_15bbaa_odBoxOk 39
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od39_5 :
    m8b_15bbaa_odBoxOk 39
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od39_6 :
    m8b_15bbaa_odBoxOk 39
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od39_7 :
    m8b_15bbaa_odBoxOk 39
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od39_8 :
    m8b_15bbaa_odBoxOk 39
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od39_9 :
    m8b_15bbaa_odBoxOk 39
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaa_pPos m8b_15bbaa_pNeg m8b_15bbaa_pPosCol m8b_15bbaa_pNegCol
      4120 4124 10870 10875 8000 39
      48 1 40 1 m8b_15bbaa_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od39_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od39_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbaa_od40_0 :
    m8b_15bbaa_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od40_1 :
    m8b_15bbaa_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od40_2 :
    m8b_15bbaa_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od40_3 :
    m8b_15bbaa_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od40_4 :
    m8b_15bbaa_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od40_5 :
    m8b_15bbaa_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od40_6 :
    m8b_15bbaa_odBoxOk 40
      ⟨46, 48, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaa_pPos m8b_15bbaa_pNeg m8b_15bbaa_pPosCol m8b_15bbaa_pNegCol
      4120 4124 10870 10875 8000 40
      48 1 41 1 m8b_15bbaa_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od40_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od40_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbaa_od41_0 :
    m8b_15bbaa_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od41_1 :
    m8b_15bbaa_odBoxOk 41
      ⟨170, 171, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od41_2 :
    m8b_15bbaa_odBoxOk 41
      ⟨171, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od41_3 :
    m8b_15bbaa_odBoxOk 41
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od41_4 :
    m8b_15bbaa_odBoxOk 41
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od41_5 :
    m8b_15bbaa_odBoxOk 41
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od41_6 :
    m8b_15bbaa_odBoxOk 41
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od41_7 :
    m8b_15bbaa_odBoxOk 41
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaa_pPos m8b_15bbaa_pNeg m8b_15bbaa_pPosCol m8b_15bbaa_pNegCol
      4120 4124 10870 10875 8000 41
      48 1 42 1 m8b_15bbaa_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od41_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od41_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbaa_od42_0 :
    m8b_15bbaa_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od42_1 :
    m8b_15bbaa_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od42_2 :
    m8b_15bbaa_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od42_3 :
    m8b_15bbaa_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od42_4 :
    m8b_15bbaa_odBoxOk 42
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od42_5 :
    m8b_15bbaa_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaa_pPos m8b_15bbaa_pNeg m8b_15bbaa_pPosCol m8b_15bbaa_pNegCol
      4120 4124 10870 10875 8000 42
      48 1 43 1 m8b_15bbaa_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od42_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od42_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbaa_od43_0 :
    m8b_15bbaa_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od43_1 :
    m8b_15bbaa_odBoxOk 43
      ⟨178, 179, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od43_2 :
    m8b_15bbaa_odBoxOk 43
      ⟨179, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od43_3 :
    m8b_15bbaa_odBoxOk 43
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od43_4 :
    m8b_15bbaa_odBoxOk 43
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od43_5 :
    m8b_15bbaa_odBoxOk 43
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaa_pPos m8b_15bbaa_pNeg m8b_15bbaa_pPosCol m8b_15bbaa_pNegCol
      4120 4124 10870 10875 8000 43
      48 1 44 1 m8b_15bbaa_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od43_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od43_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbaa_od44_0 :
    m8b_15bbaa_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od44_1 :
    m8b_15bbaa_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od44_2 :
    m8b_15bbaa_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od44_3 :
    m8b_15bbaa_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaa_pPos m8b_15bbaa_pNeg m8b_15bbaa_pPosCol m8b_15bbaa_pNegCol
      4120 4124 10870 10875 8000 44
      48 1 45 1 m8b_15bbaa_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbaa_od45_0 :
    m8b_15bbaa_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od45_1 :
    m8b_15bbaa_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od45_2 :
    m8b_15bbaa_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaa_pPos m8b_15bbaa_pNeg m8b_15bbaa_pPosCol m8b_15bbaa_pNegCol
      4120 4124 10870 10875 8000 45
      48 1 46 1 m8b_15bbaa_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbaa_od46_0 :
    m8b_15bbaa_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od46_1 :
    m8b_15bbaa_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaa_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaa_pPos m8b_15bbaa_pNeg m8b_15bbaa_pPosCol m8b_15bbaa_pNegCol
      4120 4124 10870 10875 8000 46
      48 1 47 1 m8b_15bbaa_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaa_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m8b_15bbaa_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      m8b_15bbaa_pPos m8b_15bbaa_pNeg m8b_15bbaa_pPosCol m8b_15bbaa_pNegCol
      4120 4124 10870 10875 8000
      48 1 m8b_15bbaa_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m8b_15bbaa_od0_ok
  | 1 => exact m8b_15bbaa_od1_ok
  | 2 => exact m8b_15bbaa_od2_ok
  | 3 => exact m8b_15bbaa_od3_ok
  | 4 => exact m8b_15bbaa_od4_ok
  | 5 => exact m8b_15bbaa_od5_ok
  | 6 => exact m8b_15bbaa_od6_ok
  | 7 => exact m8b_15bbaa_od7_ok
  | 8 => exact m8b_15bbaa_od8_ok
  | 9 => exact m8b_15bbaa_od9_ok
  | 10 => exact m8b_15bbaa_od10_ok
  | 11 => exact m8b_15bbaa_od11_ok
  | 12 => exact m8b_15bbaa_od12_ok
  | 13 => exact m8b_15bbaa_od13_ok
  | 14 => exact m8b_15bbaa_od14_ok
  | 15 => exact m8b_15bbaa_od15_ok
  | 16 => exact m8b_15bbaa_od16_ok
  | 17 => exact m8b_15bbaa_od17_ok
  | 18 => exact m8b_15bbaa_od18_ok
  | 19 => exact m8b_15bbaa_od19_ok
  | 20 => exact m8b_15bbaa_od20_ok
  | 21 => exact m8b_15bbaa_od21_ok
  | 22 => exact m8b_15bbaa_od22_ok
  | 23 => exact m8b_15bbaa_od23_ok
  | 24 => exact m8b_15bbaa_od24_ok
  | 25 => exact m8b_15bbaa_od25_ok
  | 26 => exact m8b_15bbaa_od26_ok
  | 27 => exact m8b_15bbaa_od27_ok
  | 28 => exact m8b_15bbaa_od28_ok
  | 29 => exact m8b_15bbaa_od29_ok
  | 30 => exact m8b_15bbaa_od30_ok
  | 31 => exact m8b_15bbaa_od31_ok
  | 32 => exact m8b_15bbaa_od32_ok
  | 33 => exact m8b_15bbaa_od33_ok
  | 34 => exact m8b_15bbaa_od34_ok
  | 35 => exact m8b_15bbaa_od35_ok
  | 36 => exact m8b_15bbaa_od36_ok
  | 37 => exact m8b_15bbaa_od37_ok
  | 38 => exact m8b_15bbaa_od38_ok
  | 39 => exact m8b_15bbaa_od39_ok
  | 40 => exact m8b_15bbaa_od40_ok
  | 41 => exact m8b_15bbaa_od41_ok
  | 42 => exact m8b_15bbaa_od42_ok
  | 43 => exact m8b_15bbaa_od43_ok
  | 44 => exact m8b_15bbaa_od44_ok
  | 45 => exact m8b_15bbaa_od45_ok
  | 46 => exact m8b_15bbaa_od46_ok
  | _ + 47 => simp [m8b_15bbaa_oddSpins] at hℓ

theorem m8b_15bbaa_excluded.{u, v} {ds de : ℝ}
    (hs0 : (4120 : ℝ) / 8000 ≤ ds) (hs1 : ds ≤ (4124 : ℝ) / 8000)
    (he0 : (10870 : ℝ) / 8000 ≤ de) (he1 : de ≤ (10875 : ℝ) / 8000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m8b_15bbaa_excluded_of_parts
    m8b_15bbaa_coneE_ok m8b_15bbaa_coneP_ok m8b_15bbaa_coneN_ok
    m8b_15bbaa_even_ok
    m8b_15bbaa_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
