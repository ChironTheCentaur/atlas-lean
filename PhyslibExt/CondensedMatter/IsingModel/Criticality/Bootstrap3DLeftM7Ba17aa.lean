/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17aaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17aaCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17aaEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17aaOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17aaOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17aaOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17aaOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17aaOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17aaOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17aaOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17aaOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17aaOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17aaOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17aaOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17aaOdd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17aaOdd12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17aaOdd13
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17aaOdd14

/-!
# Mixed Odd (Final) for `[0.5135,0.51425]x[1.33,1.3325]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [29..46]` for `m7ba_17aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_17aa_od29_0 :
    m7ba_17aa_odBoxOk 29
      ⟨60, 61, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od29_1 :
    m7ba_17aa_odBoxOk 29
      ⟨61, 62, 2, 18, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od29_2 :
    m7ba_17aa_odBoxOk 29
      ⟨62, 63, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od29_3 :
    m7ba_17aa_odBoxOk 29
      ⟨63, 64, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od29_4 :
    m7ba_17aa_odBoxOk 29
      ⟨64, 65, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od29_5 :
    m7ba_17aa_odBoxOk 29
      ⟨65, 66, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od29_6 :
    m7ba_17aa_odBoxOk 29
      ⟨66, 67, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od29_7 :
    m7ba_17aa_odBoxOk 29
      ⟨67, 68, 2, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od29_8 :
    m7ba_17aa_odBoxOk 29
      ⟨68, 69, 2, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od29_9 :
    m7ba_17aa_odBoxOk 29
      ⟨69, 70, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od29_10 :
    m7ba_17aa_odBoxOk 29
      ⟨70, 71, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od29_11 :
    m7ba_17aa_odBoxOk 29
      ⟨71, 72, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od29_12 :
    m7ba_17aa_odBoxOk 29
      ⟨36, 37, 1, 12, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od29_13 :
    m7ba_17aa_odBoxOk 29
      ⟨37, 38, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od29_14 :
    m7ba_17aa_odBoxOk 29
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od29_15 :
    m7ba_17aa_odBoxOk 29
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od29_16 :
    m7ba_17aa_odBoxOk 29
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od29_17 :
    m7ba_17aa_odBoxOk 29
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od29_18 :
    m7ba_17aa_odBoxOk 29
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od29_19 :
    m7ba_17aa_odBoxOk 29
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od29_20 :
    m7ba_17aa_odBoxOk 29
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od29_21 :
    m7ba_17aa_odBoxOk 29
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od29_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17aa_pPos m7ba_17aa_pNeg m7ba_17aa_pPosCol m7ba_17aa_pNegCol
      2054 2057 5320 5330 4000 29
      48 1 30 1 m7ba_17aa_od29_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od29_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od29_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od29_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od29_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od29_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od29_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od29_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od29_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od29_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od29_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od29_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od29_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od29_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od29_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od29_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od29_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od29_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od29_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od29_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od29_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od29_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od29_21 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_17aa_od30_0 :
    m7ba_17aa_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 3, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od30_1 :
    m7ba_17aa_odBoxOk 30
      ⟨63, 64, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od30_2 :
    m7ba_17aa_odBoxOk 30
      ⟨32, 33, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od30_3 :
    m7ba_17aa_odBoxOk 30
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od30_4 :
    m7ba_17aa_odBoxOk 30
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od30_5 :
    m7ba_17aa_odBoxOk 30
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od30_6 :
    m7ba_17aa_odBoxOk 30
      ⟨36, 38, 1, 12, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od30_7 :
    m7ba_17aa_odBoxOk 30
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od30_8 :
    m7ba_17aa_odBoxOk 30
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od30_9 :
    m7ba_17aa_odBoxOk 30
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od30_10 :
    m7ba_17aa_odBoxOk 30
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od30_11 :
    m7ba_17aa_odBoxOk 30
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od30_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17aa_pPos m7ba_17aa_pNeg m7ba_17aa_pPosCol m7ba_17aa_pNegCol
      2054 2057 5320 5330 4000 30
      48 1 31 1 m7ba_17aa_od30_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od30_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od30_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od30_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od30_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od30_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od30_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od30_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od30_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od30_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od30_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od30_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od30_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_17aa_od31_0 :
    m7ba_17aa_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od31_1 :
    m7ba_17aa_odBoxOk 31
      ⟨65, 66, 2, 16, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od31_2 :
    m7ba_17aa_odBoxOk 31
      ⟨66, 67, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od31_3 :
    m7ba_17aa_odBoxOk 31
      ⟨67, 68, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od31_4 :
    m7ba_17aa_odBoxOk 31
      ⟨68, 69, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od31_5 :
    m7ba_17aa_odBoxOk 31
      ⟨69, 70, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od31_6 :
    m7ba_17aa_odBoxOk 31
      ⟨70, 71, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od31_7 :
    m7ba_17aa_odBoxOk 31
      ⟨71, 72, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od31_8 :
    m7ba_17aa_odBoxOk 31
      ⟨72, 73, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od31_9 :
    m7ba_17aa_odBoxOk 31
      ⟨73, 74, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od31_10 :
    m7ba_17aa_odBoxOk 31
      ⟨74, 75, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od31_11 :
    m7ba_17aa_odBoxOk 31
      ⟨75, 77, 2, 11, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od31_12 :
    m7ba_17aa_odBoxOk 31
      ⟨77, 79, 2, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od31_13 :
    m7ba_17aa_odBoxOk 31
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od31_14 :
    m7ba_17aa_odBoxOk 31
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od31_15 :
    m7ba_17aa_odBoxOk 31
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od31_16 :
    m7ba_17aa_odBoxOk 31
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od31_17 :
    m7ba_17aa_odBoxOk 31
      ⟨87, 89, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od31_18 :
    m7ba_17aa_odBoxOk 31
      ⟨89, 93, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od31_19 :
    m7ba_17aa_odBoxOk 31
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17aa_pPos m7ba_17aa_pNeg m7ba_17aa_pPosCol m7ba_17aa_pNegCol
      2054 2057 5320 5330 4000 31
      48 1 32 1 m7ba_17aa_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od31_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od31_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od31_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od31_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od31_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od31_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od31_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od31_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od31_19 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_17aa_od32_0 :
    m7ba_17aa_odBoxOk 32
      ⟨66, 67, 2, 15, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od32_1 :
    m7ba_17aa_odBoxOk 32
      ⟨67, 68, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od32_2 :
    m7ba_17aa_odBoxOk 32
      ⟨34, 35, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od32_3 :
    m7ba_17aa_odBoxOk 32
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od32_4 :
    m7ba_17aa_odBoxOk 32
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od32_5 :
    m7ba_17aa_odBoxOk 32
      ⟨37, 39, 1, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od32_6 :
    m7ba_17aa_odBoxOk 32
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od32_7 :
    m7ba_17aa_odBoxOk 32
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od32_8 :
    m7ba_17aa_odBoxOk 32
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od32_9 :
    m7ba_17aa_odBoxOk 32
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od32_10 :
    m7ba_17aa_odBoxOk 32
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17aa_pPos m7ba_17aa_pNeg m7ba_17aa_pPosCol m7ba_17aa_pNegCol
      2054 2057 5320 5330 4000 32
      48 1 33 1 m7ba_17aa_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od32_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od32_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_17aa_od33_0 :
    m7ba_17aa_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od33_1 :
    m7ba_17aa_odBoxOk 33
      ⟨69, 70, 2, 14, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od33_2 :
    m7ba_17aa_odBoxOk 33
      ⟨70, 71, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od33_3 :
    m7ba_17aa_odBoxOk 33
      ⟨71, 73, 2, 13, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od33_4 :
    m7ba_17aa_odBoxOk 33
      ⟨73, 75, 2, 12, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od33_5 :
    m7ba_17aa_odBoxOk 33
      ⟨75, 76, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od33_6 :
    m7ba_17aa_odBoxOk 33
      ⟨76, 77, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od33_7 :
    m7ba_17aa_odBoxOk 33
      ⟨77, 78, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od33_8 :
    m7ba_17aa_odBoxOk 33
      ⟨39, 40, 1, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od33_9 :
    m7ba_17aa_odBoxOk 33
      ⟨40, 41, 1, 8, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od33_10 :
    m7ba_17aa_odBoxOk 33
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od33_11 :
    m7ba_17aa_odBoxOk 33
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od33_12 :
    m7ba_17aa_odBoxOk 33
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od33_13 :
    m7ba_17aa_odBoxOk 33
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od33_14 :
    m7ba_17aa_odBoxOk 33
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od33_15 :
    m7ba_17aa_odBoxOk 33
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od33_16 :
    m7ba_17aa_odBoxOk 33
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17aa_pPos m7ba_17aa_pNeg m7ba_17aa_pPosCol m7ba_17aa_pNegCol
      2054 2057 5320 5330 4000 33
      48 1 34 1 m7ba_17aa_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od33_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od33_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od33_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od33_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od33_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od33_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od33_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od33_16 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_17aa_od34_0 :
    m7ba_17aa_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od34_1 :
    m7ba_17aa_odBoxOk 34
      ⟨71, 72, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od34_2 :
    m7ba_17aa_odBoxOk 34
      ⟨36, 37, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od34_3 :
    m7ba_17aa_odBoxOk 34
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od34_4 :
    m7ba_17aa_odBoxOk 34
      ⟨38, 40, 1, 10, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od34_5 :
    m7ba_17aa_odBoxOk 34
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od34_6 :
    m7ba_17aa_odBoxOk 34
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od34_7 :
    m7ba_17aa_odBoxOk 34
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od34_8 :
    m7ba_17aa_odBoxOk 34
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17aa_pPos m7ba_17aa_pNeg m7ba_17aa_pPosCol m7ba_17aa_pNegCol
      2054 2057 5320 5330 4000 34
      48 1 35 1 m7ba_17aa_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od34_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_17aa_od35_0 :
    m7ba_17aa_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od35_1 :
    m7ba_17aa_odBoxOk 35
      ⟨73, 74, 2, 12, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od35_2 :
    m7ba_17aa_odBoxOk 35
      ⟨74, 75, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od35_3 :
    m7ba_17aa_odBoxOk 35
      ⟨75, 77, 2, 11, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od35_4 :
    m7ba_17aa_odBoxOk 35
      ⟨77, 79, 2, 10, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od35_5 :
    m7ba_17aa_odBoxOk 35
      ⟨79, 81, 2, 9, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od35_6 :
    m7ba_17aa_odBoxOk 35
      ⟨81, 83, 2, 8, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od35_7 :
    m7ba_17aa_odBoxOk 35
      ⟨83, 85, 2, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od35_8 :
    m7ba_17aa_odBoxOk 35
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od35_9 :
    m7ba_17aa_odBoxOk 35
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od35_10 :
    m7ba_17aa_odBoxOk 35
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od35_11 :
    m7ba_17aa_odBoxOk 35
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od35_12 :
    m7ba_17aa_odBoxOk 35
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17aa_pPos m7ba_17aa_pNeg m7ba_17aa_pPosCol m7ba_17aa_pNegCol
      2054 2057 5320 5330 4000 35
      48 1 36 1 m7ba_17aa_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od35_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od35_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od35_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_17aa_od36_0 :
    m7ba_17aa_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od36_1 :
    m7ba_17aa_odBoxOk 36
      ⟨75, 76, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od36_2 :
    m7ba_17aa_odBoxOk 36
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od36_3 :
    m7ba_17aa_odBoxOk 36
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od36_4 :
    m7ba_17aa_odBoxOk 36
      ⟨40, 42, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od36_5 :
    m7ba_17aa_odBoxOk 36
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od36_6 :
    m7ba_17aa_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od36_7 :
    m7ba_17aa_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17aa_pPos m7ba_17aa_pNeg m7ba_17aa_pPosCol m7ba_17aa_pNegCol
      2054 2057 5320 5330 4000 36
      48 1 37 1 m7ba_17aa_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od36_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_17aa_od37_0 :
    m7ba_17aa_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od37_1 :
    m7ba_17aa_odBoxOk 37
      ⟨77, 78, 2, 10, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od37_2 :
    m7ba_17aa_odBoxOk 37
      ⟨78, 79, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od37_3 :
    m7ba_17aa_odBoxOk 37
      ⟨79, 81, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od37_4 :
    m7ba_17aa_odBoxOk 37
      ⟨81, 83, 2, 8, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od37_5 :
    m7ba_17aa_odBoxOk 37
      ⟨83, 85, 2, 7, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od37_6 :
    m7ba_17aa_odBoxOk 37
      ⟨85, 87, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od37_7 :
    m7ba_17aa_odBoxOk 37
      ⟨87, 89, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od37_8 :
    m7ba_17aa_odBoxOk 37
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od37_9 :
    m7ba_17aa_odBoxOk 37
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od37_10 :
    m7ba_17aa_odBoxOk 37
      ⟨93, 96, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17aa_pPos m7ba_17aa_pNeg m7ba_17aa_pPosCol m7ba_17aa_pNegCol
      2054 2057 5320 5330 4000 37
      48 1 38 1 m7ba_17aa_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od37_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_17aa_od38_0 :
    m7ba_17aa_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od38_1 :
    m7ba_17aa_odBoxOk 38
      ⟨79, 80, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od38_2 :
    m7ba_17aa_odBoxOk 38
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od38_3 :
    m7ba_17aa_odBoxOk 38
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od38_4 :
    m7ba_17aa_odBoxOk 38
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od38_5 :
    m7ba_17aa_odBoxOk 38
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od38_6 :
    m7ba_17aa_odBoxOk 38
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17aa_pPos m7ba_17aa_pNeg m7ba_17aa_pPosCol m7ba_17aa_pNegCol
      2054 2057 5320 5330 4000 38
      48 1 39 1 m7ba_17aa_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od38_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_17aa_od39_0 :
    m7ba_17aa_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od39_1 :
    m7ba_17aa_odBoxOk 39
      ⟨81, 82, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od39_2 :
    m7ba_17aa_odBoxOk 39
      ⟨82, 83, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od39_3 :
    m7ba_17aa_odBoxOk 39
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od39_4 :
    m7ba_17aa_odBoxOk 39
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od39_5 :
    m7ba_17aa_odBoxOk 39
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od39_6 :
    m7ba_17aa_odBoxOk 39
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od39_7 :
    m7ba_17aa_odBoxOk 39
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od39_8 :
    m7ba_17aa_odBoxOk 39
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od39_9 :
    m7ba_17aa_odBoxOk 39
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17aa_pPos m7ba_17aa_pNeg m7ba_17aa_pPosCol m7ba_17aa_pNegCol
      2054 2057 5320 5330 4000 39
      48 1 40 1 m7ba_17aa_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od39_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od39_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_17aa_od40_0 :
    m7ba_17aa_odBoxOk 40
      ⟨82, 83, 2, 7, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od40_1 :
    m7ba_17aa_odBoxOk 40
      ⟨83, 84, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od40_2 :
    m7ba_17aa_odBoxOk 40
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od40_3 :
    m7ba_17aa_odBoxOk 40
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od40_4 :
    m7ba_17aa_odBoxOk 40
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od40_5 :
    m7ba_17aa_odBoxOk 40
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17aa_pPos m7ba_17aa_pNeg m7ba_17aa_pPosCol m7ba_17aa_pNegCol
      2054 2057 5320 5330 4000 40
      48 1 41 1 m7ba_17aa_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od40_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_17aa_od41_0 :
    m7ba_17aa_odBoxOk 41
      ⟨84, 85, 2, 6, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od41_1 :
    m7ba_17aa_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od41_2 :
    m7ba_17aa_odBoxOk 41
      ⟨43, 44, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od41_3 :
    m7ba_17aa_odBoxOk 41
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od41_4 :
    m7ba_17aa_odBoxOk 41
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od41_5 :
    m7ba_17aa_odBoxOk 41
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od41_6 :
    m7ba_17aa_odBoxOk 41
      ⟨47, 48, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17aa_pPos m7ba_17aa_pNeg m7ba_17aa_pPosCol m7ba_17aa_pNegCol
      2054 2057 5320 5330 4000 41
      48 1 42 1 m7ba_17aa_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od41_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_17aa_od42_0 :
    m7ba_17aa_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od42_1 :
    m7ba_17aa_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od42_2 :
    m7ba_17aa_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od42_3 :
    m7ba_17aa_odBoxOk 42
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od42_4 :
    m7ba_17aa_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17aa_pPos m7ba_17aa_pNeg m7ba_17aa_pPosCol m7ba_17aa_pNegCol
      2054 2057 5320 5330 4000 42
      48 1 43 1 m7ba_17aa_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od42_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_17aa_od43_0 :
    m7ba_17aa_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od43_1 :
    m7ba_17aa_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od43_2 :
    m7ba_17aa_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od43_3 :
    m7ba_17aa_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od43_4 :
    m7ba_17aa_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17aa_pPos m7ba_17aa_pNeg m7ba_17aa_pPosCol m7ba_17aa_pNegCol
      2054 2057 5320 5330 4000 43
      48 1 44 1 m7ba_17aa_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od43_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_17aa_od44_0 :
    m7ba_17aa_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od44_1 :
    m7ba_17aa_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od44_2 :
    m7ba_17aa_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od44_3 :
    m7ba_17aa_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17aa_pPos m7ba_17aa_pNeg m7ba_17aa_pPosCol m7ba_17aa_pNegCol
      2054 2057 5320 5330 4000 44
      48 1 45 1 m7ba_17aa_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_17aa_od45_0 :
    m7ba_17aa_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od45_1 :
    m7ba_17aa_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od45_2 :
    m7ba_17aa_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17aa_pPos m7ba_17aa_pNeg m7ba_17aa_pPosCol m7ba_17aa_pNegCol
      2054 2057 5320 5330 4000 45
      48 1 46 1 m7ba_17aa_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_17aa_od46_0 :
    m7ba_17aa_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od46_1 :
    m7ba_17aa_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17aa_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17aa_pPos m7ba_17aa_pNeg m7ba_17aa_pPosCol m7ba_17aa_pNegCol
      2054 2057 5320 5330 4000 46
      48 1 47 1 m7ba_17aa_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17aa_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7ba_17aa_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      m7ba_17aa_pPos m7ba_17aa_pNeg m7ba_17aa_pPosCol m7ba_17aa_pNegCol
      2054 2057 5320 5330 4000
      48 1 m7ba_17aa_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m7ba_17aa_od0_ok
  | 1 => exact m7ba_17aa_od1_ok
  | 2 => exact m7ba_17aa_od2_ok
  | 3 => exact m7ba_17aa_od3_ok
  | 4 => exact m7ba_17aa_od4_ok
  | 5 => exact m7ba_17aa_od5_ok
  | 6 => exact m7ba_17aa_od6_ok
  | 7 => exact m7ba_17aa_od7_ok
  | 8 => exact m7ba_17aa_od8_ok
  | 9 => exact m7ba_17aa_od9_ok
  | 10 => exact m7ba_17aa_od10_ok
  | 11 => exact m7ba_17aa_od11_ok
  | 12 => exact m7ba_17aa_od12_ok
  | 13 => exact m7ba_17aa_od13_ok
  | 14 => exact m7ba_17aa_od14_ok
  | 15 => exact m7ba_17aa_od15_ok
  | 16 => exact m7ba_17aa_od16_ok
  | 17 => exact m7ba_17aa_od17_ok
  | 18 => exact m7ba_17aa_od18_ok
  | 19 => exact m7ba_17aa_od19_ok
  | 20 => exact m7ba_17aa_od20_ok
  | 21 => exact m7ba_17aa_od21_ok
  | 22 => exact m7ba_17aa_od22_ok
  | 23 => exact m7ba_17aa_od23_ok
  | 24 => exact m7ba_17aa_od24_ok
  | 25 => exact m7ba_17aa_od25_ok
  | 26 => exact m7ba_17aa_od26_ok
  | 27 => exact m7ba_17aa_od27_ok
  | 28 => exact m7ba_17aa_od28_ok
  | 29 => exact m7ba_17aa_od29_ok
  | 30 => exact m7ba_17aa_od30_ok
  | 31 => exact m7ba_17aa_od31_ok
  | 32 => exact m7ba_17aa_od32_ok
  | 33 => exact m7ba_17aa_od33_ok
  | 34 => exact m7ba_17aa_od34_ok
  | 35 => exact m7ba_17aa_od35_ok
  | 36 => exact m7ba_17aa_od36_ok
  | 37 => exact m7ba_17aa_od37_ok
  | 38 => exact m7ba_17aa_od38_ok
  | 39 => exact m7ba_17aa_od39_ok
  | 40 => exact m7ba_17aa_od40_ok
  | 41 => exact m7ba_17aa_od41_ok
  | 42 => exact m7ba_17aa_od42_ok
  | 43 => exact m7ba_17aa_od43_ok
  | 44 => exact m7ba_17aa_od44_ok
  | 45 => exact m7ba_17aa_od45_ok
  | 46 => exact m7ba_17aa_od46_ok
  | _ + 47 => simp [m7ba_17aa_oddSpins] at hℓ

theorem m7ba_17aa_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2054 : ℝ) / 4000 ≤ ds) (hs1 : ds ≤ (2057 : ℝ) / 4000)
    (he0 : (5320 : ℝ) / 4000 ≤ de) (he1 : de ≤ (5330 : ℝ) / 4000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m7ba_17aa_excluded_of_parts
    m7ba_17aa_coneE_ok m7ba_17aa_coneP_ok m7ba_17aa_coneN_ok
    m7ba_17aa_even_ok
    m7ba_17aa_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
