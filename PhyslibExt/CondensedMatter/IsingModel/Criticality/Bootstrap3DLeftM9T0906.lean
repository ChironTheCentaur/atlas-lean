/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0906Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0906Cone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0906Even
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0906Odd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0906Odd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0906Odd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0906Odd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0906Odd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0906Odd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0906Odd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0906Odd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0906Odd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0906Odd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0906Odd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0906Odd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0906Odd12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0906Odd13

/-!
# Mixed Odd (Final) for `[0.516,0.517]x[1.401,1.4015]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [31..46]` for `m9t09_06` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t09_06_od31_0 :
    m9t09_06_odBoxOk 31
      ⟨64, 65, 2, 16, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_06_od31_1 :
    m9t09_06_odBoxOk 31
      ⟨65, 66, 2, 16, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od31_2 :
    m9t09_06_odBoxOk 31
      ⟨66, 67, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od31_3 :
    m9t09_06_odBoxOk 31
      ⟨67, 68, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od31_4 :
    m9t09_06_odBoxOk 31
      ⟨68, 69, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od31_5 :
    m9t09_06_odBoxOk 31
      ⟨69, 70, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od31_6 :
    m9t09_06_odBoxOk 31
      ⟨35, 36, 1, 13, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od31_7 :
    m9t09_06_odBoxOk 31
      ⟨36, 37, 1, 12, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od31_8 :
    m9t09_06_odBoxOk 31
      ⟨37, 38, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od31_9 :
    m9t09_06_odBoxOk 31
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od31_10 :
    m9t09_06_odBoxOk 31
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od31_11 :
    m9t09_06_odBoxOk 31
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od31_12 :
    m9t09_06_odBoxOk 31
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od31_13 :
    m9t09_06_odBoxOk 31
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od31_14 :
    m9t09_06_odBoxOk 31
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od31_15 :
    m9t09_06_odBoxOk 31
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od31_16 :
    m9t09_06_odBoxOk 31
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od31_17 :
    m9t09_06_odBoxOk 31
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od31_18 :
    m9t09_06_odBoxOk 31
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od31_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_06_pPos m9t09_06_pNeg m9t09_06_pPosCol m9t09_06_pNegCol
      1032 1034 2802 2803 2000 31
      48 1 32 1 m9t09_06_od31_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od31_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od31_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od31_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od31_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od31_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od31_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od31_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od31_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od31_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od31_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od31_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od31_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od31_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od31_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od31_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od31_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od31_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od31_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od31_18 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_06_od32_0 :
    m9t09_06_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_06_od32_1 :
    m9t09_06_odBoxOk 32
      ⟨67, 68, 2, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od32_2 :
    m9t09_06_odBoxOk 32
      ⟨68, 69, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od32_3 :
    m9t09_06_odBoxOk 32
      ⟨69, 71, 2, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od32_4 :
    m9t09_06_odBoxOk 32
      ⟨71, 73, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od32_5 :
    m9t09_06_odBoxOk 32
      ⟨73, 75, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od32_6 :
    m9t09_06_odBoxOk 32
      ⟨75, 77, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od32_7 :
    m9t09_06_odBoxOk 32
      ⟨77, 79, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od32_8 :
    m9t09_06_odBoxOk 32
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od32_9 :
    m9t09_06_odBoxOk 32
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od32_10 :
    m9t09_06_odBoxOk 32
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od32_11 :
    m9t09_06_odBoxOk 32
      ⟨85, 89, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od32_12 :
    m9t09_06_odBoxOk 32
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od32_13 :
    m9t09_06_odBoxOk 32
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od32_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_06_pPos m9t09_06_pNeg m9t09_06_pPosCol m9t09_06_pNegCol
      1032 1034 2802 2803 2000 32
      48 1 33 1 m9t09_06_od32_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od32_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od32_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od32_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od32_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od32_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od32_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od32_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od32_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od32_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od32_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od32_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od32_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od32_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od32_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_06_od33_0 :
    m9t09_06_odBoxOk 33
      ⟨68, 69, 2, 14, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_06_od33_1 :
    m9t09_06_odBoxOk 33
      ⟨69, 70, 2, 14, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od33_2 :
    m9t09_06_odBoxOk 33
      ⟨70, 71, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od33_3 :
    m9t09_06_odBoxOk 33
      ⟨71, 73, 2, 13, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od33_4 :
    m9t09_06_odBoxOk 33
      ⟨73, 75, 2, 12, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od33_5 :
    m9t09_06_odBoxOk 33
      ⟨75, 77, 2, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od33_6 :
    m9t09_06_odBoxOk 33
      ⟨77, 79, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od33_7 :
    m9t09_06_odBoxOk 33
      ⟨79, 81, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od33_8 :
    m9t09_06_odBoxOk 33
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od33_9 :
    m9t09_06_odBoxOk 33
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od33_10 :
    m9t09_06_odBoxOk 33
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od33_11 :
    m9t09_06_odBoxOk 33
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od33_12 :
    m9t09_06_odBoxOk 33
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od33_13 :
    m9t09_06_odBoxOk 33
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od33_14 :
    m9t09_06_odBoxOk 33
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_06_pPos m9t09_06_pNeg m9t09_06_pPosCol m9t09_06_pNegCol
      1032 1034 2802 2803 2000 33
      48 1 34 1 m9t09_06_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od33_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od33_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od33_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od33_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od33_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od33_14 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_06_od34_0 :
    m9t09_06_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_06_od34_1 :
    m9t09_06_odBoxOk 34
      ⟨71, 72, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od34_2 :
    m9t09_06_odBoxOk 34
      ⟨36, 37, 1, 12, 12, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od34_3 :
    m9t09_06_odBoxOk 34
      ⟨37, 38, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od34_4 :
    m9t09_06_odBoxOk 34
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od34_5 :
    m9t09_06_odBoxOk 34
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od34_6 :
    m9t09_06_odBoxOk 34
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od34_7 :
    m9t09_06_odBoxOk 34
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od34_8 :
    m9t09_06_odBoxOk 34
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od34_9 :
    m9t09_06_odBoxOk 34
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od34_10 :
    m9t09_06_odBoxOk 34
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od34_11 :
    m9t09_06_odBoxOk 34
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_06_pPos m9t09_06_pNeg m9t09_06_pPosCol m9t09_06_pNegCol
      1032 1034 2802 2803 2000 34
      48 1 35 1 m9t09_06_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od34_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od34_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od34_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od34_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_06_od35_0 :
    m9t09_06_odBoxOk 35
      ⟨72, 73, 2, 12, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_06_od35_1 :
    m9t09_06_odBoxOk 35
      ⟨73, 74, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od35_2 :
    m9t09_06_odBoxOk 35
      ⟨74, 75, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od35_3 :
    m9t09_06_odBoxOk 35
      ⟨75, 77, 2, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od35_4 :
    m9t09_06_odBoxOk 35
      ⟨77, 79, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od35_5 :
    m9t09_06_odBoxOk 35
      ⟨79, 81, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od35_6 :
    m9t09_06_odBoxOk 35
      ⟨81, 83, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od35_7 :
    m9t09_06_odBoxOk 35
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od35_8 :
    m9t09_06_odBoxOk 35
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od35_9 :
    m9t09_06_odBoxOk 35
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od35_10 :
    m9t09_06_odBoxOk 35
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od35_11 :
    m9t09_06_odBoxOk 35
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od35_12 :
    m9t09_06_odBoxOk 35
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_06_pPos m9t09_06_pNeg m9t09_06_pPosCol m9t09_06_pNegCol
      1032 1034 2802 2803 2000 35
      48 1 36 1 m9t09_06_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od35_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od35_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od35_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_06_od36_0 :
    m9t09_06_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_06_od36_1 :
    m9t09_06_odBoxOk 36
      ⟨75, 76, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od36_2 :
    m9t09_06_odBoxOk 36
      ⟨38, 39, 1, 10, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od36_3 :
    m9t09_06_odBoxOk 36
      ⟨39, 40, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od36_4 :
    m9t09_06_odBoxOk 36
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od36_5 :
    m9t09_06_odBoxOk 36
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od36_6 :
    m9t09_06_odBoxOk 36
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od36_7 :
    m9t09_06_odBoxOk 36
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od36_8 :
    m9t09_06_odBoxOk 36
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od36_9 :
    m9t09_06_odBoxOk 36
      ⟨45, 47, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od36_10 :
    m9t09_06_odBoxOk 36
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_06_pPos m9t09_06_pNeg m9t09_06_pPosCol m9t09_06_pNegCol
      1032 1034 2802 2803 2000 36
      48 1 37 1 m9t09_06_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od36_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od36_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od36_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od36_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_06_od37_0 :
    m9t09_06_odBoxOk 37
      ⟨76, 77, 2, 10, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_06_od37_1 :
    m9t09_06_odBoxOk 37
      ⟨77, 78, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od37_2 :
    m9t09_06_odBoxOk 37
      ⟨39, 40, 1, 9, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od37_3 :
    m9t09_06_odBoxOk 37
      ⟨40, 41, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od37_4 :
    m9t09_06_odBoxOk 37
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od37_5 :
    m9t09_06_odBoxOk 37
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od37_6 :
    m9t09_06_odBoxOk 37
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od37_7 :
    m9t09_06_odBoxOk 37
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od37_8 :
    m9t09_06_odBoxOk 37
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od37_9 :
    m9t09_06_odBoxOk 37
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od37_10 :
    m9t09_06_odBoxOk 37
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_06_pPos m9t09_06_pNeg m9t09_06_pPosCol m9t09_06_pNegCol
      1032 1034 2802 2803 2000 37
      48 1 38 1 m9t09_06_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od37_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_06_od38_0 :
    m9t09_06_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_06_od38_1 :
    m9t09_06_odBoxOk 38
      ⟨79, 80, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od38_2 :
    m9t09_06_odBoxOk 38
      ⟨40, 41, 1, 8, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od38_3 :
    m9t09_06_odBoxOk 38
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od38_4 :
    m9t09_06_odBoxOk 38
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od38_5 :
    m9t09_06_odBoxOk 38
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od38_6 :
    m9t09_06_odBoxOk 38
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od38_7 :
    m9t09_06_odBoxOk 38
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od38_8 :
    m9t09_06_odBoxOk 38
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od38_9 :
    m9t09_06_odBoxOk 38
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_06_pPos m9t09_06_pNeg m9t09_06_pPosCol m9t09_06_pNegCol
      1032 1034 2802 2803 2000 38
      48 1 39 1 m9t09_06_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od38_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od38_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od38_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od38_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_06_od39_0 :
    m9t09_06_odBoxOk 39
      ⟨80, 81, 2, 8, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_06_od39_1 :
    m9t09_06_odBoxOk 39
      ⟨81, 82, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od39_2 :
    m9t09_06_odBoxOk 39
      ⟨41, 42, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od39_3 :
    m9t09_06_odBoxOk 39
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od39_4 :
    m9t09_06_odBoxOk 39
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od39_5 :
    m9t09_06_odBoxOk 39
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od39_6 :
    m9t09_06_odBoxOk 39
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od39_7 :
    m9t09_06_odBoxOk 39
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od39_8 :
    m9t09_06_odBoxOk 39
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_06_pPos m9t09_06_pNeg m9t09_06_pPosCol m9t09_06_pNegCol
      1032 1034 2802 2803 2000 39
      48 1 40 1 m9t09_06_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od39_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_06_od40_0 :
    m9t09_06_odBoxOk 40
      ⟨82, 83, 2, 7, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_06_od40_1 :
    m9t09_06_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od40_2 :
    m9t09_06_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od40_3 :
    m9t09_06_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od40_4 :
    m9t09_06_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od40_5 :
    m9t09_06_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od40_6 :
    m9t09_06_odBoxOk 40
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od40_7 :
    m9t09_06_odBoxOk 40
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_06_pPos m9t09_06_pNeg m9t09_06_pPosCol m9t09_06_pNegCol
      1032 1034 2802 2803 2000 40
      48 1 41 1 m9t09_06_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od40_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od40_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od40_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_06_od41_0 :
    m9t09_06_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_06_od41_1 :
    m9t09_06_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od41_2 :
    m9t09_06_odBoxOk 41
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od41_3 :
    m9t09_06_odBoxOk 41
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od41_4 :
    m9t09_06_odBoxOk 41
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od41_5 :
    m9t09_06_odBoxOk 41
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od41_6 :
    m9t09_06_odBoxOk 41
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_06_pPos m9t09_06_pNeg m9t09_06_pPosCol m9t09_06_pNegCol
      1032 1034 2802 2803 2000 41
      48 1 42 1 m9t09_06_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od41_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_06_od42_0 :
    m9t09_06_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_06_od42_1 :
    m9t09_06_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od42_2 :
    m9t09_06_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od42_3 :
    m9t09_06_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od42_4 :
    m9t09_06_odBoxOk 42
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od42_5 :
    m9t09_06_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_06_pPos m9t09_06_pNeg m9t09_06_pPosCol m9t09_06_pNegCol
      1032 1034 2802 2803 2000 42
      48 1 43 1 m9t09_06_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od42_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od42_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_06_od43_0 :
    m9t09_06_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_06_od43_1 :
    m9t09_06_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od43_2 :
    m9t09_06_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od43_3 :
    m9t09_06_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od43_4 :
    m9t09_06_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_06_pPos m9t09_06_pNeg m9t09_06_pPosCol m9t09_06_pNegCol
      1032 1034 2802 2803 2000 43
      48 1 44 1 m9t09_06_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od43_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_06_od44_0 :
    m9t09_06_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_06_od44_1 :
    m9t09_06_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od44_2 :
    m9t09_06_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od44_3 :
    m9t09_06_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_06_pPos m9t09_06_pNeg m9t09_06_pPosCol m9t09_06_pNegCol
      1032 1034 2802 2803 2000 44
      48 1 45 1 m9t09_06_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_06_od45_0 :
    m9t09_06_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_06_od45_1 :
    m9t09_06_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od45_2 :
    m9t09_06_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_06_pPos m9t09_06_pNeg m9t09_06_pPosCol m9t09_06_pNegCol
      1032 1034 2802 2803 2000 45
      48 1 46 1 m9t09_06_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_06_od46_0 :
    m9t09_06_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m9t09_06_od46_1 :
    m9t09_06_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t09_06_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t09_06_pPos m9t09_06_pNeg m9t09_06_pPosCol m9t09_06_pNegCol
      1032 1034 2802 2803 2000 46
      48 1 47 1 m9t09_06_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t09_06_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t09_06_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      m9t09_06_pPos m9t09_06_pNeg m9t09_06_pPosCol m9t09_06_pNegCol
      1032 1034 2802 2803 2000
      48 1 m9t09_06_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m9t09_06_od0_ok
  | 1 => exact m9t09_06_od1_ok
  | 2 => exact m9t09_06_od2_ok
  | 3 => exact m9t09_06_od3_ok
  | 4 => exact m9t09_06_od4_ok
  | 5 => exact m9t09_06_od5_ok
  | 6 => exact m9t09_06_od6_ok
  | 7 => exact m9t09_06_od7_ok
  | 8 => exact m9t09_06_od8_ok
  | 9 => exact m9t09_06_od9_ok
  | 10 => exact m9t09_06_od10_ok
  | 11 => exact m9t09_06_od11_ok
  | 12 => exact m9t09_06_od12_ok
  | 13 => exact m9t09_06_od13_ok
  | 14 => exact m9t09_06_od14_ok
  | 15 => exact m9t09_06_od15_ok
  | 16 => exact m9t09_06_od16_ok
  | 17 => exact m9t09_06_od17_ok
  | 18 => exact m9t09_06_od18_ok
  | 19 => exact m9t09_06_od19_ok
  | 20 => exact m9t09_06_od20_ok
  | 21 => exact m9t09_06_od21_ok
  | 22 => exact m9t09_06_od22_ok
  | 23 => exact m9t09_06_od23_ok
  | 24 => exact m9t09_06_od24_ok
  | 25 => exact m9t09_06_od25_ok
  | 26 => exact m9t09_06_od26_ok
  | 27 => exact m9t09_06_od27_ok
  | 28 => exact m9t09_06_od28_ok
  | 29 => exact m9t09_06_od29_ok
  | 30 => exact m9t09_06_od30_ok
  | 31 => exact m9t09_06_od31_ok
  | 32 => exact m9t09_06_od32_ok
  | 33 => exact m9t09_06_od33_ok
  | 34 => exact m9t09_06_od34_ok
  | 35 => exact m9t09_06_od35_ok
  | 36 => exact m9t09_06_od36_ok
  | 37 => exact m9t09_06_od37_ok
  | 38 => exact m9t09_06_od38_ok
  | 39 => exact m9t09_06_od39_ok
  | 40 => exact m9t09_06_od40_ok
  | 41 => exact m9t09_06_od41_ok
  | 42 => exact m9t09_06_od42_ok
  | 43 => exact m9t09_06_od43_ok
  | 44 => exact m9t09_06_od44_ok
  | 45 => exact m9t09_06_od45_ok
  | 46 => exact m9t09_06_od46_ok
  | _ + 47 => simp [m9t09_06_oddSpins] at hℓ

theorem m9t09_06_excluded.{u, v} {ds de : ℝ}
    (hs0 : (1032 : ℝ) / 2000 ≤ ds) (hs1 : ds ≤ (1034 : ℝ) / 2000)
    (he0 : (2802 : ℝ) / 2000 ≤ de) (he1 : de ≤ (2803 : ℝ) / 2000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m9t09_06_excluded_of_parts
    m9t09_06_coneE_ok m9t09_06_coneP_ok m9t09_06_coneN_ok
    m9t09_06_even_ok
    m9t09_06_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
