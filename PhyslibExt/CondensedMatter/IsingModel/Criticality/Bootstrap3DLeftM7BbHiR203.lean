/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR203Core
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR203Cone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR203Even
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR203Odd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR203Odd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR203Odd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR203Odd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR203Odd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR203Odd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR203Odd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR203Odd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR203Odd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR203Odd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR203Odd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR203Odd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR203Odd12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiR203Odd13

/-!
# Mixed Odd (Final) for `[0.5135,0.51425]x[1.37325,1.3745]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [35..46]` for `m7hr2_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr2_03_od35_0 :
    m7hr2_03_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od35_1 :
    m7hr2_03_odBoxOk 35
      ⟨146, 147, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od35_2 :
    m7hr2_03_odBoxOk 35
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od35_3 :
    m7hr2_03_odBoxOk 35
      ⟨149, 153, 4, 11, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od35_4 :
    m7hr2_03_odBoxOk 35
      ⟨153, 157, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od35_5 :
    m7hr2_03_odBoxOk 35
      ⟨157, 161, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od35_6 :
    m7hr2_03_odBoxOk 35
      ⟨161, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od35_7 :
    m7hr2_03_odBoxOk 35
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od35_8 :
    m7hr2_03_odBoxOk 35
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od35_9 :
    m7hr2_03_odBoxOk 35
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od35_10 :
    m7hr2_03_odBoxOk 35
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od35_11 :
    m7hr2_03_odBoxOk 35
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od35_12 :
    m7hr2_03_odBoxOk 35
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od35_13 :
    m7hr2_03_odBoxOk 35
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2_03_pPos m7hr2_03_pNeg m7hr2_03_pPosCol m7hr2_03_pNegCol
      2054 2057 5493 5498 4000 35
      48 1 36 1 m7hr2_03_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od35_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od35_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od35_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od35_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr2_03_od36_0 :
    m7hr2_03_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od36_1 :
    m7hr2_03_odBoxOk 36
      ⟨75, 76, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od36_2 :
    m7hr2_03_odBoxOk 36
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od36_3 :
    m7hr2_03_odBoxOk 36
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od36_4 :
    m7hr2_03_odBoxOk 36
      ⟨40, 42, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od36_5 :
    m7hr2_03_odBoxOk 36
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od36_6 :
    m7hr2_03_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od36_7 :
    m7hr2_03_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2_03_pPos m7hr2_03_pNeg m7hr2_03_pPosCol m7hr2_03_pNegCol
      2054 2057 5493 5498 4000 36
      48 1 37 1 m7hr2_03_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od36_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr2_03_od37_0 :
    m7hr2_03_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od37_1 :
    m7hr2_03_odBoxOk 37
      ⟨154, 155, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od37_2 :
    m7hr2_03_odBoxOk 37
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od37_3 :
    m7hr2_03_odBoxOk 37
      ⟨157, 161, 4, 9, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od37_4 :
    m7hr2_03_odBoxOk 37
      ⟨161, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od37_5 :
    m7hr2_03_odBoxOk 37
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od37_6 :
    m7hr2_03_odBoxOk 37
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od37_7 :
    m7hr2_03_odBoxOk 37
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od37_8 :
    m7hr2_03_odBoxOk 37
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od37_9 :
    m7hr2_03_odBoxOk 37
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od37_10 :
    m7hr2_03_odBoxOk 37
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od37_11 :
    m7hr2_03_odBoxOk 37
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2_03_pPos m7hr2_03_pNeg m7hr2_03_pPosCol m7hr2_03_pNegCol
      2054 2057 5493 5498 4000 37
      48 1 38 1 m7hr2_03_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od37_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od37_11 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr2_03_od38_0 :
    m7hr2_03_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od38_1 :
    m7hr2_03_odBoxOk 38
      ⟨79, 80, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od38_2 :
    m7hr2_03_odBoxOk 38
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od38_3 :
    m7hr2_03_odBoxOk 38
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od38_4 :
    m7hr2_03_odBoxOk 38
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od38_5 :
    m7hr2_03_odBoxOk 38
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od38_6 :
    m7hr2_03_odBoxOk 38
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2_03_pPos m7hr2_03_pNeg m7hr2_03_pPosCol m7hr2_03_pNegCol
      2054 2057 5493 5498 4000 38
      48 1 39 1 m7hr2_03_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od38_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr2_03_od39_0 :
    m7hr2_03_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od39_1 :
    m7hr2_03_odBoxOk 39
      ⟨162, 163, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od39_2 :
    m7hr2_03_odBoxOk 39
      ⟨163, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od39_3 :
    m7hr2_03_odBoxOk 39
      ⟨165, 169, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od39_4 :
    m7hr2_03_odBoxOk 39
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od39_5 :
    m7hr2_03_odBoxOk 39
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od39_6 :
    m7hr2_03_odBoxOk 39
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od39_7 :
    m7hr2_03_odBoxOk 39
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od39_8 :
    m7hr2_03_odBoxOk 39
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od39_9 :
    m7hr2_03_odBoxOk 39
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2_03_pPos m7hr2_03_pNeg m7hr2_03_pPosCol m7hr2_03_pNegCol
      2054 2057 5493 5498 4000 39
      48 1 40 1 m7hr2_03_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od39_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od39_9 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr2_03_od40_0 :
    m7hr2_03_odBoxOk 40
      ⟨82, 83, 2, 7, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od40_1 :
    m7hr2_03_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od40_2 :
    m7hr2_03_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od40_3 :
    m7hr2_03_odBoxOk 40
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od40_4 :
    m7hr2_03_odBoxOk 40
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od40_5 :
    m7hr2_03_odBoxOk 40
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2_03_pPos m7hr2_03_pNeg m7hr2_03_pPosCol m7hr2_03_pNegCol
      2054 2057 5493 5498 4000 40
      48 1 41 1 m7hr2_03_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od40_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr2_03_od41_0 :
    m7hr2_03_odBoxOk 41
      ⟨84, 85, 2, 6, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od41_1 :
    m7hr2_03_odBoxOk 41
      ⟨170, 171, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od41_2 :
    m7hr2_03_odBoxOk 41
      ⟨171, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od41_3 :
    m7hr2_03_odBoxOk 41
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od41_4 :
    m7hr2_03_odBoxOk 41
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od41_5 :
    m7hr2_03_odBoxOk 41
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od41_6 :
    m7hr2_03_odBoxOk 41
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od41_7 :
    m7hr2_03_odBoxOk 41
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2_03_pPos m7hr2_03_pNeg m7hr2_03_pPosCol m7hr2_03_pNegCol
      2054 2057 5493 5498 4000 41
      48 1 42 1 m7hr2_03_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od41_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od41_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr2_03_od42_0 :
    m7hr2_03_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od42_1 :
    m7hr2_03_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od42_2 :
    m7hr2_03_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od42_3 :
    m7hr2_03_odBoxOk 42
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od42_4 :
    m7hr2_03_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2_03_pPos m7hr2_03_pNeg m7hr2_03_pPosCol m7hr2_03_pNegCol
      2054 2057 5493 5498 4000 42
      48 1 43 1 m7hr2_03_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od42_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr2_03_od43_0 :
    m7hr2_03_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od43_1 :
    m7hr2_03_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od43_2 :
    m7hr2_03_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od43_3 :
    m7hr2_03_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od43_4 :
    m7hr2_03_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2_03_pPos m7hr2_03_pNeg m7hr2_03_pPosCol m7hr2_03_pNegCol
      2054 2057 5493 5498 4000 43
      48 1 44 1 m7hr2_03_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od43_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr2_03_od44_0 :
    m7hr2_03_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od44_1 :
    m7hr2_03_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od44_2 :
    m7hr2_03_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od44_3 :
    m7hr2_03_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2_03_pPos m7hr2_03_pNeg m7hr2_03_pPosCol m7hr2_03_pNegCol
      2054 2057 5493 5498 4000 44
      48 1 45 1 m7hr2_03_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr2_03_od45_0 :
    m7hr2_03_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od45_1 :
    m7hr2_03_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od45_2 :
    m7hr2_03_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2_03_pPos m7hr2_03_pNeg m7hr2_03_pPosCol m7hr2_03_pNegCol
      2054 2057 5493 5498 4000 45
      48 1 46 1 m7hr2_03_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr2_03_od46_0 :
    m7hr2_03_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od46_1 :
    m7hr2_03_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2_03_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2_03_pPos m7hr2_03_pNeg m7hr2_03_pPosCol m7hr2_03_pNegCol
      2054 2057 5493 5498 4000 46
      48 1 47 1 m7hr2_03_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2_03_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m7hr2_03_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      m7hr2_03_pPos m7hr2_03_pNeg m7hr2_03_pPosCol m7hr2_03_pNegCol
      2054 2057 5493 5498 4000
      48 1 m7hr2_03_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m7hr2_03_od0_ok
  | 1 => exact m7hr2_03_od1_ok
  | 2 => exact m7hr2_03_od2_ok
  | 3 => exact m7hr2_03_od3_ok
  | 4 => exact m7hr2_03_od4_ok
  | 5 => exact m7hr2_03_od5_ok
  | 6 => exact m7hr2_03_od6_ok
  | 7 => exact m7hr2_03_od7_ok
  | 8 => exact m7hr2_03_od8_ok
  | 9 => exact m7hr2_03_od9_ok
  | 10 => exact m7hr2_03_od10_ok
  | 11 => exact m7hr2_03_od11_ok
  | 12 => exact m7hr2_03_od12_ok
  | 13 => exact m7hr2_03_od13_ok
  | 14 => exact m7hr2_03_od14_ok
  | 15 => exact m7hr2_03_od15_ok
  | 16 => exact m7hr2_03_od16_ok
  | 17 => exact m7hr2_03_od17_ok
  | 18 => exact m7hr2_03_od18_ok
  | 19 => exact m7hr2_03_od19_ok
  | 20 => exact m7hr2_03_od20_ok
  | 21 => exact m7hr2_03_od21_ok
  | 22 => exact m7hr2_03_od22_ok
  | 23 => exact m7hr2_03_od23_ok
  | 24 => exact m7hr2_03_od24_ok
  | 25 => exact m7hr2_03_od25_ok
  | 26 => exact m7hr2_03_od26_ok
  | 27 => exact m7hr2_03_od27_ok
  | 28 => exact m7hr2_03_od28_ok
  | 29 => exact m7hr2_03_od29_ok
  | 30 => exact m7hr2_03_od30_ok
  | 31 => exact m7hr2_03_od31_ok
  | 32 => exact m7hr2_03_od32_ok
  | 33 => exact m7hr2_03_od33_ok
  | 34 => exact m7hr2_03_od34_ok
  | 35 => exact m7hr2_03_od35_ok
  | 36 => exact m7hr2_03_od36_ok
  | 37 => exact m7hr2_03_od37_ok
  | 38 => exact m7hr2_03_od38_ok
  | 39 => exact m7hr2_03_od39_ok
  | 40 => exact m7hr2_03_od40_ok
  | 41 => exact m7hr2_03_od41_ok
  | 42 => exact m7hr2_03_od42_ok
  | 43 => exact m7hr2_03_od43_ok
  | 44 => exact m7hr2_03_od44_ok
  | 45 => exact m7hr2_03_od45_ok
  | 46 => exact m7hr2_03_od46_ok
  | _ + 47 => simp [m7hr2_03_oddSpins] at hℓ

theorem m7hr2_03_excluded.{u, v} {ds de : ℝ}
    (hs0 : (2054 : ℝ) / 4000 ≤ ds) (hs1 : ds ≤ (2057 : ℝ) / 4000)
    (he0 : (5493 : ℝ) / 4000 ≤ de) (he1 : de ≤ (5498 : ℝ) / 4000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m7hr2_03_excluded_of_parts
    m7hr2_03_coneE_ok m7hr2_03_coneP_ok m7hr2_03_coneN_ok
    m7hr2_03_even_ok
    m7hr2_03_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
