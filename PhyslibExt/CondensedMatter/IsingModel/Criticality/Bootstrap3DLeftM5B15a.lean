/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B15aCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B15aCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B15aEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B15aOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B15aOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B15aOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B15aOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B15aOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B15aOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B15aOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B15aOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B15aOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B15aOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B15aOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B15aOdd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B15aOdd12
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B15aOdd13

/-!
# Mixed Odd (Final) for `[0.509,0.5105]x[1.315,1.3175]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [33..46]` for `m5b_15a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_15a_od33_0 :
    m5b_15a_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od33_1 :
    m5b_15a_odBoxOk 33
      ⟨69, 70, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od33_2 :
    m5b_15a_odBoxOk 33
      ⟨35, 36, 1, 13, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od33_3 :
    m5b_15a_odBoxOk 33
      ⟨36, 37, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od33_4 :
    m5b_15a_odBoxOk 33
      ⟨37, 38, 1, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od33_5 :
    m5b_15a_odBoxOk 33
      ⟨38, 39, 1, 10, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od33_6 :
    m5b_15a_odBoxOk 33
      ⟨39, 40, 1, 9, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od33_7 :
    m5b_15a_odBoxOk 33
      ⟨40, 41, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od33_8 :
    m5b_15a_odBoxOk 33
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od33_9 :
    m5b_15a_odBoxOk 33
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od33_10 :
    m5b_15a_odBoxOk 33
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od33_11 :
    m5b_15a_odBoxOk 33
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od33_12 :
    m5b_15a_odBoxOk 33
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od33_13 :
    m5b_15a_odBoxOk 33
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od33_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_15a_pPos m5b_15a_pNeg m5b_15a_pPosCol m5b_15a_pNegCol
      1018 1021 2630 2635 2000 33
      48 1 34 1 m5b_15a_od33_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od33_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od33_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od33_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od33_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od33_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od33_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od33_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od33_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od33_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od33_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od33_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od33_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od33_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od33_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_15a_od34_0 :
    m5b_15a_odBoxOk 34
      ⟨70, 71, 2, 13, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od34_1 :
    m5b_15a_odBoxOk 34
      ⟨71, 72, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od34_2 :
    m5b_15a_odBoxOk 34
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od34_3 :
    m5b_15a_odBoxOk 34
      ⟨37, 39, 1, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od34_4 :
    m5b_15a_odBoxOk 34
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od34_5 :
    m5b_15a_odBoxOk 34
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od34_6 :
    m5b_15a_odBoxOk 34
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od34_7 :
    m5b_15a_odBoxOk 34
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_15a_pPos m5b_15a_pNeg m5b_15a_pPosCol m5b_15a_pNegCol
      1018 1021 2630 2635 2000 34
      48 1 35 1 m5b_15a_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od34_7 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_15a_od35_0 :
    m5b_15a_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od35_1 :
    m5b_15a_odBoxOk 35
      ⟨73, 74, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od35_2 :
    m5b_15a_odBoxOk 35
      ⟨37, 38, 1, 11, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od35_3 :
    m5b_15a_odBoxOk 35
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od35_4 :
    m5b_15a_odBoxOk 35
      ⟨39, 40, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od35_5 :
    m5b_15a_odBoxOk 35
      ⟨40, 41, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od35_6 :
    m5b_15a_odBoxOk 35
      ⟨41, 42, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od35_7 :
    m5b_15a_odBoxOk 35
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od35_8 :
    m5b_15a_odBoxOk 35
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od35_9 :
    m5b_15a_odBoxOk 35
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od35_10 :
    m5b_15a_odBoxOk 35
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od35_11 :
    m5b_15a_odBoxOk 35
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od35_12 :
    m5b_15a_odBoxOk 35
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_15a_pPos m5b_15a_pNeg m5b_15a_pPosCol m5b_15a_pNegCol
      1018 1021 2630 2635 2000 35
      48 1 36 1 m5b_15a_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od35_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od35_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od35_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_15a_od36_0 :
    m5b_15a_odBoxOk 36
      ⟨74, 75, 2, 11, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od36_1 :
    m5b_15a_odBoxOk 36
      ⟨75, 76, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od36_2 :
    m5b_15a_odBoxOk 36
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od36_3 :
    m5b_15a_odBoxOk 36
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od36_4 :
    m5b_15a_odBoxOk 36
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od36_5 :
    m5b_15a_odBoxOk 36
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od36_6 :
    m5b_15a_odBoxOk 36
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_15a_pPos m5b_15a_pNeg m5b_15a_pPosCol m5b_15a_pNegCol
      1018 1021 2630 2635 2000 36
      48 1 37 1 m5b_15a_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od36_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_15a_od37_0 :
    m5b_15a_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od37_1 :
    m5b_15a_odBoxOk 37
      ⟨77, 78, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od37_2 :
    m5b_15a_odBoxOk 37
      ⟨39, 40, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od37_3 :
    m5b_15a_odBoxOk 37
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od37_4 :
    m5b_15a_odBoxOk 37
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od37_5 :
    m5b_15a_odBoxOk 37
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od37_6 :
    m5b_15a_odBoxOk 37
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od37_7 :
    m5b_15a_odBoxOk 37
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od37_8 :
    m5b_15a_odBoxOk 37
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od37_9 :
    m5b_15a_odBoxOk 37
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od37_10 :
    m5b_15a_odBoxOk 37
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_15a_pPos m5b_15a_pNeg m5b_15a_pPosCol m5b_15a_pNegCol
      1018 1021 2630 2635 2000 37
      48 1 38 1 m5b_15a_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od37_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_15a_od38_0 :
    m5b_15a_odBoxOk 38
      ⟨78, 79, 2, 9, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od38_1 :
    m5b_15a_odBoxOk 38
      ⟨79, 80, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od38_2 :
    m5b_15a_odBoxOk 38
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od38_3 :
    m5b_15a_odBoxOk 38
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od38_4 :
    m5b_15a_odBoxOk 38
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od38_5 :
    m5b_15a_odBoxOk 38
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_15a_pPos m5b_15a_pNeg m5b_15a_pPosCol m5b_15a_pNegCol
      1018 1021 2630 2635 2000 38
      48 1 39 1 m5b_15a_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od38_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_15a_od39_0 :
    m5b_15a_odBoxOk 39
      ⟨80, 81, 2, 8, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od39_1 :
    m5b_15a_odBoxOk 39
      ⟨81, 82, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od39_2 :
    m5b_15a_odBoxOk 39
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od39_3 :
    m5b_15a_odBoxOk 39
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od39_4 :
    m5b_15a_odBoxOk 39
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od39_5 :
    m5b_15a_odBoxOk 39
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od39_6 :
    m5b_15a_odBoxOk 39
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od39_7 :
    m5b_15a_odBoxOk 39
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od39_8 :
    m5b_15a_odBoxOk 39
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_15a_pPos m5b_15a_pNeg m5b_15a_pPosCol m5b_15a_pNegCol
      1018 1021 2630 2635 2000 39
      48 1 40 1 m5b_15a_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od39_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_15a_od40_0 :
    m5b_15a_odBoxOk 40
      ⟨82, 83, 2, 7, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od40_1 :
    m5b_15a_odBoxOk 40
      ⟨83, 84, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od40_2 :
    m5b_15a_odBoxOk 40
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od40_3 :
    m5b_15a_odBoxOk 40
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od40_4 :
    m5b_15a_odBoxOk 40
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_15a_pPos m5b_15a_pNeg m5b_15a_pPosCol m5b_15a_pNegCol
      1018 1021 2630 2635 2000 40
      48 1 41 1 m5b_15a_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od40_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_15a_od41_0 :
    m5b_15a_odBoxOk 41
      ⟨84, 85, 2, 6, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od41_1 :
    m5b_15a_odBoxOk 41
      ⟨85, 86, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od41_2 :
    m5b_15a_odBoxOk 41
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od41_3 :
    m5b_15a_odBoxOk 41
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od41_4 :
    m5b_15a_odBoxOk 41
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od41_5 :
    m5b_15a_odBoxOk 41
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od41_6 :
    m5b_15a_odBoxOk 41
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_15a_pPos m5b_15a_pNeg m5b_15a_pPosCol m5b_15a_pNegCol
      1018 1021 2630 2635 2000 41
      48 1 42 1 m5b_15a_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od41_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_15a_od42_0 :
    m5b_15a_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od42_1 :
    m5b_15a_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od42_2 :
    m5b_15a_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od42_3 :
    m5b_15a_odBoxOk 42
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od42_4 :
    m5b_15a_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_15a_pPos m5b_15a_pNeg m5b_15a_pPosCol m5b_15a_pNegCol
      1018 1021 2630 2635 2000 42
      48 1 43 1 m5b_15a_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od42_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_15a_od43_0 :
    m5b_15a_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od43_1 :
    m5b_15a_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od43_2 :
    m5b_15a_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od43_3 :
    m5b_15a_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od43_4 :
    m5b_15a_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_15a_pPos m5b_15a_pNeg m5b_15a_pPosCol m5b_15a_pNegCol
      1018 1021 2630 2635 2000 43
      48 1 44 1 m5b_15a_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od43_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_15a_od44_0 :
    m5b_15a_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od44_1 :
    m5b_15a_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od44_2 :
    m5b_15a_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od44_3 :
    m5b_15a_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_15a_pPos m5b_15a_pNeg m5b_15a_pPosCol m5b_15a_pNegCol
      1018 1021 2630 2635 2000 44
      48 1 45 1 m5b_15a_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od44_3 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_15a_od45_0 :
    m5b_15a_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od45_1 :
    m5b_15a_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od45_2 :
    m5b_15a_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_15a_pPos m5b_15a_pNeg m5b_15a_pPosCol m5b_15a_pNegCol
      1018 1021 2630 2635 2000 45
      48 1 46 1 m5b_15a_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_15a_od46_0 :
    m5b_15a_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m5b_15a_od46_1 :
    m5b_15a_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_15a_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_15a_pPos m5b_15a_pNeg m5b_15a_pPosCol m5b_15a_pNegCol
      1018 1021 2630 2635 2000 46
      48 1 47 1 m5b_15a_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_15a_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m5b_15a_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      m5b_15a_pPos m5b_15a_pNeg m5b_15a_pPosCol m5b_15a_pNegCol
      1018 1021 2630 2635 2000
      48 1 m5b_15a_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m5b_15a_od0_ok
  | 1 => exact m5b_15a_od1_ok
  | 2 => exact m5b_15a_od2_ok
  | 3 => exact m5b_15a_od3_ok
  | 4 => exact m5b_15a_od4_ok
  | 5 => exact m5b_15a_od5_ok
  | 6 => exact m5b_15a_od6_ok
  | 7 => exact m5b_15a_od7_ok
  | 8 => exact m5b_15a_od8_ok
  | 9 => exact m5b_15a_od9_ok
  | 10 => exact m5b_15a_od10_ok
  | 11 => exact m5b_15a_od11_ok
  | 12 => exact m5b_15a_od12_ok
  | 13 => exact m5b_15a_od13_ok
  | 14 => exact m5b_15a_od14_ok
  | 15 => exact m5b_15a_od15_ok
  | 16 => exact m5b_15a_od16_ok
  | 17 => exact m5b_15a_od17_ok
  | 18 => exact m5b_15a_od18_ok
  | 19 => exact m5b_15a_od19_ok
  | 20 => exact m5b_15a_od20_ok
  | 21 => exact m5b_15a_od21_ok
  | 22 => exact m5b_15a_od22_ok
  | 23 => exact m5b_15a_od23_ok
  | 24 => exact m5b_15a_od24_ok
  | 25 => exact m5b_15a_od25_ok
  | 26 => exact m5b_15a_od26_ok
  | 27 => exact m5b_15a_od27_ok
  | 28 => exact m5b_15a_od28_ok
  | 29 => exact m5b_15a_od29_ok
  | 30 => exact m5b_15a_od30_ok
  | 31 => exact m5b_15a_od31_ok
  | 32 => exact m5b_15a_od32_ok
  | 33 => exact m5b_15a_od33_ok
  | 34 => exact m5b_15a_od34_ok
  | 35 => exact m5b_15a_od35_ok
  | 36 => exact m5b_15a_od36_ok
  | 37 => exact m5b_15a_od37_ok
  | 38 => exact m5b_15a_od38_ok
  | 39 => exact m5b_15a_od39_ok
  | 40 => exact m5b_15a_od40_ok
  | 41 => exact m5b_15a_od41_ok
  | 42 => exact m5b_15a_od42_ok
  | 43 => exact m5b_15a_od43_ok
  | 44 => exact m5b_15a_od44_ok
  | 45 => exact m5b_15a_od45_ok
  | 46 => exact m5b_15a_od46_ok
  | _ + 47 => simp [m5b_15a_oddSpins] at hℓ

theorem m5b_15a_excluded.{u, v} {ds de : ℝ}
    (hs0 : (1018 : ℝ) / 2000 ≤ ds) (hs1 : ds ≤ (1021 : ℝ) / 2000)
    (he0 : (2630 : ℝ) / 2000 ≤ de) (he1 : de ≤ (2635 : ℝ) / 2000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m5b_15a_excluded_of_parts
    m5b_15a_coneE_ok m5b_15a_coneP_ok m5b_15a_coneN_ok
    m5b_15a_even_ok
    m5b_15a_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
