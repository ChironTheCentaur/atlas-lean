/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbbaCore
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbbaCone
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbbaEven
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbbaOdd0
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbbaOdd1
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbbaOdd2
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbbaOdd3
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbbaOdd4
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbbaOdd5
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbbaOdd6
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbbaOdd7
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbbaOdd8
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbbaOdd9
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbbaOdd10
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbbaOdd11
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P03bbbbaOdd12

/-!
# Mixed Odd (Final) for `[0.516875,0.517]x[1.39725,1.397375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [34..46]` for `m9t07p_03bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_03bbbba_od34_0 :
    m9t07p_03bbbba_odBoxOk 34
      ⟨70, 71, 2, 13, 8, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od34_1 :
    m9t07p_03bbbba_odBoxOk 34
      ⟨142, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od34_2 :
    m9t07p_03bbbba_odBoxOk 34
      ⟨143, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od34_3 :
    m9t07p_03bbbba_odBoxOk 34
      ⟨145, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od34_4 :
    m9t07p_03bbbba_odBoxOk 34
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od34_5 :
    m9t07p_03bbbba_odBoxOk 34
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od34_6 :
    m9t07p_03bbbba_odBoxOk 34
      ⟨151, 155, 4, 11, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od34_7 :
    m9t07p_03bbbba_odBoxOk 34
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od34_8 :
    m9t07p_03bbbba_odBoxOk 34
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od34_9 :
    m9t07p_03bbbba_odBoxOk 34
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od34_10 :
    m9t07p_03bbbba_odBoxOk 34
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od34_11 :
    m9t07p_03bbbba_odBoxOk 34
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od34_12 :
    m9t07p_03bbbba_odBoxOk 34
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od34_13 :
    m9t07p_03bbbba_odBoxOk 34
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od34_14 :
    m9t07p_03bbbba_odBoxOk 34
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od34_15 :
    m9t07p_03bbbba_odBoxOk 34
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od34_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 34
      48 1 35 1 m9t07p_03bbbba_od34_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od34_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od34_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od34_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od34_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od34_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od34_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od34_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od34_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od34_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od34_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od34_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od34_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od34_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od34_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od34_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od34_15 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbbba_od35_0 :
    m9t07p_03bbbba_odBoxOk 35
      ⟨72, 73, 2, 12, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od35_1 :
    m9t07p_03bbbba_odBoxOk 35
      ⟨146, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od35_2 :
    m9t07p_03bbbba_odBoxOk 35
      ⟨147, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od35_3 :
    m9t07p_03bbbba_odBoxOk 35
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od35_4 :
    m9t07p_03bbbba_odBoxOk 35
      ⟨151, 155, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od35_5 :
    m9t07p_03bbbba_odBoxOk 35
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od35_6 :
    m9t07p_03bbbba_odBoxOk 35
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od35_7 :
    m9t07p_03bbbba_odBoxOk 35
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od35_8 :
    m9t07p_03bbbba_odBoxOk 35
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od35_9 :
    m9t07p_03bbbba_odBoxOk 35
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od35_10 :
    m9t07p_03bbbba_odBoxOk 35
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od35_11 :
    m9t07p_03bbbba_odBoxOk 35
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od35_12 :
    m9t07p_03bbbba_odBoxOk 35
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od35_13 :
    m9t07p_03bbbba_odBoxOk 35
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od35_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 35
      48 1 36 1 m9t07p_03bbbba_od35_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od35_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od35_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od35_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od35_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od35_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od35_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od35_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od35_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od35_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od35_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od35_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od35_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od35_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od35_13 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbbba_od36_0 :
    m9t07p_03bbbba_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od36_1 :
    m9t07p_03bbbba_odBoxOk 36
      ⟨75, 76, 2, 11, 11, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od36_2 :
    m9t07p_03bbbba_odBoxOk 36
      ⟨76, 77, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od36_3 :
    m9t07p_03bbbba_odBoxOk 36
      ⟨77, 78, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od36_4 :
    m9t07p_03bbbba_odBoxOk 36
      ⟨78, 79, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od36_5 :
    m9t07p_03bbbba_odBoxOk 36
      ⟨79, 81, 2, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od36_6 :
    m9t07p_03bbbba_odBoxOk 36
      ⟨81, 83, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od36_7 :
    m9t07p_03bbbba_odBoxOk 36
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od36_8 :
    m9t07p_03bbbba_odBoxOk 36
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od36_9 :
    m9t07p_03bbbba_odBoxOk 36
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od36_10 :
    m9t07p_03bbbba_odBoxOk 36
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od36_11 :
    m9t07p_03bbbba_odBoxOk 36
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od36_12 :
    m9t07p_03bbbba_odBoxOk 36
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od36_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 36
      48 1 37 1 m9t07p_03bbbba_od36_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od36_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od36_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od36_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od36_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od36_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od36_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od36_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od36_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od36_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od36_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od36_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od36_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od36_12 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbbba_od37_0 :
    m9t07p_03bbbba_odBoxOk 37
      ⟨76, 77, 2, 10, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od37_1 :
    m9t07p_03bbbba_odBoxOk 37
      ⟨77, 78, 2, 10, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od37_2 :
    m9t07p_03bbbba_odBoxOk 37
      ⟨78, 79, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od37_3 :
    m9t07p_03bbbba_odBoxOk 37
      ⟨79, 81, 2, 9, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od37_4 :
    m9t07p_03bbbba_odBoxOk 37
      ⟨81, 83, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od37_5 :
    m9t07p_03bbbba_odBoxOk 37
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od37_6 :
    m9t07p_03bbbba_odBoxOk 37
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od37_7 :
    m9t07p_03bbbba_odBoxOk 37
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od37_8 :
    m9t07p_03bbbba_odBoxOk 37
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od37_9 :
    m9t07p_03bbbba_odBoxOk 37
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od37_10 :
    m9t07p_03bbbba_odBoxOk 37
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od37_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 37
      48 1 38 1 m9t07p_03bbbba_od37_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od37_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od37_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od37_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od37_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od37_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od37_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od37_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od37_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od37_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od37_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od37_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbbba_od38_0 :
    m9t07p_03bbbba_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od38_1 :
    m9t07p_03bbbba_odBoxOk 38
      ⟨79, 80, 2, 9, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od38_2 :
    m9t07p_03bbbba_odBoxOk 38
      ⟨80, 81, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od38_3 :
    m9t07p_03bbbba_odBoxOk 38
      ⟨81, 82, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od38_4 :
    m9t07p_03bbbba_odBoxOk 38
      ⟨41, 42, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od38_5 :
    m9t07p_03bbbba_odBoxOk 38
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od38_6 :
    m9t07p_03bbbba_odBoxOk 38
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od38_7 :
    m9t07p_03bbbba_odBoxOk 38
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od38_8 :
    m9t07p_03bbbba_odBoxOk 38
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od38_9 :
    m9t07p_03bbbba_odBoxOk 38
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od38_10 :
    m9t07p_03bbbba_odBoxOk 38
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od38_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 38
      48 1 39 1 m9t07p_03bbbba_od38_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od38_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od38_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od38_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od38_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od38_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od38_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od38_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od38_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od38_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od38_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od38_10 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbbba_od39_0 :
    m9t07p_03bbbba_odBoxOk 39
      ⟨80, 81, 2, 8, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od39_1 :
    m9t07p_03bbbba_odBoxOk 39
      ⟨81, 82, 2, 8, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od39_2 :
    m9t07p_03bbbba_odBoxOk 39
      ⟨82, 83, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od39_3 :
    m9t07p_03bbbba_odBoxOk 39
      ⟨83, 85, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od39_4 :
    m9t07p_03bbbba_odBoxOk 39
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od39_5 :
    m9t07p_03bbbba_odBoxOk 39
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od39_6 :
    m9t07p_03bbbba_odBoxOk 39
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od39_7 :
    m9t07p_03bbbba_odBoxOk 39
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od39_8 :
    m9t07p_03bbbba_odBoxOk 39
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od39_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 39
      48 1 40 1 m9t07p_03bbbba_od39_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od39_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od39_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od39_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od39_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od39_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od39_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od39_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od39_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od39_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbbba_od40_0 :
    m9t07p_03bbbba_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od40_1 :
    m9t07p_03bbbba_odBoxOk 40
      ⟨83, 84, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od40_2 :
    m9t07p_03bbbba_odBoxOk 40
      ⟨84, 85, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od40_3 :
    m9t07p_03bbbba_odBoxOk 40
      ⟨85, 86, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od40_4 :
    m9t07p_03bbbba_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od40_5 :
    m9t07p_03bbbba_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od40_6 :
    m9t07p_03bbbba_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od40_7 :
    m9t07p_03bbbba_odBoxOk 40
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od40_8 :
    m9t07p_03bbbba_odBoxOk 40
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od40_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 40
      48 1 41 1 m9t07p_03bbbba_od40_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od40_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od40_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od40_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od40_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od40_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od40_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od40_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od40_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od40_8 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbbba_od41_0 :
    m9t07p_03bbbba_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od41_1 :
    m9t07p_03bbbba_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od41_2 :
    m9t07p_03bbbba_odBoxOk 41
      ⟨86, 87, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od41_3 :
    m9t07p_03bbbba_odBoxOk 41
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od41_4 :
    m9t07p_03bbbba_odBoxOk 41
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od41_5 :
    m9t07p_03bbbba_odBoxOk 41
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od41_6 :
    m9t07p_03bbbba_odBoxOk 41
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od41_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 41
      48 1 42 1 m9t07p_03bbbba_od41_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od41_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od41_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od41_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od41_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od41_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od41_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od41_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbbba_od42_0 :
    m9t07p_03bbbba_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od42_1 :
    m9t07p_03bbbba_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od42_2 :
    m9t07p_03bbbba_odBoxOk 42
      ⟨88, 89, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od42_3 :
    m9t07p_03bbbba_odBoxOk 42
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od42_4 :
    m9t07p_03bbbba_odBoxOk 42
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od42_5 :
    m9t07p_03bbbba_odBoxOk 42
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od42_6 :
    m9t07p_03bbbba_odBoxOk 42
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od42_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 42
      48 1 43 1 m9t07p_03bbbba_od42_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od42_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od42_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od42_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od42_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od42_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od42_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od42_6 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbbba_od43_0 :
    m9t07p_03bbbba_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od43_1 :
    m9t07p_03bbbba_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od43_2 :
    m9t07p_03bbbba_odBoxOk 43
      ⟨90, 91, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od43_3 :
    m9t07p_03bbbba_odBoxOk 43
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od43_4 :
    m9t07p_03bbbba_odBoxOk 43
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od43_5 :
    m9t07p_03bbbba_odBoxOk 43
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od43_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 43
      48 1 44 1 m9t07p_03bbbba_od43_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od43_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od43_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od43_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od43_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od43_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od43_5 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbbba_od44_0 :
    m9t07p_03bbbba_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od44_1 :
    m9t07p_03bbbba_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od44_2 :
    m9t07p_03bbbba_odBoxOk 44
      ⟨92, 93, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od44_3 :
    m9t07p_03bbbba_odBoxOk 44
      ⟨93, 95, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od44_4 :
    m9t07p_03bbbba_odBoxOk 44
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od44_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 44
      48 1 45 1 m9t07p_03bbbba_od44_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od44_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od44_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od44_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od44_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od44_4 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbbba_od45_0 :
    m9t07p_03bbbba_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od45_1 :
    m9t07p_03bbbba_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od45_2 :
    m9t07p_03bbbba_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od45_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 45
      48 1 46 1 m9t07p_03bbbba_od45_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od45_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od45_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od45_2 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbbba_od46_0 :
    m9t07p_03bbbba_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od46_1 :
    m9t07p_03bbbba_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_03bbbba_od46_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000 46
      48 1 47 1 m9t07p_03bbbba_od46_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od46_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_03bbbba_od46_1 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem m9t07p_03bbbba_odd_ok :
    checkOddContinuumFast s35_scale 11 s35_sqrt2I
      m9t07p_03bbbba_pPos m9t07p_03bbbba_pNeg m9t07p_03bbbba_pPosCol m9t07p_03bbbba_pNegCol
      4135 4136 11178 11179 8000
      48 1 m9t07p_03bbbba_oddSpins = true := by
  refine checkOddContinuumFast_of_spins (by decide) fun ℓ hℓ => ?_
  match ℓ with
  | 0 => exact m9t07p_03bbbba_od0_ok
  | 1 => exact m9t07p_03bbbba_od1_ok
  | 2 => exact m9t07p_03bbbba_od2_ok
  | 3 => exact m9t07p_03bbbba_od3_ok
  | 4 => exact m9t07p_03bbbba_od4_ok
  | 5 => exact m9t07p_03bbbba_od5_ok
  | 6 => exact m9t07p_03bbbba_od6_ok
  | 7 => exact m9t07p_03bbbba_od7_ok
  | 8 => exact m9t07p_03bbbba_od8_ok
  | 9 => exact m9t07p_03bbbba_od9_ok
  | 10 => exact m9t07p_03bbbba_od10_ok
  | 11 => exact m9t07p_03bbbba_od11_ok
  | 12 => exact m9t07p_03bbbba_od12_ok
  | 13 => exact m9t07p_03bbbba_od13_ok
  | 14 => exact m9t07p_03bbbba_od14_ok
  | 15 => exact m9t07p_03bbbba_od15_ok
  | 16 => exact m9t07p_03bbbba_od16_ok
  | 17 => exact m9t07p_03bbbba_od17_ok
  | 18 => exact m9t07p_03bbbba_od18_ok
  | 19 => exact m9t07p_03bbbba_od19_ok
  | 20 => exact m9t07p_03bbbba_od20_ok
  | 21 => exact m9t07p_03bbbba_od21_ok
  | 22 => exact m9t07p_03bbbba_od22_ok
  | 23 => exact m9t07p_03bbbba_od23_ok
  | 24 => exact m9t07p_03bbbba_od24_ok
  | 25 => exact m9t07p_03bbbba_od25_ok
  | 26 => exact m9t07p_03bbbba_od26_ok
  | 27 => exact m9t07p_03bbbba_od27_ok
  | 28 => exact m9t07p_03bbbba_od28_ok
  | 29 => exact m9t07p_03bbbba_od29_ok
  | 30 => exact m9t07p_03bbbba_od30_ok
  | 31 => exact m9t07p_03bbbba_od31_ok
  | 32 => exact m9t07p_03bbbba_od32_ok
  | 33 => exact m9t07p_03bbbba_od33_ok
  | 34 => exact m9t07p_03bbbba_od34_ok
  | 35 => exact m9t07p_03bbbba_od35_ok
  | 36 => exact m9t07p_03bbbba_od36_ok
  | 37 => exact m9t07p_03bbbba_od37_ok
  | 38 => exact m9t07p_03bbbba_od38_ok
  | 39 => exact m9t07p_03bbbba_od39_ok
  | 40 => exact m9t07p_03bbbba_od40_ok
  | 41 => exact m9t07p_03bbbba_od41_ok
  | 42 => exact m9t07p_03bbbba_od42_ok
  | 43 => exact m9t07p_03bbbba_od43_ok
  | 44 => exact m9t07p_03bbbba_od44_ok
  | 45 => exact m9t07p_03bbbba_od45_ok
  | 46 => exact m9t07p_03bbbba_od46_ok
  | _ + 47 => simp [m9t07p_03bbbba_oddSpins] at hℓ

theorem m9t07p_03bbbba_excluded.{u, v} {ds de : ℝ}
    (hs0 : (4135 : ℝ) / 8000 ≤ ds) (hs1 : ds ≤ (4136 : ℝ) / 8000)
    (he0 : (11178 : ℝ) / 8000 ≤ de) (he1 : de ≤ (11179 : ℝ) / 8000) :
    ¬ isingMixedODE.{u, v} 11 (by decide) ds de :=
  m9t07p_03bbbba_excluded_of_parts
    m9t07p_03bbbba_coneE_ok m9t07p_03bbbba_coneP_ok m9t07p_03bbbba_coneN_ok
    m9t07p_03bbbba_even_ok
    m9t07p_03bbbba_odd_ok hs0 hs1 he0 he1

end Bootstrap3D
end Criticality
end Ising
end StatMech
